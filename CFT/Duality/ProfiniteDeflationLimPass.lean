/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.TateFunctor
import CFT.ClassFormations.ProfinitePSylow

/-!
# Part 10: nonpositive deflation limit-passage of a layerwise `p`-primary iso

General, reusable profinite-cohomology infrastructure for Step 3 of the abstract
duality theorem (blueprint.tex `\label{dual:abstract}` (ii) Step 3, lines
~8560–8580 — the "passing to the limit … along the deflation inverse limit
`\cref{profinite-cohom:tate-profinite}` for the nonpositive degrees `i ≤ 0`"
clause; and `\label{profinite-cohom:tate-profinite}`).

For `G` profinite, a degree `i ≤ 0`, and a morphism `f : A ⟶ B` of discrete
`Rep ℤ G` (**neither** `A` **nor** `B` need be `Module.Finite ℤ` — that is the
whole point, since both coefficient reps `homRep (A ⧸ T_{p'}) C` and `homRep A C`
of the duality application are Pontryagin-dual-shaped and not finitely generated),
suppose that for every open normal `U` the finite-layer Tate `p`-primary map
`primaryComponentMap ((tateCohomologyFunctor i).map (fixedRepMap A B f U)) p`
is **bijective**.  Then the profinite `p`-Sylow restriction of the deflation-limit
map `tateProfiniteMap A B f i` is bijective, packaged as an `AddEquiv`
`Ĥⁱ(G,A)(p) ≃+ Ĥⁱ(G,B)(p)` on the profinite `p`-Sylow subgroups
`abelianProfinitePSylow`.

No finiteness hypothesis is needed on either coefficient rep: because the layer
maps are assumed **bijective** (not merely surjective), the limit-passage is a
morphism of deflation inverse systems that is an isomorphism at every stage, so
both injectivity and surjectivity of the induced map on `abelianProfinitePSylow`
follow structurally — injectivity from `Concrete.limit_ext`, and surjectivity
from the *uniqueness* of layer preimages (a bijective layer map has a unique
preimage, and preimages are automatically compatible along the deflation
transitions by naturality), *without* any compactness / König argument.  This is
why the spurious `Module.Finite ℤ A.V` hypothesis of an earlier scaffold was
removed: it was neither available in the `qStar` application (the source
`homRep (A ⧸ T_{p'}) C` is itself Pontryagin-dual-shaped) nor needed by the
correct proof.

## Why this is the right route (and why the global-LES route fails here)

The nonpositive `tateProfinite` is the **deflation inverse limit** of the finite
layers (`tateProfinite_of_nonpos`), which is compact only when the coefficient rep
is `Module.Finite ℤ` on **all** layers.  The A-side sibling
(`CFT/Duality/PrimeToPTorsionPPartIsoProf.lean`) could feed the global SES into the
nonpositive profinite Tate LES precisely because all three of its terms are
`Module.Finite ℤ`.  The coefficient side cannot: `homRep A C` is not module-finite
when `C` is `p`-divisible.  Hence the blueprint's prescription (blueprint.tex
:8560–8564): work **layerwise**, where each layer's Tate cohomology is torsion (so
`abelianProfinitePSylow = AddCommGroup.primaryComponent` on it) and the layer
`p`-primary maps are honest isomorphisms, and pass to the limit along the deflation
inverse limit.  This module provides exactly that limit-passage, as a general lemma
about an arbitrary `f` whose finite-layer `p`-primary maps are bijective — with **no**
module-finiteness hypothesis on the coefficient reps.

## Main declarations (namespace `CFT.Duality`)

* `CFT.Duality.tateProfiniteMapPSylow` — the underlying additive map of
  `tateProfiniteMap A B f i` restricted to the profinite `p`-Sylow subgroups,
  `Ĥⁱ(G,A)(p) →+ Ĥⁱ(G,B)(p)`, written topology-free via `AddMonoidHom.codRestrict`
  along `map_mem_abelianProfinitePSylow` (so the type carries no compactness
  hypothesis on `B`).
* `CFT.Duality.tateProfiniteMapPSylow_injective` — injectivity (no compactness
  needed: a limit point killed by `tateProfiniteMap` has every projection killed
  by the layer `p`-primary map, hence is `0` by `Concrete.limit_ext`).
* `CFT.Duality.tateProfiniteMapPSylow_surjective` — surjectivity (the "`p`-Sylow
  commutes with the deflation inverse limit" step: since each layer `p`-primary
  map is bijective, each layer projection of the target has a **unique** layer
  preimage, and these are automatically compatible along the deflation
  transitions by naturality — so they assemble into a limit preimage, with no
  compactness / König argument required).
* `CFT.Duality.tateProfiniteMapPSylow_bijective` /
  `CFT.Duality.tateProfiniteDeflationPSylowIso` — the packaged bijection /
  `AddEquiv`.

## Route (see child tasks for the deferred proofs)

1. **Deflation-naturality.** `tateProfiniteMap A B f i` (`i ≤ 0`) is `limMap` of
   `tateProfiniteDiagramNatTrans A B f i hi`, whose `U`-component is the
   finite-layer map `(tateCohomologyFunctor i).map (fixedRepMap A B f U)`
   (`tateProfiniteMap_comp_π`, `tateProfiniteDiagramNatTrans_app`).  So the
   layerwise `p`-primary maps assemble into a morphism of the deflation inverse
   systems of the layer `p`-primary parts.
2. **`p`-Sylow commutes with the deflation inverse limit** (`i ≤ 0`): a morphism
   of deflation inverse systems that is a *bijection* on the layer `p`-primary
   parts at every layer induces a bijection on `abelianProfinitePSylow` of the
   `limit` objects.  Injectivity is `Concrete.limit_ext` (a limit point killed by
   `tateProfiniteMap` has every layer projection — which is `p`-primary because
   the finite-group layer is torsion — killed by the injective layer map, hence is
   `0`).  Surjectivity uses the *uniqueness* of layer preimages: a bijective layer
   map has a unique preimage of each layer projection of the target, and these
   unique preimages are automatically compatible along the deflation transitions
   by naturality, so they assemble into a limit preimage.  Neither direction uses
   any finiteness of the layers or any compactness / König argument — bijectivity
   of the layer maps does all the work.

## Reuse

* `tateProfiniteMap` / `tateProfiniteMap_comp_π` / `tateProfiniteπ` /
  `tateProfiniteDiagramNatTrans` / `fixedRepMap` / `tateProfinite_of_nonpos`
  (`CFT/ProfiniteCohomology/TateFunctor.lean`, `…/Tate.lean`).
* `abelianProfinitePSylow` / `map_mem_abelianProfinitePSylow` / `primaryComponentMap`
  (`CFT/ClassFormations/ProfinitePSylow.lean`).
-/

open CategoryTheory CategoryTheory.Limits
open CFT.ClassFormations CFT.ProfiniteCohomology

namespace CFT.Duality

universe u

section DeflationLimPass

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A B : Rep ℤ G) (f : A ⟶ B) (p : ℕ)

/-- The layer `p`-primary map at an open normal `U`: the `p`-primary-component
restriction of the finite-layer Tate functoriality
`(tateCohomologyFunctor i).map (fixedRepMap A B f U)` — the `U`-component of the
deflation natural transformation `tateProfiniteDiagramNatTrans`, restricted to
`p`-primary components. -/
-- blueprint.tex dual:abstract (ii) Step 3 (layer `p`-primary map, deflation regime)
@[implicit_reducible]
noncomputable def deflationLayerPPrimaryMap (U : OpenNormalSubgroup G) (i : ℤ) :
    AddCommGroup.primaryComponent
        ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (U : Subgroup G))) p →+
      AddCommGroup.primaryComponent
        ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants B (U : Subgroup G))) p :=
  primaryComponentMap
    ((_root_.tateCohomologyFunctor i).map
      (fixedRepMap A B f (U : Subgroup G))).hom.toAddMonoidHom p

omit [TotallyDisconnectedSpace G] in
/-- **`p`-primary layer naturality (`i ≤ 0`).**  For comparable open normal
subgroups `V ≤ U` and `i ≤ 0`, the deflation transition maps of `A` (source) and
`B` (target) commute, on `p`-primary components, with the layerwise `p`-primary
map `deflationLayerPPrimaryMap` induced by `f`.

The underlying (non-`p`-primary) square is the naturality of the deflation
natural transformation `tateProfiniteDiagramNatTrans A B f i hi` along the
deflation inverse system, at the poset arrow `V ⟶ U`; restriction to `p`-primary
components is `primaryComponentMap` composition-functoriality.  This is the
general-`f` analogue of `layerPPrimaryQMap_deflation_naturality`
(`CFT/Duality/HomRepLayerPPartIsoDeflationNat.lean`, the `q*` case), and the
fibre-transition compatibility required by the König surjectivity assembly. -/
-- blueprint.tex dual:abstract (ii) Step 3 (p-primary deflation naturality)
theorem deflationLayerPPrimaryMap_transition_naturality
    (U V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) (hi : i ≤ 0) :
    (deflationLayerPPrimaryMap A B f p U i).comp
        (primaryComponentMap
          (tateProfiniteTransition A hVU i hi).hom.toAddMonoidHom p)
      = (primaryComponentMap
          (tateProfiniteTransition B hVU i hi).hom.toAddMonoidHom p).comp
          (deflationLayerPPrimaryMap A B f p V i) := by
  -- Naturality of the deflation natural transformation of `f` along the poset
  -- arrow `V ⟶ U`.  `(tateProfiniteDiagram _ i hi).map (homOfLE hVU)` is defeq to
  -- `tateProfiniteTransition _ hVU i hi` and `.app U` to
  -- `(tateCohomologyFunctor i).map (fixedRepMap A B f U)`, so this is definitionally
  -- the categorical transition/coefficient square below.
  have key :
      tateProfiniteTransition A hVU i hi
          ≫ (_root_.tateCohomologyFunctor i).map (fixedRepMap A B f (U : Subgroup G))
        = (_root_.tateCohomologyFunctor i).map (fixedRepMap A B f (V : Subgroup G))
          ≫ tateProfiniteTransition B hVU i hi :=
    (tateProfiniteDiagramNatTrans A B f i hi).naturality (homOfLE (show V ≤ U from hVU))
  -- Reduce the `p`-primary square to the underlying pointwise identity from `key`.
  ext x
  exact congrArg
    (fun m : (_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (V : Subgroup G)) ⟶
        (_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants B (U : Subgroup G)) =>
        m.hom x.1) key

/-- The **`p`-Sylow restriction of the deflation-limit map** `tateProfiniteMap`
(`i ≤ 0`): the underlying additive map of `tateProfiniteMap A B f i` codomain-
restricted to the profinite `p`-Sylow subgroups `abelianProfinitePSylow`, using
`map_mem_abelianProfinitePSylow`.  Written inline via `AddMonoidHom.codRestrict`
so the type is topology-free (no compactness instance on `↥(tateProfinite B i)`,
which is essential: `B` need not be `Module.Finite ℤ`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (`f_*` on `p`-Sylow parts, deflation regime `i ≤ 0`)
noncomputable def tateProfiniteMapPSylow (i : ℤ) :
    abelianProfinitePSylow p ↥(tateProfinite A i) →+
      abelianProfinitePSylow p ↥(tateProfinite B i) :=
  (((tateProfiniteMap A B f i).hom.toAddMonoidHom).comp
      (abelianProfinitePSylow p ↥(tateProfinite A i)).subtype).codRestrict
    _ (fun x => map_mem_abelianProfinitePSylow
        (tateProfiniteMap A B f i).hom.toAddMonoidHom p x.2)

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem tateProfiniteMapPSylow_coe (i : ℤ)
    (x : abelianProfinitePSylow p ↥(tateProfinite A i)) :
    (tateProfiniteMapPSylow A B f p i x : ↥(tateProfinite B i))
      = (tateProfiniteMap A B f i).hom (x : ↥(tateProfinite A i)) := rfl

omit [TotallyDisconnectedSpace G] in
/-- **The layer projection of a target `p`-Sylow point lands in the layer's
`p`-primary component** (`i ≤ 0`).  For `y` in the profinite `p`-Sylow of the
deflation limit `Ĥⁱ(G,B)`, and every open normal `U`, the layer projection
`tateProfiniteπ B i hi U y` lies in `AddCommGroup.primaryComponent` of the finite
layer `Ĥⁱ(G/U, B^U)`.

No finiteness of the coefficient rep `B` is needed (the layer `B` is **not**
`Module.Finite ℤ` in the duality application).  The argument is purely at the
finite layer: `tateProfiniteπ` is additive, so it sends the profinite `p`-Sylow
into the *layer* `p`-Sylow (`map_mem_abelianProfinitePSylow`); the layer
`Ĥⁱ(G/U, B^U)` is annihilated by `#(G/U) = m · pᵏ` with `p ∤ m`
(`card_smul_tateCohomology`, holding for arbitrary coefficient reps), so a
layer `p`-Sylow element is killed by `pᵏ` (`pow_smul_mem_eq_zero`), i.e. lies in
the layer `p`-primary component. -/
-- blueprint.tex dual:abstract (ii) Step 3 / cf:tate-les-lc(iii)
-- (layer target lands in the `p`-primary part, deflation regime `i ≤ 0`)
theorem tateProfiniteπ_mem_primaryComponent (hp : p.Prime) (i : ℤ) (hi : i ≤ 0)
    (y : abelianProfinitePSylow p ↥(tateProfinite B i)) (U : OpenNormalSubgroup G) :
    tateProfiniteπ B i hi U (y : ↥(tateProfinite B i))
      ∈ AddCommGroup.primaryComponent
          ((_root_.tateCohomologyFunctor i).obj
            (Rep.quotientToInvariants B (U : Subgroup G))) p := by
  -- The layer projection lands in the *layer* `p`-Sylow (additivity of `π_U`).
  have hmem : tateProfiniteπ B i hi U (y : ↥(tateProfinite B i))
      ∈ abelianProfinitePSylow p
          ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants B (U : Subgroup G))) :=
    map_mem_abelianProfinitePSylow (tateProfiniteπ B i hi U).hom.toAddMonoidHom p y.2
  -- The finite layer is annihilated by `#(G/U) = m · pᵏ`, `p ∤ m`.
  set n := Nat.card (G ⧸ (U : Subgroup G)) with hn
  set k := n.factorization p with hk
  set m := ordCompl[p] n with hm
  have hn0 : n ≠ 0 := Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  have hmpos : 0 < m := Nat.ordCompl_pos p hn0
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hmk : m * p ^ k = n := by
    rw [hm, hk, mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self n p
  have hann : ∀ h : (_root_.tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants B (U : Subgroup G)),
      (m * p ^ k) • h = 0 := by
    intro h
    have hc := CFT.Foundations.card_smul_tateCohomology
        (Rep.quotientToInvariants B (U : Subgroup G)) i h
    rwa [← Nat.card_eq_fintype_card, ← hn, ← hmk] at hc
  -- Hence the layer projection is `pᵏ`-torsion, i.e. `p`-primary.
  have hpk : p ^ k • tateProfiniteπ B i hi U (y : ↥(tateProfinite B i)) = 0 :=
    pow_smul_mem_eq_zero hmpos hpm hann hmem
  rw [AddCommGroup.mem_primaryComponent]
  exact ⟨k, hpk⟩

/-- **The layer target as a `p`-primary-component element** (packaging of
`tateProfiniteπ_mem_primaryComponent` for the surjectivity König assembly
`dual-5-1-2-3-3-2-limpass-2-3`).  For `y` in the target profinite `p`-Sylow and
every open normal `U`, this bundles the layer projection with its `p`-primary
membership. -/
-- blueprint.tex dual:abstract (ii) Step 3 (layer target `p`-primary element, `i ≤ 0`)
@[implicit_reducible]
noncomputable def surjTargetLayer (hp : p.Prime) (i : ℤ) (hi : i ≤ 0)
    (y : abelianProfinitePSylow p ↥(tateProfinite B i)) (U : OpenNormalSubgroup G) :
    AddCommGroup.primaryComponent
      ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants B (U : Subgroup G))) p :=
  ⟨tateProfiniteπ B i hi U (y : ↥(tateProfinite B i)),
    tateProfiniteπ_mem_primaryComponent B p hp i hi y U⟩

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem surjTargetLayer_coe (hp : p.Prime) (i : ℤ) (hi : i ≤ 0)
    (y : abelianProfinitePSylow p ↥(tateProfinite B i)) (U : OpenNormalSubgroup G) :
    (surjTargetLayer B p hp i hi y U
        : (_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants B (U : Subgroup G)))
      = tateProfiniteπ B i hi U (y : ↥(tateProfinite B i)) := rfl

omit [TotallyDisconnectedSpace G] in
/-- **Deflation-coherence of the layer target family** (`i ≤ 0`).  For `V ≤ U`
open normal, the deflation transition `tateProfiniteTransition B` sends the
`V`-layer target `surjTargetLayer … V` to the `U`-layer target
`surjTargetLayer … U`, via `primaryComponentMap` of the transition.  This is the
limit-cone compatibility `tateProfiniteπ_comp_transition` transported to the
`p`-primary components; it makes `fun U => surjTargetLayer … U` a coherent family
over the deflation inverse system, as the König assembly `-2-3` needs. -/
-- blueprint.tex profinite-cohom:tate-profinite (limit-cone compatibility on p-primary parts)
theorem surjTargetLayer_transition (hp : p.Prime) (i : ℤ) (hi : i ≤ 0)
    (y : abelianProfinitePSylow p ↥(tateProfinite B i))
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    primaryComponentMap (tateProfiniteTransition B hVU i hi).hom.toAddMonoidHom p
        (surjTargetLayer B p hp i hi y V)
      = surjTargetLayer B p hp i hi y U := by
  apply Subtype.ext
  have h := tateProfiniteπ_comp_transition B i hi hVU
  have hy := congrArg (fun w : tateProfinite B i ⟶ _ => w.hom (y : ↥(tateProfinite B i))) h
  simpa [surjTargetLayer, primaryComponentMap, ModuleCat.comp_apply] using hy

-- `hA` is kept for `port-source`'s signature (rule 5); the proof does not use it.
set_option linter.unusedVariables false in
omit [TotallyDisconnectedSpace G] in
/-- **Injectivity of the deflation-limit `p`-Sylow map** (`i ≤ 0`) from layerwise
`p`-primary injectivity.  No finiteness or compactness is needed: if a `p`-Sylow
limit point `x` is killed by `tateProfiniteMap`, then every layer projection
`π_U x` (which lands in the layer `p`-primary part, as the finite-group layer is
torsion) is killed by the layer `p`-primary map, hence is `0` by layer
injectivity, so `x = 0` by `Concrete.limit_ext`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (deflation limit-passage: injectivity, i ≤ 0)
theorem tateProfiniteMapPSylow_injective (hp : p.Prime) (hA : IsDiscrete A)
    (i : ℤ) (hi : i ≤ 0)
    (hlayer : ∀ U : OpenNormalSubgroup G,
      Function.Injective (deflationLayerPPrimaryMap A B f p U i)) :
    Function.Injective (tateProfiniteMapPSylow A B f p i) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  -- Underlying vanishing: `(tateProfiniteMap A B f i).hom (x : _) = 0`.
  have hx0 : (tateProfiniteMap A B f i).hom (x : ↥(tateProfinite A i)) = 0 := by
    have h : (tateProfiniteMapPSylow A B f p i x : ↥(tateProfinite B i)) = 0 := by
      rw [hx, ZeroMemClass.coe_zero]
    rwa [tateProfiniteMapPSylow_coe] at h
  -- Each layer projection of `x` is `0`.
  have hπ : ∀ U : OpenNormalSubgroup G,
      (tateProfiniteπ A i hi U).hom (x : ↥(tateProfinite A i)) = 0 := by
    intro U
    set πx : ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants A (U : Subgroup G))) :=
      (tateProfiniteπ A i hi U).hom (x : ↥(tateProfinite A i)) with hπxdef
    -- `πx` lies in the *layer* `p`-Sylow (additivity of `π_U`), hence — the finite
    -- layer being `#(G/U)`-torsion (`card_smul_tateCohomology`, no finiteness of
    -- `A` needed) — in its `p`-primary component.  Mirrors the finiteness-free
    -- `tateProfiniteπ_mem_primaryComponent` (the `B`-side analogue).
    have hmemS : πx ∈ abelianProfinitePSylow p
        ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (U : Subgroup G))) :=
      map_mem_abelianProfinitePSylow (tateProfiniteπ A i hi U).hom.toAddMonoidHom p x.2
    have hmemP : πx ∈ AddCommGroup.primaryComponent
        ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (U : Subgroup G))) p := by
      set n := Nat.card (G ⧸ (U : Subgroup G)) with hn
      set k := n.factorization p with hk
      set m := ordCompl[p] n with hm
      have hn0 : n ≠ 0 := Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
      have hmpos : 0 < m := Nat.ordCompl_pos p hn0
      have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
      have hmk : m * p ^ k = n := by
        rw [hm, hk, mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self n p
      have hann : ∀ h : (_root_.tateCohomologyFunctor i).obj
          (Rep.quotientToInvariants A (U : Subgroup G)),
          (m * p ^ k) • h = 0 := by
        intro h
        have hc := CFT.Foundations.card_smul_tateCohomology
            (Rep.quotientToInvariants A (U : Subgroup G)) i h
        rwa [← Nat.card_eq_fintype_card, ← hn, ← hmk] at hc
      have hpk : p ^ k • πx = 0 := pow_smul_mem_eq_zero hmpos hpm hann hmemS
      rw [AddCommGroup.mem_primaryComponent]
      exact ⟨k, hpk⟩
    -- The layer map kills `πx`: the projection-compatibility square applied to `x`,
    -- using `hx0` to vanish the target-side projection.
    have hlayer0 : ((_root_.tateCohomologyFunctor i).map
        (fixedRepMap A B f (U : Subgroup G))).hom πx = 0 := by
      have hcomp := congrArg (fun m => (ModuleCat.Hom.hom m) (x : ↥(tateProfinite A i)))
        (tateProfiniteMap_comp_π A B f i hi U)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomp
      -- hcomp : (πB) ((tateProfiniteMap).hom x) = layermap (πA x)
      rw [hx0, map_zero] at hcomp
      exact hcomp.symm
    -- So `⟨πx, hmemP⟩` is killed by the (injective) layer `p`-primary map, hence `0`.
    have hkill : deflationLayerPPrimaryMap A B f p U i ⟨πx, hmemP⟩ = 0 := by
      apply Subtype.ext
      simpa [deflationLayerPPrimaryMap, primaryComponentMap] using hlayer0
    have hzero : (⟨πx, hmemP⟩ : AddCommGroup.primaryComponent
        ((_root_.tateCohomologyFunctor i).obj
          (Rep.quotientToInvariants A (U : Subgroup G))) p) = 0 :=
      (injective_iff_map_eq_zero _).1 (hlayer U) _ hkill
    have := congrArg Subtype.val hzero
    simpa [hπxdef] using this
  -- `π_U x = 0` for all `U` ⇒ `x = 0` by limit extensionality.
  apply Subtype.ext
  have hmono : Function.Injective ⇑(eqToHom (tateProfinite_of_nonpos A i hi)) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  apply hmono
  rw [ZeroMemClass.coe_zero, map_zero]
  apply Concrete.limit_ext (tateProfiniteDiagram A i hi)
  intro U
  rw [map_zero]
  have hpU : limit.π (tateProfiniteDiagram A i hi) U
      (eqToHom (tateProfinite_of_nonpos A i hi) (x : ↥(tateProfinite A i)))
      = (tateProfiniteπ A i hi U).hom (x : ↥(tateProfinite A i)) := by
    rw [tateProfiniteπ]; rfl
  rw [hpU]
  exact hπ U

/-- **Prime-to-`p` multiplication is injective on a `p`-primary component.** If
`p` is prime, `p ∤ m`, `w` has `p`-power order (`w ∈ primaryComponent X p`) and
`m • w = 0`, then `w = 0`: since `gcd(m, pᵏ) = 1` there are `a, b` with
`a·m + b·pᵏ = 1`, and both `m • w = 0` (hypothesis) and `pᵏ • w = 0`
(primary order) kill `w`.  Mirrors the Bézout argument of
`primaryComponent_le_abelianProfinitePSylow`. -/
-- blueprint.tex profinite-cohom:tate-profinite (prime-to-p division unique in a p-primary group)
theorem eq_zero_of_nsmul_primaryComponent {X : Type*} [AddCommGroup X] {p m : ℕ}
    (hp : p.Prime) (hpm : ¬ p ∣ m) {w : X}
    (hw : w ∈ AddCommGroup.primaryComponent X p) (hmw : m • w = 0) : w = 0 := by
  obtain ⟨k, hk⟩ := (AddCommGroup.mem_primaryComponent).mp hw
  have hcop : Nat.Coprime m (p ^ k) :=
    ((hp.coprime_iff_not_dvd.mpr hpm).symm).pow_right k
  obtain ⟨a, b, hab⟩ : IsCoprime (m : ℤ) ((p ^ k : ℕ) : ℤ) :=
    (Nat.isCoprime_iff_coprime).mpr hcop
  have hpk' : ((p ^ k : ℕ) : ℤ) • w = 0 := by rw [natCast_zsmul]; exact hk
  have hmw' : (m : ℤ) • w = 0 := by rw [natCast_zsmul]; exact hmw
  calc w = (1 : ℤ) • w := (one_zsmul w).symm
    _ = (a * (m : ℤ) + b * ((p ^ k : ℕ) : ℤ)) • w := by rw [hab]
    _ = a • ((m : ℤ) • w) + b • (((p ^ k : ℕ) : ℤ) • w) := by
        rw [add_zsmul, mul_zsmul, mul_zsmul]
    _ = 0 := by rw [hmw', hpk', smul_zero, smul_zero, add_zero]

/-- **Prime-to-`p` multiplication is surjective on a `p`-primary component.** If
`p` is prime and `p ∤ m`, every `w ∈ primaryComponent X p` is `m • (a • w)` for
`a` from a Bézout relation `a·m + b·pᵏ = 1`, and `a • w` again lies in the
(sub)group `primaryComponent X p`.  Mirrors `exists_nsmul_pSylow`. -/
-- blueprint.tex profinite-cohom:tate-profinite (prime-to-p division exists in a p-primary group)
theorem exists_nsmul_primaryComponent {X : Type*} [AddCommGroup X] {p m : ℕ}
    (hp : p.Prime) (hpm : ¬ p ∣ m) {w : X}
    (hw : w ∈ AddCommGroup.primaryComponent X p) :
    ∃ z ∈ AddCommGroup.primaryComponent X p, m • z = w := by
  obtain ⟨k, hk⟩ := (AddCommGroup.mem_primaryComponent).mp hw
  have hcop : Nat.Coprime m (p ^ k) :=
    ((hp.coprime_iff_not_dvd.mpr hpm).symm).pow_right k
  obtain ⟨a, b, hab⟩ : IsCoprime (m : ℤ) ((p ^ k : ℕ) : ℤ) :=
    (Nat.isCoprime_iff_coprime).mpr hcop
  have hpk' : ((p ^ k : ℕ) : ℤ) • w = 0 := by rw [natCast_zsmul]; exact hk
  refine ⟨a • w, (AddCommGroup.primaryComponent X p).zsmul_mem hw a, ?_⟩
  calc m • (a • w)
      = ((m : ℤ) * a) • w := by rw [← natCast_zsmul (n := m), mul_smul]
    _ = ((1 : ℤ) - b * ((p ^ k : ℕ) : ℤ)) • w := by
        rw [show (m : ℤ) * a = 1 - b * ((p ^ k : ℕ) : ℤ) from by linarith [hab]]
    _ = w - b • (((p ^ k : ℕ) : ℤ) • w) := by rw [sub_smul, one_smul, mul_smul]
    _ = w := by rw [hpk', smul_zero, sub_zero]

omit [TotallyDisconnectedSpace G] in
/-- **A limit point all of whose layer projections are `p`-primary lies in the
profinite `p`-Sylow** (`i ≤ 0`), with *no* finiteness hypothesis on `A`.  For `m`
coprime to `p`, each layer projection — being `p`-primary — has a **unique** `m`-th
divisor inside the layer's `p`-primary component (`m•` is bijective on a `p`-primary
group, since `m` is a unit modulo the element's `p`-power order); by that
uniqueness the divisors are automatically compatible along the deflation
transitions, so they assemble (via `Types.isLimitEquivSections`) into a global
`m`-th divisor of `x`.  This is the finiteness-free divisibility limit-passage
used in the surjectivity proof: no König / compactness argument is required
because prime-to-`p` division is unique in a `p`-primary group. -/
-- blueprint.tex profinite-cohom:tate-profinite (p-primary divisibility limit-passage, i ≤ 0)
theorem mem_abelianProfinitePSylow_of_forall_layer_primaryComponent
    (hp : p.Prime) (i : ℤ) (hi : i ≤ 0) (x : ↥(tateProfinite A i))
    (hx : ∀ U : OpenNormalSubgroup G,
      (tateProfiniteπ A i hi U).hom x ∈
        AddCommGroup.primaryComponent
          ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (U : Subgroup G))) p) :
    x ∈ abelianProfinitePSylow p ↥(tateProfinite A i) := by
  classical
  rw [mem_abelianProfinitePSylow]
  intro m hm hpm
  let objf : OpenNormalSubgroup G → Type := fun U =>
    { z : AddCommGroup.primaryComponent
        ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (U : Subgroup G))) p //
      m • (z : (_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (U : Subgroup G)))
        = (tateProfiniteπ A i hi U).hom x }
  let Fib : OpenNormalSubgroup G ⥤ Type := {
    obj := objf
    map := fun {V U} φ => TypeCat.ofHom (fun (z : objf V) =>
      (⟨primaryComponentMap
          (tateProfiniteTransition A (fun _ hxx => (leOfHom φ) hxx) i hi).hom.toAddMonoidHom p
          z.1, by
        set hVU : (V : Subgroup G) ≤ (U : Subgroup G) := fun _ hxx => (leOfHom φ) hxx with hVUdef
        have hcompat : (tateProfiniteTransition A hVU i hi).hom
            ((tateProfiniteπ A i hi V).hom x) = (tateProfiniteπ A i hi U).hom x := by
          have hc := congrArg
            (fun t : (tateProfinite A i ⟶ _) => (ModuleCat.Hom.hom t) x)
            (tateProfiniteπ_comp_transition A i hi hVU)
          simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using hc
        change m • ((tateProfiniteTransition A hVU i hi).hom (z.1 : _))
          = (tateProfiniteπ A i hi U).hom x
        rw [← map_nsmul, z.2, hcompat]⟩ : objf U))
    map_id := fun U => by
      ext z
      simp only [TypeCat.ofHom, ConcreteCategory.hom_ofHom,
        primaryComponentMap, AddMonoidHom.codRestrict_apply, AddMonoidHom.coe_comp,
        Function.comp_apply, AddSubgroup.coe_subtype, LinearMap.toAddMonoidHom_coe]
      rw [show (tateProfiniteTransition A (fun _ hxx => (leOfHom (𝟙 U)) hxx) i hi)
            = 𝟙 _ from tateProfiniteTransition_self A i hi]
      rfl
    map_comp := fun {V U W} φ ψ => by
      ext z
      simp only [TypeCat.ofHom, ConcreteCategory.hom_ofHom,
        primaryComponentMap, AddMonoidHom.codRestrict_apply, AddMonoidHom.coe_comp,
        Function.comp_apply, AddSubgroup.coe_subtype, LinearMap.toAddMonoidHom_coe]
      have hc := tateProfiniteTransition_comp A (fun _ hxx => (leOfHom φ) hxx)
        (fun _ hxx => (leOfHom ψ) hxx) i hi
      have happ := congrArg (fun t : (_ ⟶ _) => (ModuleCat.Hom.hom t) z.1.1) hc
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
      exact happ.symm }
  have hsub : ∀ U : OpenNormalSubgroup G, Subsingleton (Fib.obj U) := by
    intro U
    refine ⟨fun z z' => Subtype.ext (Subtype.ext ?_)⟩
    apply eq_of_sub_eq_zero
    apply eq_zero_of_nsmul_primaryComponent hp hpm
      ((AddCommGroup.primaryComponent _ p).sub_mem z.1.2 z'.1.2)
    rw [smul_sub, z.2, z'.2, sub_self]
  have hne : ∀ U : OpenNormalSubgroup G, Nonempty (Fib.obj U) := fun U => by
    obtain ⟨z, hzmem, hz⟩ := exists_nsmul_primaryComponent hp hpm (hx U)
    exact ⟨⟨⟨z, hzmem⟩, hz⟩⟩
  let σ : ∀ U : OpenNormalSubgroup G, Fib.obj U := fun U => (hne U).some
  have hσ : ∀ {V U : OpenNormalSubgroup G} (φ : V ⟶ U), Fib.map φ (σ V) = σ U :=
    fun {_ _} _ => Subsingleton.elim _ _
  let e := Types.isLimitEquivSections
    (isLimitOfPreserves (forget (ModuleCat.{0} ℤ)) (limit.isLimit (tateProfiniteDiagram A i hi)))
  have hsec : (fun U => ((σ U).1 : _).1) ∈
      (tateProfiniteDiagram A i hi ⋙ forget (ModuleCat.{0} ℤ)).sections := by
    intro V U φ
    exact congrArg (fun t => Subtype.val (Subtype.val t)) (hσ φ)
  set zlim : ↥(limit (tateProfiniteDiagram A i hi)) := e.symm ⟨fun U => ((σ U).1 : _).1, hsec⟩
    with hzlimdef
  let eqE : ↥(tateProfinite A i) ≃+ ↥(limit (tateProfiniteDiagram A i hi)) :=
    (eqToIso (tateProfinite_of_nonpos A i hi)).toLinearEquiv.toAddEquiv
  have hπzlim : ∀ U : OpenNormalSubgroup G,
      limit.π (tateProfiniteDiagram A i hi) U zlim = ((σ U).1 : _).1 := fun U =>
    Types.isLimitEquivSections_symm_apply
      (isLimitOfPreserves (forget (ModuleCat.{0} ℤ))
        (limit.isLimit (tateProfiniteDiagram A i hi)))
      ⟨fun U => ((σ U).1 : _).1, hsec⟩ U
  have hπz : ∀ U : OpenNormalSubgroup G,
      (tateProfiniteπ A i hi U).hom (eqE.symm zlim) = ((σ U).1 : _).1 := by
    intro U
    have hc : (eqToHom (tateProfinite_of_nonpos A i hi)).hom (eqE.symm zlim) = zlim := by
      change eqE (eqE.symm zlim) = zlim
      exact eqE.apply_symm_apply zlim
    have hunf : (tateProfiniteπ A i hi U).hom (eqE.symm zlim)
        = limit.π (tateProfiniteDiagram A i hi) U
            ((eqToHom (tateProfinite_of_nonpos A i hi)).hom (eqE.symm zlim)) := rfl
    rw [hunf, hc]
    exact hπzlim U
  refine ⟨eqE.symm zlim, ?_⟩
  have hmono := (ModuleCat.mono_iff_injective (eqToHom (tateProfinite_of_nonpos A i hi))).1
    inferInstance
  apply hmono
  apply Concrete.limit_ext (tateProfiniteDiagram A i hi)
  intro U
  have hL : limit.π (tateProfiniteDiagram A i hi) U
      (eqToHom (tateProfinite_of_nonpos A i hi) (m • eqE.symm zlim))
      = (tateProfiniteπ A i hi U).hom (m • eqE.symm zlim) := by
    rw [tateProfiniteπ]; rfl
  have hR : limit.π (tateProfiniteDiagram A i hi) U
      (eqToHom (tateProfinite_of_nonpos A i hi) x)
      = (tateProfiniteπ A i hi U).hom x := by
    rw [tateProfiniteπ]; rfl
  rw [hL, hR, map_nsmul, hπz U]
  exact (σ U).2

-- BUMP: A.1 — `default`-only carrier/`eqToHom` seams in the Tate-profinite layer; Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
-- `hA` is kept for `port-source`'s signature (rule 5); the proof does not use it.
set_option linter.unusedVariables false in
omit [TotallyDisconnectedSpace G] in
/-- **Surjectivity of the deflation-limit `p`-Sylow map** (`i ≤ 0`) from layerwise
`p`-primary bijectivity — the "`p`-Sylow commutes with the deflation inverse
limit" step.  For `y` in the target `p`-Sylow, each layer projection `π_U y` has a
**unique** `p`-primary preimage under the bijective layer `p`-primary map; by
naturality of the layer maps along the deflation transitions these unique
preimages are automatically compatible, so they assemble into a limit point `x`
(also `p`-primary) with `tateProfiniteMap x = y`.  No finiteness or compactness /
König argument is needed — bijectivity of the layer maps supplies the uniqueness
that forces compatibility. -/
-- blueprint.tex dual:abstract (ii) Step 3 (deflation limit-passage: surjectivity, i ≤ 0)
theorem tateProfiniteMapPSylow_surjective (hp : p.Prime) (hA : IsDiscrete A)
    (i : ℤ) (hi : i ≤ 0)
    (hlayer : ∀ U : OpenNormalSubgroup G,
      Function.Bijective (deflationLayerPPrimaryMap A B f p U i)) :
    Function.Surjective (tateProfiniteMapPSylow A B f p i) := by
  classical
  intro y
  let objf : OpenNormalSubgroup G → Type := fun U =>
    { z : AddCommGroup.primaryComponent
        ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (U : Subgroup G))) p //
      deflationLayerPPrimaryMap A B f p U i z = surjTargetLayer B p hp i hi y U }
  let Fib : OpenNormalSubgroup G ⥤ Type := {
    obj := objf
    map := fun {V U} φ => TypeCat.ofHom (fun (z : objf V) =>
      (⟨primaryComponentMap
          (tateProfiniteTransition A (fun _ hxx => (leOfHom φ) hxx) i hi).hom.toAddMonoidHom p
          z.1, by
        have hnat := DFunLike.congr_fun
          (deflationLayerPPrimaryMap_transition_naturality A B f p U V
            (fun _ hxx => (leOfHom φ) hxx) i hi) z.1
        simp only [AddMonoidHom.coe_comp, Function.comp_apply] at hnat
        rw [hnat, z.2]
        exact surjTargetLayer_transition B p hp i hi y (fun _ hxx => (leOfHom φ) hxx)⟩ : objf U))
    map_id := fun U => by
      ext z
      simp only [TypeCat.ofHom, ConcreteCategory.hom_ofHom,
        primaryComponentMap, AddMonoidHom.codRestrict_apply, AddMonoidHom.coe_comp,
        Function.comp_apply, AddSubgroup.coe_subtype, LinearMap.toAddMonoidHom_coe]
      rw [show (tateProfiniteTransition A (fun _ hxx => (leOfHom (𝟙 U)) hxx) i hi)
            = 𝟙 _ from tateProfiniteTransition_self A i hi]
      rfl
    map_comp := fun {V U W} φ ψ => by
      ext z
      simp only [TypeCat.ofHom, ConcreteCategory.hom_ofHom,
        primaryComponentMap, AddMonoidHom.codRestrict_apply, AddMonoidHom.coe_comp,
        Function.comp_apply, AddSubgroup.coe_subtype, LinearMap.toAddMonoidHom_coe]
      have hc := tateProfiniteTransition_comp A (fun _ hxx => (leOfHom φ) hxx)
        (fun _ hxx => (leOfHom ψ) hxx) i hi
      have happ := congrArg (fun t : (_ ⟶ _) => (ModuleCat.Hom.hom t) z.1.1) hc
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
      exact happ.symm }
  -- Each fibre is a *subsingleton* (the layer `p`-primary map is injective, so a
  -- layer preimage of `surjTargetLayer … U` is unique) and nonempty (it is
  -- surjective).  Hence the unique layer preimages assemble into a section with no
  -- finiteness / König argument: a transition image lands in the same subsingleton
  -- fibre as `σ U`, so compatibility is automatic (`Subsingleton.elim`).
  have hsub : ∀ U : OpenNormalSubgroup G, Subsingleton (Fib.obj U) := fun U =>
    ⟨fun z z' => Subtype.ext ((hlayer U).1 (z.2.trans z'.2.symm))⟩
  have hne : ∀ U : OpenNormalSubgroup G, Nonempty (Fib.obj U) := fun U => by
    obtain ⟨z, hz⟩ := (hlayer U).2 (surjTargetLayer B p hp i hi y U)
    exact ⟨⟨z, hz⟩⟩
  let σ : ∀ U : OpenNormalSubgroup G, Fib.obj U := fun U => (hne U).some
  have hσ : ∀ {V U : OpenNormalSubgroup G} (φ : V ⟶ U), Fib.map φ (σ V) = σ U :=
    fun {_ _} _ => Subsingleton.elim _ _
  let e := Types.isLimitEquivSections
    (isLimitOfPreserves (forget (ModuleCat.{0} ℤ)) (limit.isLimit (tateProfiniteDiagram A i hi)))
  have hsec : (fun U => ((σ U).1 : _).1) ∈
      (tateProfiniteDiagram A i hi ⋙ forget (ModuleCat.{0} ℤ)).sections := by
    intro V U φ
    exact congrArg (fun t => Subtype.val (Subtype.val t)) (hσ φ)
  set zlim : ↥(limit (tateProfiniteDiagram A i hi)) := e.symm ⟨fun U => ((σ U).1 : _).1, hsec⟩
    with hzlimdef
  let eqE : ↥(tateProfinite A i) ≃+ ↥(limit (tateProfiniteDiagram A i hi)) :=
    (eqToIso (tateProfinite_of_nonpos A i hi)).toLinearEquiv.toAddEquiv
  have hπzlim : ∀ U : OpenNormalSubgroup G,
      limit.π (tateProfiniteDiagram A i hi) U zlim = ((σ U).1 : _).1 := fun U =>
    Types.isLimitEquivSections_symm_apply
      (isLimitOfPreserves (forget (ModuleCat.{0} ℤ))
        (limit.isLimit (tateProfiniteDiagram A i hi)))
      ⟨fun U => ((σ U).1 : _).1, hsec⟩ U
  have hπz : ∀ U : OpenNormalSubgroup G,
      (tateProfiniteπ A i hi U).hom (eqE.symm zlim) = ((σ U).1 : _).1 := by
    intro U
    have hc : (eqToHom (tateProfinite_of_nonpos A i hi)).hom (eqE.symm zlim) = zlim := by
      change eqE (eqE.symm zlim) = zlim
      exact eqE.apply_symm_apply zlim
    -- BUMP (A.1, translation 3): state the pointwise composite directly; `rw [tateProfiniteπ,
    -- ModuleCat.hom_comp, LinearMap.comp_apply]` no longer matches across the
    -- `tateProfinite A i` / `limit D` seam (same shape as `ProfiniteCohomology.Tate:861`).
    change (limit.π (tateProfiniteDiagram A i hi) U)
      ((eqToHom (tateProfinite_of_nonpos A i hi)) (eqE.symm zlim)) = ((σ U).1 : _).1
    rw [hc]
    exact hπzlim U
  have hxmem : eqE.symm zlim ∈ abelianProfinitePSylow p ↥(tateProfinite A i) :=
    mem_abelianProfinitePSylow_of_forall_layer_primaryComponent A p hp i hi (eqE.symm zlim)
      (fun U => by rw [hπz U]; exact (σ U).1.2)
  refine ⟨⟨eqE.symm zlim, hxmem⟩, ?_⟩
  apply Subtype.ext
  rw [tateProfiniteMapPSylow_coe]
  have hmonoB : Function.Injective ⇑(eqToHom (tateProfinite_of_nonpos B i hi)) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  apply hmonoB
  apply Concrete.limit_ext (tateProfiniteDiagram B i hi)
  intro U
  have hpUL : limit.π (tateProfiniteDiagram B i hi) U
      (eqToHom (tateProfinite_of_nonpos B i hi)
        ((tateProfiniteMap A B f i).hom (eqE.symm zlim)))
      = (tateProfiniteπ B i hi U).hom ((tateProfiniteMap A B f i).hom (eqE.symm zlim)) := by
    rw [tateProfiniteπ]; rfl
  have hpUR : limit.π (tateProfiniteDiagram B i hi) U
      (eqToHom (tateProfinite_of_nonpos B i hi) (y : ↥(tateProfinite B i)))
      = (tateProfiniteπ B i hi U).hom (y : ↥(tateProfinite B i)) := by
    rw [tateProfiniteπ]; rfl
  rw [hpUL, hpUR]
  have hcomp := congrArg
    (fun mm : (tateProfinite A i ⟶ _) => (ModuleCat.Hom.hom mm) (eqE.symm zlim))
    (tateProfiniteMap_comp_π A B f i hi U)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomp
  rw [hcomp, hπz U]
  have h2 := congrArg Subtype.val (σ U).2
  simp only [deflationLayerPPrimaryMap, primaryComponentMap, AddMonoidHom.codRestrict_apply,
    AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype] at h2
  rw [surjTargetLayer_coe] at h2
  exact h2

omit [TotallyDisconnectedSpace G] in
/-- **Bijectivity of the deflation-limit `p`-Sylow map** (`i ≤ 0`) from layerwise
`p`-primary bijectivity.  Combines `tateProfiniteMapPSylow_injective` and
`tateProfiniteMapPSylow_surjective`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (deflation limit-passage: bijectivity, i ≤ 0)
theorem tateProfiniteMapPSylow_bijective (hp : p.Prime) (hA : IsDiscrete A)
    (i : ℤ) (hi : i ≤ 0)
    (hlayer : ∀ U : OpenNormalSubgroup G,
      Function.Bijective (deflationLayerPPrimaryMap A B f p U i)) :
    Function.Bijective (tateProfiniteMapPSylow A B f p i) :=
  ⟨tateProfiniteMapPSylow_injective A B f p hp hA i hi (fun U => (hlayer U).1),
   tateProfiniteMapPSylow_surjective A B f p hp hA i hi hlayer⟩

/-- **The nonpositive deflation limit-passage of a layerwise `p`-primary iso.**
For `G` profinite, a prime-degree `i ≤ 0`, and a morphism `f : A ⟶ B` of discrete
`Rep ℤ G` (no module-finiteness on either coefficient rep), whose finite-layer
Tate `p`-primary maps are all bijective, `f` induces an `AddEquiv` on the profinite
`p`-Sylow subgroups of the deflation-limit Tate groups
`Ĥⁱ(G,A)(p) ≃+ Ĥⁱ(G,B)(p)`.  Packaged from the bijective `tateProfiniteMapPSylow`
via `AddEquiv.ofBijective`. -/
-- blueprint.tex dual:abstract (ii) Step 3 / profinite-cohom:tate-profinite
-- (deflation limit-passage iso)
noncomputable def tateProfiniteDeflationPSylowIso
    (hp : p.Prime) (hA : IsDiscrete A) (i : ℤ) (hi : i ≤ 0)
    (hlayer : ∀ U : OpenNormalSubgroup G,
      Function.Bijective (deflationLayerPPrimaryMap A B f p U i)) :
    abelianProfinitePSylow p ↥(tateProfinite A i) ≃+
      abelianProfinitePSylow p ↥(tateProfinite B i) :=
  AddEquiv.ofBijective (tateProfiniteMapPSylow A B f p i)
    (tateProfiniteMapPSylow_bijective A B f p hp hA i hi hlayer)

end DeflationLimPass

end CFT.Duality
