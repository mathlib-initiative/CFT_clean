/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLES

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundary

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESCompositeZero

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactInput

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroIsoQuotNaturality

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESAMiddleLimitCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESExactA''Limit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESExactA''ZeroLimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESQuotZeroInput

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESQuotZeroLimitIso

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESUNNormQuotZeroLimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESUNNormQuotZeroLimitExact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESUNResidualQuotZeroTermIso


/-!
# Part 9: the level-compact Tate long exact sequence `\label{cf:tate-les-lc}`(i)

This module *states* the negative-range level-compact Tate long exact sequence,
blueprint `\label{cf:tate-les-lc}`(i) (blueprint.tex ~7315–7350).  It lives in a
separate module from `TateLES.lean` (which houses `flexibility`) because the
boundary map `tateδLES` of `TateLESBoundary.lean` transitively imports `TateLES`
(via `TateLESBoundaryZero`, for the terminal `δ⁻¹`); putting the LES statement
back into `TateLES.lean` would create an import cycle.

For a left-exact sequence `0 → A' →ⁱ A →ʲ A''` of level-compact `G`-modules
(`i` injective, `im i = ker j`, `j` **not** assumed surjective) satisfying the
explicit level-compact surjectivity hypothesis `UNSurjHyp A A'' j`
(`\label{cf:tate-les-lc-surj}`), blueprint `\label{cf:tate-les-lc}`(i) gives a
long exact Tate cohomology sequence in the negative range, ending at `Θ⁰`:
```
⋯ → Θ⁻ⁿ(G,A') → Θ⁻ⁿ(G,A) → Θ⁻ⁿ(G,A'') → ⋯ → Θ⁰(G,A') → Θ⁰(G,A) → Θ⁰(G,A'').
```
We encode this sequence node by node via `ShortComplex.Exact` on the profinite
Tate objects `tateProfinite A' n`, `tateProfinite A n`, `tateProfinite A'' n`
(objects of `ModuleCat k`).  The same-degree maps are `tateLESMapι` (`A' → A`) /
`tateLESMapj` (`A → A''`) from `TateLESDefs`, and the negative-range connecting
map is `tateδLES` (`class-formations-2-1-3-1`).

All hypotheses of the proposition are carried on every exactness statement — the
sequence exists as a whole only under the full hypothesis set, so this is the
faithful reading (no hypothesis is added or dropped relative to the blueprint).

Parts (ii) (unbounded two-sided LES gluing to `foundations:les`) and (iii)
(`p`-primary refinement) of `cf:tate-les-lc` are scaffolded separately in
`class-formations-2-3-1` and `class-formations-2-3-2`, since each needs machinery
(an unbounded profinite connecting map / the `p`-primary component functor on the
profinite Tate objects) not required for (i).

Every proof is deferred to `class-formations-6`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable {A' A A'' : Rep k G} (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap)
  (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
  (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
  (h : UNSurjHyp A A'' j)

/-- The short complex `Θⁿ(G,A') → Θⁿ(G,A) → Θⁿ(G,A'')` of `cf:tate-les-lc`(i) at
the middle node `Θⁿ(G,A)` (any degree `n`).  The composite is zero because
`i ≫ j = 0`, whence `tateProfiniteMap` of the composite vanishes. -/
-- blueprint.tex cf:tate-les-lc (the node Θⁿ(G,A))
@[implicit_reducible]
noncomputable def tateLESComplexA (n : ℤ) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (tateLESMapι A' A i n) (tateLESMapj A A'' j n)
    (by
      -- functoriality: `tateProfiniteMap i ≫ tateProfiniteMap j = tateProfiniteMap (i ≫ j)`,
      -- and `i ≫ j = 0` (`hij`) sends this to the zero map (`tateProfiniteMap_zero_all`).
      simp only [tateLESMapι, tateLESMapj]
      rw [← tateProfiniteMap_comp, hij, tateProfiniteMap_zero_all])

/-- The short complex `Θⁿ(G,A) → Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A')` of `cf:tate-les-lc`(i)
at the node `Θⁿ(G,A'')` (negative range `n ≤ -1`, where the boundary `δⁿ` is
defined). -/
-- blueprint.tex cf:tate-les-lc (the node Θⁿ(G,A''), n ≤ -1)
@[implicit_reducible]
noncomputable def tateLESComplexA'' (n : ℤ) (hn : n ≤ -1) :
    ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (tateLESMapj A A'' j n)
    (tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn)
    (tateLESMapj_comp_tateδLES i j hij hexact hmono hA' hA hA'' hi hj h n hn)

/-- The short complex `Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A') → Θⁿ⁺¹(G,A)` of
`cf:tate-les-lc`(i) at the node `Θⁿ⁺¹(G,A')` (negative range `n ≤ -1`, i.e. the
target degree `n+1 ≤ 0`). -/
-- blueprint.tex cf:tate-les-lc (the node Θⁿ⁺¹(G,A'), n ≤ -1)
@[implicit_reducible]
noncomputable def tateLESComplexA' (n : ℤ) (hn : n ≤ -1) :
    ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn)
    (tateLESMapι A' A i (n + 1))
    (tateδLES_comp_tateLESMapι i j hij hexact hmono hA' hA hA'' hi hj h n hn)

/-- The **finite-layer middle-node limit short complex** of `cf:tate-les-lc`(i),
for `n ≤ -1`: the cofiltered limit (over the cofinal subcategory
`J := (unNormImageSurjProperty A A'' j).FullSubcategory`) of the finite-layer
middle complexes `Θⁿ(G/V,A'(V)) →ⁱ Θⁿ(G/V,\UN_V(A)) →ʲ Θⁿ(G/V,\UN_V(A''))`.
Here the maps are `limMap` of the layer natural transformations `unTateMiddleι`
(`α`) / `unTateMiddlej` (`β`) of `TateLESLimitExactInput.lean`; the composite is
zero by `unTateMiddle_comp_zero` transported through `limMap_comp_eq_zero'`.

This is the limit-side model that `tateLESComplexA` is identified with via the
flexibility isos (see `tateLESAMiddleIso`). -/
-- blueprint.tex cf:tate-les-lc (i) (middle-node limit short complex, n ≤ -1)
@[implicit_reducible]
noncomputable def tateLESAMiddleLimitComplex (n : ℤ) (hn : n ≤ -1) :
    ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk
    (limMap (unTateMiddleι A' A A'' i j hij hexact hmono n hn))
    (limMap (unTateMiddlej A A'' j n hn))
    (ContinuousCohomology.limMap_comp_eq_zero' _ _
      (unTateMiddle_comp_zero A' A A'' i j hij hexact hmono n hn))

omit [TotallyDisconnectedSpace G] in
include hexact hmono hA' hA hA'' hi hj h in
/-- **Middle-node limit exactness** (`cf:tate-les-lc`(i), `n ≤ -1`).  The
cofiltered-limit middle complex `tateLESAMiddleLimitComplex` is exact at its
middle node.

Proof route (deferred to `class-formations-6-2-2-1-1`): apply the general
compact cofiltered-limit exactness engine
`ContinuousCohomology.shortComplex_limit_exact_of_compact` to `α =
unTateMiddleι`, `β = unTateMiddlej` at degree `n`.  The statement is over general
`CommRing k`, so the *finite* specialization
(`shortComplex_limit_exact_of_finite`, only available at `Rep ℤ` /
`Module.Finite ℤ` via `unTateMiddleF₁_finite`) does not apply; the per-layer
compact-Hausdorff topology on the Tate-cohomology layers `Θⁿ(G/V,·(V))` comes
from `wholeLayerTopology`/`LayerTateCompact.lean` (general `k`, needs the
level-compactness hypotheses `hA'`/`hA`), and the per-object exactness is
`unTateMiddleExact`. -/
-- blueprint.tex cf:tate-les-lc (i) (middle-node limit exactness, n ≤ -1)
theorem tateLESAMiddleLimitExact (n : ℤ) (hn : n ≤ -1) :
    (tateLESAMiddleLimitComplex i j hij hexact hmono n hn).Exact :=
  unTateMiddleLimitExact A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn

/-- **Abstract middle-node square-leg combinator.**  After testing a
`ShortComplex.isoMk` commuting square against a limit projection `π₃`, the leg
equality reduces — over *abstract* morphisms (ELABORATION technique 5, so the
cross-family `flexibilityLimit` defeq is unified once at `exact`-time rather than
re-`whnf`'d by `rw`) — to: `limMap`-projection compatibility `hLβ`, the two
cofinality projection identities `hπ2`/`hπ3`, the layer-map identification `hβ`,
and the flexibility projection bridge `hbridge`. -/
theorem middleSquareLeg {C : Type*} [Category C]
    {P R M₂ L₂ L₃ Q₂ Q₃ M₃ : C}
    (g : P ⟶ R) (fa : P ⟶ M₂) (ri₂ : M₂ ⟶ L₂) (Lβ : L₂ ⟶ L₃)
    (π₂ : L₂ ⟶ Q₂) (βapp : Q₂ ⟶ Q₃) (π₃ : L₃ ⟶ Q₃)
    (fa'' : R ⟶ M₃) (ri₃ : M₃ ⟶ L₃) (qA : M₂ ⟶ Q₂) (qA'' : M₃ ⟶ Q₃) (gmap : Q₂ ⟶ Q₃)
    (hLβ : Lβ ≫ π₃ = π₂ ≫ βapp)
    (hπ2 : ri₂ ≫ π₂ = qA)
    (hπ3 : ri₃ ≫ π₃ = qA'')
    (hβ : βapp = gmap)
    (hbridge : g ≫ fa'' ≫ qA'' = fa ≫ qA ≫ gmap) :
    ((fa ≫ ri₂) ≫ Lβ) ≫ π₃ = (g ≫ fa'' ≫ ri₃) ≫ π₃ := by
  calc ((fa ≫ ri₂) ≫ Lβ) ≫ π₃
      = fa ≫ ri₂ ≫ Lβ ≫ π₃ := by simp only [Category.assoc]
    _ = fa ≫ ri₂ ≫ π₂ ≫ βapp := by rw [hLβ]
    _ = fa ≫ (ri₂ ≫ π₂) ≫ βapp := by simp only [Category.assoc]
    _ = fa ≫ qA ≫ gmap := by rw [hπ2, hβ]
    _ = g ≫ fa'' ≫ qA'' := hbridge.symm
    _ = g ≫ fa'' ≫ ri₃ ≫ π₃ := by rw [hπ3]
    _ = (g ≫ fa'' ≫ ri₃) ≫ π₃ := by simp only [Category.assoc]

omit [TotallyDisconnectedSpace G] in
/-- The cofinality iso `unFlexibilityLimitRestrictedIso` read through a limit projection:
its inverse followed by the `V`-projection is the flexibility-limit projection at `V.obj`.
The inverse-side form of `unFlexibilityLimitRestrictedIso_hom_π`, consumed by the square
legs of `tateLESAMiddleIso`, `tateLESA''Iso` and `tateLESA''ZeroIso`. -/
theorem flexRestrictedInv_π {B : Rep k G} (F : UNFlexibleFamily B) (m : ℤ)
    (hm : m ≤ -1) (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (unFlexibilityLimitRestrictedIso A'' j h F m hm).inv
        ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙ F.flexibilityDiagram m hm) V
      = F.flexibilityLimitπ m hm V.obj := by
  rw [Iso.inv_comp_eq]
  exact (unFlexibilityLimitRestrictedIso_hom_π A'' j h F m hm V).symm

/-- The `j`-side square leg shared by `tateLESAMiddleIso` and `tateLESA''Iso`, tested
against the limit projection at `V`: `tateProfiniteMap j` is `limMap unTateMiddlej` through
the flexibility + cofinality term isos (`middleSquareLeg` +
`tateProfiniteMap_comp_flexibilityLimitπ_bridge`). -/
theorem jSquareLeg (n : ℤ) (hn : n ≤ -1)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (((flexibility hA (univNormFamily A) (fun V => layerUniversalNorms_isClosed hA V) hn).hom ≫
        (unFlexibilityLimitRestrictedIso A'' j h (unUnivNormFamily A) n hn).inv) ≫
        limMap (unTateMiddlej A A'' j n hn)) ≫ limit.π (unTateMiddleF₃ A A'' j n hn) V =
      (tateProfiniteMap A A'' j n ≫
        (flexibility hA'' (univNormFamily A'')
          (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom ≫
        (unFlexibilityLimitRestrictedIso A'' j h (unUnivNormFamily A'') n hn).inv) ≫
        limit.π (unTateMiddleF₃ A A'' j n hn) V :=
  middleSquareLeg
    (tateProfiniteMap A A'' j n)
    (flexibility hA (univNormFamily A) (fun V => layerUniversalNorms_isClosed hA V) hn).hom
    (unFlexibilityLimitRestrictedIso A'' j h (unUnivNormFamily A) n hn).inv
    (limMap (unTateMiddlej A A'' j n hn))
    (limit.π (unTateMiddleF₂ A A'' j n hn) V)
    ((unTateMiddlej A A'' j n hn).app V)
    (limit.π (unTateMiddleF₃ A A'' j n hn) V)
    (flexibility hA'' (univNormFamily A'') (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom
    (unFlexibilityLimitRestrictedIso A'' j h (unUnivNormFamily A'') n hn).inv
    ((unUnivNormFamily A).flexibilityLimitπ n hn V.obj)
    ((unUnivNormFamily A'').flexibilityLimitπ n hn V.obj)
    ((tateCohomologyFunctor n).map (unNormImageRepHom A A'' j V.obj))
    (limMap_π (unTateMiddlej A A'' j n hn) V)
    (flexRestrictedInv_π j h (unUnivNormFamily A) n hn V)
    (flexRestrictedInv_π j h (unUnivNormFamily A'') n hn V)
    (unTateMiddlej_app A A'' j n hn V)
    (tateProfiniteMap_comp_flexibilityLimitπ_bridge A A'' j hA hA'' n hn V.obj)

include hexact hmono hA' hA hA'' hi hj h in
/-- **Middle-node profinite ≅ limit identification** (`cf:tate-les-lc`(i),
`n ≤ -1`).  The profinite middle short complex `tateLESComplexA` is isomorphic to
the finite-layer limit short complex `tateLESAMiddleLimitComplex`.

Proof route (`class-formations-6-2-2-1-2`): three flexibility +
cofinality term isos `tateProfinite A' n ≅ limit F₁`, `tateProfinite A n ≅
limit F₂`, `tateProfinite A'' n ≅ limit F₃` (from `flexibility` composed with
`unFlexibilityLimitRestrictedIso`), plus the two `ShortComplex.isoMk` square
commutations proved by `limit.hom_ext` using the projection-naturality bridges
(`tateProfiniteMap_comp_flexibilityLimitπ_bridge` on the `j`-side and a
general-degree residual analogue on the `i`-side). -/
-- blueprint.tex cf:tate-les-lc (i) (middle-node profinite/limit iso, n ≤ -1)
noncomputable def tateLESAMiddleIso (n : ℤ) (hn : n ≤ -1) :
    tateLESComplexA i j hij n ≅ tateLESAMiddleLimitComplex i j hij hexact hmono n hn := by
  -- Length (~50 lines): the bulk is explicit arguments to the abstract combinators
  -- (`middleSquareLeg`, `jSquareLeg`, `flexRestrictedInv_π`, extracted here so the
  -- cross-family defeqs unify once at `exact`). Further shortening would need a
  -- bundled "flexibility + cofinality" term-iso definition; not a wrong construction.
  -- Strategy is the direct `ShortComplex.isoMk` route, not circular.
  -- The iso genuinely depends on the level-compactness / continuity hypotheses
  -- (the term isos are built from `flexibility`, defined only for level-compact
  -- modules), so they are carried in the signature.
  -- Closedness certificate of the faithful residual family (as consumed by the
  -- residual flexibility iso / the residual projection bridge).
  have hcl' : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hA'.topology V.toOpenSubgroup)
        (SetLike.coe ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).sub V)) :=
    flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj
  -- The three term isos: `tateProfinite _ n ≅ limit F_k`, each `flexibility`
  -- (blueprint `cf:flexibility`) composed with the cofinality iso
  -- `unFlexibilityLimitRestrictedIso` (`cf:tate-les-lc-surj`).
  refine ShortComplex.isoMk
    ((flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono) hcl' hn).trans
      (unFlexibilityLimitRestrictedIso A'' j h (unResidualFamily A' A A'' i j hij) n hn).symm)
    ((flexibility hA (univNormFamily A)
        (fun V => layerUniversalNorms_isClosed hA V) hn).trans
      (unFlexibilityLimitRestrictedIso A'' j h (unUnivNormFamily A) n hn).symm)
    ((flexibility hA'' (univNormFamily A'')
        (fun V => layerUniversalNorms_isClosed hA'' V) hn).trans
      (unFlexibilityLimitRestrictedIso A'' j h (unUnivNormFamily A'') n hn).symm)
    ?sqι ?sqj
  case sqι =>
    -- `i`-side square: identify `tateLESMapι = tateProfiniteMap A' A i n` with
    -- `limMap unTateMiddleι`.  Test after every projection `limit.π F₂ V`.
    apply limit.hom_ext
    intro V
    have hπ1 := flexRestrictedInv_π j h (unResidualFamily A' A A'' i j hij) n hn V
    have hπ2 := flexRestrictedInv_π j h (unUnivNormFamily A) n hn V
    exact middleSquareLeg
      (tateProfiniteMap A' A i n)
      (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono) hcl' hn).hom
      (unFlexibilityLimitRestrictedIso A'' j h (unResidualFamily A' A A'' i j hij) n hn).inv
      (limMap (unTateMiddleι A' A A'' i j hij hexact hmono n hn))
      (limit.π (unTateMiddleF₁ A' A A'' i j hij n hn) V)
      ((unTateMiddleι A' A A'' i j hij hexact hmono n hn).app V)
      (limit.π (unTateMiddleF₂ A A'' j n hn) V)
      (flexibility hA (univNormFamily A) (fun V => layerUniversalNorms_isClosed hA V) hn).hom
      (unFlexibilityLimitRestrictedIso A'' j h (unUnivNormFamily A) n hn).inv
      ((unResidualFamily A' A A'' i j hij).flexibilityLimitπ n hn V.obj)
      ((unUnivNormFamily A).flexibilityLimitπ n hn V.obj)
      (unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono V.obj n)
      (limMap_π (unTateMiddleι A' A A'' i j hij hexact hmono n hn) V)
      hπ1 hπ2
      (unTateMiddleι_app A' A A'' i j hij hexact hmono n hn V)
      (tateProfiniteMap_comp_flexibilityLimitπ_bridgeResidual A' A A'' i j hij hexact hmono
        hA' hA hcl' n hn V.obj)
  case sqj =>
    -- `j`-side square: identify `tateLESMapj = tateProfiniteMap A A'' j n` with
    -- `limMap unTateMiddlej`.  Test after every projection `limit.π F₃ V`.
    apply limit.hom_ext
    intro V
    exact jSquareLeg j hA hA'' h n hn V

include hexact hmono hA' hA hA'' hi hj h in
/-- **Level-compact Tate LES, exactness at `Θⁿ(G,A)` — negative range** (blueprint
`\label{cf:tate-les-lc}`(i), blueprint.tex ~7315–7350).  For `n ≤ -1` the
middle-node exactness route runs through `flexibility` (defined only for
`i ≤ -1`): the flexibility isos identify `tateProfinite A' n` / `A n` / `A'' n`
with the flexibility limits (`tateLESAMiddleIso`), under which `tateLESMapι` /
`tateLESMapj` become the limit maps `limMap unTateMiddleι` / `limMap
unTateMiddlej` of the finite-layer complexes `Θⁿ(G/U,A'(U)) → Θⁿ(G/U,A(U)) →
Θⁿ(G/U,A''(U))`; middle exactness then transports (`ShortComplex.exact_of_iso`)
from the cofiltered-limit exactness `tateLESAMiddleLimitExact`, whose per-layer
input is the finite-layer middle-node exactness `unTateMiddleExact`
(`class-formations-6-2-1-1`). -/
-- blueprint.tex cf:tate-les-lc (Prop.): exactness at Θⁿ(A), negative range n ≤ -1
theorem tateLES_exact_at_A_neg (n : ℤ) (hn : n ≤ -1) :
    (tateLESComplexA i j hij n).Exact :=
  ShortComplex.exact_of_iso
    (tateLESAMiddleIso i j hij hexact hmono hA' hA hA'' hi hj h n hn).symm
    (tateLESAMiddleLimitExact i j hij hexact hmono hA' hA hA'' hi hj h n hn)

/-- The degree-`0` universal-norm quotient coefficient map `A^G/N_G A → B^G/N_G B`
induced by a morphism `f : A ⟶ B`, via the whole-group invariants map
`coeffInvariantsMapG f : A^G → B^G` (which carries `N_G A` into `N_G B`,
`coeffInvariantsMapG_universalNorms_comap_le`).  This is the map that
`tateProfiniteMap A B f 0` becomes under `tateProfiniteZeroIsoQuot`
(`tateProfiniteZeroIsoQuot_naturality_zero`, `cf:universal-norms-lc`). -/
-- blueprint.tex cf:universal-norms-lc (degree-0 coefficient map on `A^G/N_G A`)
noncomputable def tateLESQuotMapZero {X Y : Rep k G} (f : X ⟶ Y) :
    (ModuleCat.of k ((invariants X.ρ) ⧸ (universalNorms X).comap (invariants X.ρ).subtype) :
        ModuleCat.{u} k) ⟶
      ModuleCat.of k ((invariants Y.ρ) ⧸ (universalNorms Y).comap (invariants Y.ρ).subtype) :=
  ModuleCat.ofHom (Submodule.mapQ _ _ (coeffInvariantsMapG X Y f)
    (coeffInvariantsMapG_universalNorms_comap_le X Y f))

/-- **The degree-`0` universal-norm quotient middle short complex**
`A'^G/N_G A' → A^G/N_G A → A''^G/N_G A''` of `cf:tate-les-lc`(i).  This is the
concrete model of `tateLESComplexA i j hij 0` under the degree-`0` universal-norm
identification `tateProfiniteZeroIsoQuot` (`cf:universal-norms-lc`): the maps are
`tateLESQuotMapZero i` / `tateLESQuotMapZero j`, and the composite is zero because
`i ≫ j = 0` (functoriality of the whole-group invariants). -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 universal-norm quotient middle complex)
noncomputable def tateLESQuotComplexZero : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (tateLESQuotMapZero i) (tateLESQuotMapZero j)
    (by
      -- `jᴳ ∘ iᴳ = (i ≫ j)ᴳ = 0` on the whole-group invariants (`i ≫ j = 0`); hence the
      -- induced universal-norm quotient composite is zero.
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun q => ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hz : coeffInvariantsMapG A A'' j (coeffInvariantsMapG A' A i x) = 0 := by
        apply Subtype.ext
        rw [coeffInvariantsMapG_coe, coeffInvariantsMapG_coe, ZeroMemClass.coe_zero]
        have hx : ((i ≫ j).hom) (x : A') = 0 := by rw [hij]; simp
        rw [Rep.hom_comp] at hx
        exact hx
      simp only [tateLESQuotMapZero, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
        LinearMap.comp_apply, Submodule.mapQ_apply, LinearMap.zero_apply]
      rw [hz, Submodule.Quotient.mk_zero])

/-- **Degree-`0` profinite ≅ universal-norm-quotient identification** (`cf:tate-les-lc`(i),
terminal segment).  The profinite middle short complex `tateLESComplexA i j hij 0`
is isomorphic to the concrete universal-norm quotient complex
`tateLESQuotComplexZero`, via the three degree-`0` universal-norm identifications
`tateProfiniteZeroIsoQuot` (`cf:universal-norms-lc`) and the degree-`0`
coefficient naturality `tateProfiniteZeroIsoQuot_naturality_zero`. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 profinite/quotient iso, terminal segment)
noncomputable def tateLESAZeroIsoQuot :
    tateLESComplexA i j hij 0 ≅ tateLESQuotComplexZero i j hij :=
  ShortComplex.isoMk
    (tateProfiniteZeroIsoQuot A' hA')
    (tateProfiniteZeroIsoQuot A hA)
    (tateProfiniteZeroIsoQuot A'' hA'')
    (by
      -- `i`-side square, from `tateProfiniteZeroIsoQuot_naturality_zero`.
      simp only [tateLESComplexA, tateLESMapι, tateLESQuotComplexZero, tateLESQuotMapZero]
      rw [← tateProfiniteZeroIsoQuot_naturality_zero A' A i hA' hA, Iso.hom_inv_id_assoc])
    (by
      -- `j`-side square, from `tateProfiniteZeroIsoQuot_naturality_zero`.
      simp only [tateLESComplexA, tateLESMapj, tateLESQuotComplexZero, tateLESQuotMapZero]
      rw [← tateProfiniteZeroIsoQuot_naturality_zero A A'' j hA hA'', Iso.hom_inv_id_assoc])

/-- **The degree-`0` `layerTateZero` `J`-limit middle short complex** feeding the
cofiltered-limit exactness engine (`class-formations-6-2-2-2-2-1/2`).  Its terms are
the limits over the cofinal index `J := (unNormImageSurjProperty A A'' j).FullSubcategory`
of the degree-`0` `layerTateZero`-model diagrams `layerTateZero A' / A / A''`, and its
maps are `limMap` of the coefficient natural transformations `tateLESQuotZeroα`
(for `i`) / `tateLESQuotZeroβ` (for `j`).  Its middle exactness
(`tateLESQuotZeroLimitExact`) is transported to `tateLESQuotComplexZero`
via `tateLESQuotZeroLimitIso`. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 layerTateZero J-limit middle short complex)
noncomputable def tateLESQuotZeroLimitComplex : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (limMap (tateLESQuotZeroα A' A A'' i j))
    (limMap (tateLESQuotZeroβ A A'' j))
    (tateLESQuotZero_limMap_comp_zero A' A A'' i j hij)

include hexact hmono hA' hA hA'' hi hj h in
/-- **Identification of the degree-`0` `layerTateZero` `J`-limit short complex with the
concrete universal-norm quotient complex.**  Via the cofinality of `J` in
`(OpenNormalSubgroup G)ᵒᵈ` (`unNormImageSurjProperty_ι_initial`,
`Functor.Initial.limitIso`) and the degree-`0` inverse-limit presentation
`tateProfiniteZeroInvLimIso` / `tateZeroLinearQuotEquiv`
(`TateProfiniteZeroIsoQuot.lean`), the `J`-limit middle object `limit F₂` is
`A^G/N_G A` (and likewise `A'`, `A''`), and under these identifications `limMap α`
/ `limMap β` become `tateLESQuotMapZero i` / `tateLESQuotMapZero j`
(naturality `tateProfiniteZeroIsoQuot_naturality_zero`).  Deferred to the
transport-identification child. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 J-limit ≅ universal-norm quotient complex)
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,A) ≅ A^G / N_G A`)
noncomputable def tateLESQuotZeroLimitIso :
    tateLESQuotZeroLimitComplex i j hij ≅ tateLESQuotComplexZero i j hij :=
  -- force the exactness / continuity hypotheses into the signature (they pin down
  -- the caller interface; only `hA' hA hA'' h` are consumed by the iso itself).
  have _ := hexact; have _ := hmono; have _ := hi; have _ := hj
  ShortComplex.isoMk
    (tateLESQuotZeroTermIso A A'' j h A' hA')
    (tateLESQuotZeroTermIso A A'' j h A hA)
    (tateLESQuotZeroTermIso A A'' j h A'' hA'')
    (by
      -- `i`-side square, from `tateLESQuotZeroTermIso_naturality`.
      simp only [tateLESQuotZeroLimitComplex, tateLESQuotComplexZero, tateLESQuotZeroα,
        tateLESQuotZeroF₁, tateLESQuotZeroF₂, tateLESQuotMapZero]
      rw [← tateLESQuotZeroTermIso_naturality A A'' j h A' A i hA' hA,
        Iso.hom_inv_id_assoc])
    (by
      -- `j`-side square, from `tateLESQuotZeroTermIso_naturality`.
      simp only [tateLESQuotZeroLimitComplex, tateLESQuotComplexZero, tateLESQuotZeroβ,
        tateLESQuotZeroF₂, tateLESQuotZeroF₃, tateLESQuotMapZero]
      rw [← tateLESQuotZeroTermIso_naturality A A'' j h A A'' j hA hA'',
        Iso.hom_inv_id_assoc])

include hexact hmono hA' hA hA'' hi hj h in
/-- **The TRUE degree-`0` identification isomorphism** between the UN-norm-quotient
`J`-limit middle complex and the `layerTateZero` `J`-limit middle complex
(`cf:tate-les-lc`(i)):

    `unNormQuotZeroLimitComplex … ≅ tateLESQuotZeroLimitComplex …`.

Built (task `class-formations-6-2-2-2-2-2-1-3-3-3`) as the composite of two isos:

* **Step 1** — the intermediate iso to the *concrete* universal-norm quotient
  complex `unNormQuotZeroLimitComplex … ≅ tateLESQuotComplexZero`, via
  `ShortComplex.isoMk` with the three degree-`0` term isos
  `unResidualQuotZeroTermIso` (left, `A'^G/N_G A'`, `-3-3-2`),
  `unNormQuotZeroTermIso A` (middle, `A^G/N_G A`, `-3-3-1`),
  `unNormQuotZeroTermIso A''` (right, `A''^G/N_G A''`, `-3-3-1`), whose two
  commuting squares are the naturality lemmas `unResidualQuotZeroTermIso_naturality`
  (`α`, left, `-3-3-2`) and `unNormQuotZeroTermIso_naturality` (`β`, right,
  `-3-3-1`); the target maps are `tateLESQuotMapZero i` / `tateLESQuotMapZero j`.
* **Step 2** — compose with the already-proved `layerTateZero`-side iso in reverse
  `(tateLESQuotZeroLimitIso …).symm : tateLESQuotComplexZero ≅
  tateLESQuotZeroLimitComplex`.

Both `J`-limits keep the FULL numerator `A^G`, so both middle limits equal
`A^G/N_G A` (`cf:universal-norms-lc`); this iso is what lets the final wiring
`-3-4` transport the genuine UN-norm-quotient `J`-limit middle exactness
`unNormQuotZeroLimitExact` (whose per-layer rows ARE exact) onto
`tateLESQuotZeroLimitComplex` via `ShortComplex.exact_of_iso`.  It contains no
`sorry`. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 UN-norm-quotient ≅ layerTateZero J-limit complex)
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,A) ≅ A^G / N_G A`)
noncomputable def tateLESQuotZeroLimitIsoUNNorm :
    unNormQuotZeroLimitComplex A' A A'' i j hij hexact hmono
      ≅ tateLESQuotZeroLimitComplex i j hij :=
  -- Step 1: the intermediate iso to the concrete universal-norm quotient complex.
  have step1 : unNormQuotZeroLimitComplex A' A A'' i j hij hexact hmono
      ≅ tateLESQuotComplexZero i j hij :=
    ShortComplex.isoMk
      (unResidualQuotZeroTermIso A' A A'' i j hij hexact hmono h hA' hA hA'' hi hj)
      (unNormQuotZeroTermIso A A'' j h A hA)
      (unNormQuotZeroTermIso A A'' j h A'' hA'')
      (-- `α`-side (left) square, from `unResidualQuotZeroTermIso_naturality`.
       ((Iso.inv_comp_eq _).mp
          (unResidualQuotZeroTermIso_naturality A' A A'' i j hij hexact hmono h
            hA' hA hA'' hi hj)).symm)
      (-- `β`-side (right) square, from `unNormQuotZeroTermIso_naturality`.
       ((Iso.inv_comp_eq _).mp
          (unNormQuotZeroTermIso_naturality A A'' j h A A'' j hA hA'')).symm)
  -- Step 2: compose with the `layerTateZero`-side iso in reverse.
  step1 ≪≫ (tateLESQuotZeroLimitIso i j hij hexact hmono hA' hA hA'' hi hj h).symm

omit [TotallyDisconnectedSpace G] in
include hexact hmono hA' hA hA'' hi hj h in
/-- **Middle exactness of the degree-`0` `layerTateZero` `J`-limit short complex.**

ROUTE (`class-formations-6-2-2-2-2-2-1-3-4`).  Per-layer middle exactness in the
`layerTateZero` model is FALSE, so this is NOT a direct engine call on
`layerTateZero` per-layer exactness.  Instead the exactness is transported from
the genuine UN-norm-quotient `J`-limit exactness `unNormQuotZeroLimitExact`
(`-3-2`) — whose per-object rows `0 → A'(V) → \UN_V(A) → \UN_V(A'') → 0` ARE
exact, so its middle exactness is a genuine compact cofiltered-limit engine call
— across the TRUE identification iso `tateLESQuotZeroLimitIsoUNNorm` (`-3-3`,
`cf:universal-norms-lc`: both J-limits keep the full numerator `A^G` and so both
middle limits equal `A^G/N_G A`).  The `layerTateZero` `J`-system has the correct
LIMIT (`A^G/N_G A`); it is only the per-layer denominator `N_{G/V}A^V` that
fails exactness, and passage to the limit repairs it via the UN-norm-quotient
model.  (The earlier `tateLESQuotZeroLimitIsoUNMiddle` route was refuted and
deleted — see `class-formations-6-2-2-2-2-2-1-3`.) -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 layerTateZero J-limit middle exactness)
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups)
theorem tateLESQuotZeroLimitExact :
    (tateLESQuotZeroLimitComplex i j hij).Exact :=
  ShortComplex.exact_of_iso
    (tateLESQuotZeroLimitIsoUNNorm i j hij hexact hmono hA' hA hA'' hi hj h)
    (unNormQuotZeroLimitExact A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h)

omit [TotallyDisconnectedSpace G] in
include hexact hmono hA' hA hA'' hi hj h in
/-- **Exactness of the degree-`0` universal-norm quotient middle complex**
(`cf:tate-les-lc`(i), terminal segment).  The concrete quotient complex
`A'^G/N_G A' → A^G/N_G A → A''^G/N_G A''` is exact at the middle.

This is the genuine degree-`0` middle-node obligation (deferred to
`class-formations-6-2-2-2-2`).  It is stated over the concrete universal-norm
quotients `A^G/N_G A` — the correct degree-`0` target, `tateProfiniteZeroIsoQuot`
(`cf:universal-norms-lc`) — rather than the flexibility limit
`flexibilityLimitZero`, whose identification with `tateProfinite · 0` is **false**
at degree `0` (see `UNDegreeZeroFlexibilityCompare.lean`: the degree-`0` limit
comparison `flexTateZeroLimitEquiv` was deleted as false, a `ℤ_p` counterexample
forcing `flexTateZeroLimit = 0` while `A^G/N_G A ≠ 0`).

MACHINE-CHECKED REDUCTION (`class-formations-6-2-2-2-2-2`).  The proof transports the
degree-`0` `layerTateZero` `J`-limit middle exactness `tateLESQuotZeroLimitExact`
(the compact cofiltered-limit engine, engine child `-2-1`) across the identification
`tateLESQuotZeroLimitIso` (cofinality + `tateProfiniteZeroIsoQuot`, transport child
`-2-2`) via `ShortComplex.exact_of_iso`. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 universal-norm quotient middle exactness)
theorem tateLESQuotComplexZero_exact :
    (tateLESQuotComplexZero i j hij).Exact :=
  ShortComplex.exact_of_iso
    (tateLESQuotZeroLimitIso i j hij hexact hmono hA' hA hA'' hi hj h)
    (tateLESQuotZeroLimitExact i j hij hexact hmono hA' hA hA'' hi hj h)

omit [TotallyDisconnectedSpace G] in
include hexact hmono hA' hA hA'' hi hj h in
/-- **Level-compact Tate LES, exactness at `Θ⁰(G,A)` — terminal segment** (blueprint
`\label{cf:tate-les-lc}`(i)).  The degree-`0` node lies outside the range of
`flexibility` (which is `i ≤ -1`), so it is handled via the degree-`0`
identification `tateProfiniteZeroIsoQuot` (`cf:universal-norms-lc`,
`class-formations-6-4`): `tateLESComplexA i j hij 0` is identified
(`tateLESAZeroIsoQuot`) with the concrete universal-norm quotient complex
`A'^G/N_G A' → A^G/N_G A → A''^G/N_G A''`, whose middle exactness
(`tateLESQuotComplexZero_exact`) transports back via `ShortComplex.exact_of_iso`.

NOTE (route correction).  The flexibility-limit route used for the negative range
`n ≤ -1` does **not** extend to degree `0`: the identification
`flexibilityLimitZero ≅ tateProfinite · 0` is false (deleted counterexample, see
`UNDegreeZeroFlexibilityCompare.lean`), so the degree-`0` middle-node input built
over the `\UN` flexibility model (`TateLESLimitExactInputZero.lean`) cannot be
transported to `tateProfinite · 0`.  We therefore route through
`tateProfiniteZeroIsoQuot` and the concrete universal-norm quotient complex. -/
-- blueprint.tex cf:tate-les-lc (Prop.): exactness at Θ⁰(A), terminal segment n = 0
theorem tateLES_exact_at_A_zero :
    (tateLESComplexA i j hij 0).Exact :=
  ShortComplex.exact_of_iso
    (tateLESAZeroIsoQuot i j hij hA' hA hA'').symm
    (tateLESQuotComplexZero_exact i j hij hexact hmono hA' hA hA'' hi hj h)

include hexact hmono hA' hA hA'' hi hj h in
/-- **Level-compact Tate LES, exactness at `Θⁿ(G,A)`** (blueprint
`\label{cf:tate-les-lc}`(i), blueprint.tex ~7315–7350).  For a left-exact
sequence `0 → A' →ⁱ A →ʲ A''` of level-compact `G`-modules with the level-compact
surjectivity hypothesis, the sequence `Θⁿ(G,A') → Θⁿ(G,A) → Θⁿ(G,A'')` is exact
for every degree `n ≤ 0` (the terminal segment ends at `Θ⁰`).

The two degree regimes need genuinely different machinery (the blueprint route,
blueprint.tex ~7315–7350): the negative range `n ≤ -1` runs through the
`flexibility` lemma (defined only for `i ≤ -1`), while the terminal node `n = 0`
uses the degree-`0` identifications instead.  We therefore perform the degree case
split here and delegate each regime to `tateLES_exact_at_A_neg` /
`tateLES_exact_at_A_zero`. -/
-- blueprint.tex cf:tate-les-lc (Prop., long exact Tate sequence): exactness at Θⁿ(A)
theorem tateLES_exact_at_A (n : ℤ) (hn : n ≤ 0) :
    (tateLESComplexA i j hij n).Exact := by
  rcases lt_or_eq_of_le hn with hlt | heq
  · exact tateLES_exact_at_A_neg i j hij hexact hmono hA' hA hA'' hi hj h n (by omega)
  · subst heq
    exact tateLES_exact_at_A_zero i j hij hexact hmono hA' hA hA'' hi hj h

/-- **Abstract `δ`-side square-leg combinator.**  For the `A''`-node `δ` square of
`tateLESA''Iso`, after unfolding `tateδLESNeg` to its explicit composite the
commutation reduces — over *abstract* morphisms (ELABORATION technique 5) — to the
single limit-projection compatibility `htail`
(`e₂.inv ⪰ limMap unTateδLeg = limit.lift unSurjColumnδCone`), plus the two iso
cancellations `hfres` (target flexibility `inv ⪰ hom = 𝟙`) and `he3` (cofinality
`hom ⪰ inv = 𝟙`).  The target flexibility iso and the cofinality iso appearing in
`tateδLESNeg` are cancelled once here rather than re-`whnf`'d inside the concrete
goal. -/
theorem deltaSquareLeg {C : Type*} [Category C]
    {O0 O1 O2 O3 O4 O5 : C}
    (a : O0 ⟶ O1) (e2inv : O1 ⟶ O2) (Lδ : O2 ⟶ O3)
    (cl : O1 ⟶ O3) (e3hom : O3 ⟶ O4) (fresInv : O4 ⟶ O5)
    (fresHom : O5 ⟶ O4) (e3inv : O4 ⟶ O3)
    (dmap : O0 ⟶ O5) (hdmap : dmap = a ≫ cl ≫ e3hom ≫ fresInv)
    (htail : e2inv ≫ Lδ = cl)
    (hfres : fresInv ≫ fresHom = 𝟙 O4)
    (he3 : e3hom ≫ e3inv = 𝟙 O3) :
    (a ≫ e2inv) ≫ Lδ = dmap ≫ fresHom ≫ e3inv := by
  rw [hdmap]
  calc (a ≫ e2inv) ≫ Lδ
      = a ≫ e2inv ≫ Lδ := by rw [Category.assoc]
    _ = a ≫ cl := by rw [htail]
    _ = a ≫ cl ≫ 𝟙 O3 := by rw [Category.comp_id]
    _ = a ≫ cl ≫ e3hom ≫ e3inv := by rw [he3]
    _ = a ≫ cl ≫ e3hom ≫ (fresInv ≫ fresHom) ≫ e3inv := by
          rw [hfres, Category.id_comp]
    _ = (a ≫ cl ≫ e3hom ≫ fresInv) ≫ fresHom ≫ e3inv := by simp only [Category.assoc]

/-- **Abstract `δ`-leg projection combinator** for the `htail` limit-projection test
of `tateLESA''Iso` (ELABORATION technique 5).  After `limit.hom_ext` the per-`V`
goal `(e2inv ≫ Lδ) ≫ πF1 = lift ≫ πF1` reduces to: `limMap`-projection `hlm`, the
cofinality projection `hpre`, the cone `limit.lift` projection `hlift`, the leg
identification `hδapp`, and the cone-leg defeq `hcone`.  Stated over abstract
morphisms so the folded/unfolded `unTateMiddleF₃` (= `ι ⋙ flexibilityDiagram`)
representations are unified once, at `exact`-time, rather than re-`whnf`'d by `rw`. -/
theorem deltaLeg {C : Type*} [Category C]
    {P L3 L1 Q R : C}
    (e2inv : P ⟶ L3) (Lδ : L3 ⟶ L1) (πF1 : L1 ⟶ Q)
    (πF3 : L3 ⟶ R) (δapp : R ⟶ Q) (flexπ : P ⟶ R)
    (lift : P ⟶ L1) (coneApp : P ⟶ Q) (δflex : R ⟶ Q)
    (hlm : Lδ ≫ πF1 = πF3 ≫ δapp)
    (hpre : e2inv ≫ πF3 = flexπ)
    (hlift : lift ≫ πF1 = coneApp)
    (hδapp : δapp = δflex)
    (hcone : coneApp = flexπ ≫ δflex) :
    (e2inv ≫ Lδ) ≫ πF1 = lift ≫ πF1 := by
  rw [Category.assoc, hlm, ← Category.assoc, hpre, hlift, hcone, hδapp]

include hexact hmono hA' hA hA'' hi hj h in
/-- **`A''`-node profinite ≅ limit identification** (`cf:tate-les-lc`(i), `n ≤ -2`).
The profinite `A''`-node short complex `tateLESComplexA''` is isomorphic to the
finite-layer limit short complex of `tateLESA''LimitExact`
(`ShortComplex.mk (limMap unTateMiddlej) (limMap unTateδLeg)`).

The three term isos are the flexibility + cofinality identifications
`tateProfinite A n ≅ limit F₂`, `tateProfinite A'' n ≅ limit F₃`,
`tateProfinite A' (n+1) ≅ limit (F₁ at n+1)`; the `j`-side square is the *same*
square proved in `tateLESAMiddleIso` (via `middleSquareLeg` +
`tateProfiniteMap_comp_flexibilityLimitπ_bridge`), while the `δ`-side square uses
`deltaSquareLeg`: unfolding `tateδLES` (`tateδLES_of_lt`) to `tateδLESNeg`
(`flexA''.hom ⪰ limit.lift unSurjColumnδCone ⪰ limitIso.hom ⪰ flexA'.inv`), the target
flexibility and cofinality isos cancel against `τ₃.hom`, and the residual leg
`e₂.inv ⪰ limMap unTateδLeg = limit.lift unSurjColumnδCone` holds by `limit.hom_ext`
(`limMap_π` / `limit.lift_π` / `limit.pre_π`), since `unTateδLeg.app V =
unSurjColumnδFlex'` is exactly the cone leg. -/
-- blueprint.tex cf:tate-les-lc (i) (`A''`-node profinite/limit iso, n ≤ -2)
noncomputable def tateLESA''Iso (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    tateLESComplexA'' i j hij hexact hmono hA' hA hA'' hi hj h n hn ≅
      ShortComplex.mk
        (limMap (unTateMiddlej A A'' j n hn))
        (limMap (unTateδLeg A' A A'' i j hij hexact hmono n hn hn1))
        (ContinuousCohomology.limMap_comp_eq_zero' _ _
          (unTateQuot_comp_zero A' A A'' i j hij hexact hmono n hn hn1)) := by
  -- Length (~55 lines): the `j`-side square is the shared `jSquareLeg`; the `δ`-side is
  -- reduced to the abstract `deltaSquareLeg`/`deltaLeg` combinators and the remaining
  -- lines are their explicit arguments. Nothing further to extract; strategy is direct.
  refine ShortComplex.isoMk
    ((flexibility hA (univNormFamily A)
        (fun V => layerUniversalNorms_isClosed hA V) hn).trans
      (unFlexibilityLimitRestrictedIso A'' j h (unUnivNormFamily A) n hn).symm)
    ((flexibility hA'' (univNormFamily A'')
        (fun V => layerUniversalNorms_isClosed hA'' V) hn).trans
      (unFlexibilityLimitRestrictedIso A'' j h (unUnivNormFamily A'') n hn).symm)
    ((flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
        (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).trans
      (unFlexibilityLimitRestrictedIso A'' j h
        (unResidualFamily A' A A'' i j hij) (n + 1) hn1).symm)
    ?sqj ?sqδ
  case sqj =>
    -- `j`-side square: identical to the `sqj` square of `tateLESAMiddleIso`.
    apply limit.hom_ext
    intro V
    exact jSquareLeg j hA hA'' h n hn V
  case sqδ =>
    -- `δ`-side square: identify `tateδLES` with `tateδLESNeg` (its explicit composite)
    -- via `deltaSquareLeg`, cancelling the target flexibility / cofinality isos.
    -- The residual leg equality tested against each limit projection.
    have htail : (unFlexibilityLimitRestrictedIso A'' j h (unUnivNormFamily A'') n hn).inv
          ≫ limMap (unTateδLeg A' A A'' i j hij hexact hmono n hn hn1)
        = limit.lift _ (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1) := by
      apply limit.hom_ext
      intro V
      have hpre := flexRestrictedInv_π j h (unUnivNormFamily A'') n hn V
      exact deltaLeg
        (unFlexibilityLimitRestrictedIso A'' j h (unUnivNormFamily A'') n hn).inv
        (limMap (unTateδLeg A' A A'' i j hij hexact hmono n hn hn1))
        (limit.π (unTateMiddleF₁ A' A A'' i j hij (n + 1) hn1) V)
        (limit.π (unTateMiddleF₃ A A'' j n hn) V)
        ((unTateδLeg A' A A'' i j hij hexact hmono n hn hn1).app V)
        ((unUnivNormFamily A'').flexibilityLimitπ n hn V.obj)
        (limit.lift _ (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1))
        ((unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1).π.app V)
        (unSurjColumnδFlex' A' A A'' i j hij hexact hmono V.obj V.property n)
        (limMap_π (unTateδLeg A' A A'' i j hij hexact hmono n hn hn1) V)
        hpre
        (limit.lift_π _ V)
        (unTateδLeg_app A' A A'' i j hij hexact hmono n hn hn1 V)
        rfl
    exact deltaSquareLeg
      (flexibility hA'' (univNormFamily A'') (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom
      (unFlexibilityLimitRestrictedIso A'' j h (unUnivNormFamily A'') n hn).inv
      (limMap (unTateδLeg A' A A'' i j hij hexact hmono n hn hn1))
      (limit.lift _ (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1))
      (unFlexibilityLimitRestrictedIso A'' j h
        (unResidualFamily A' A A'' i j hij) (n + 1) hn1).hom
      (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
        (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).inv
      (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
        (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).hom
      (unFlexibilityLimitRestrictedIso A'' j h
        (unResidualFamily A' A A'' i j hij) (n + 1) hn1).inv
      (tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn)
      -- `tateδLESNeg.eq_1` exposes the composite as a theorem, so `hdmap` holds at `.implicit`.
      ((tateδLES_of_lt A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1).trans
        (tateδLESNeg.eq_1 A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1))
      htail (Iso.inv_hom_id _) (Iso.hom_inv_id _)

/-- **Level-compact Tate LES, exactness at `Θⁿ(G,A'')`, generic branch `n ≤ -2`**
(blueprint `\label{cf:tate-les-lc}`(i), blueprint.tex ~7315–7350).  For `n ≤ -2`
(so both source degree `n ≤ -1` and target degree `n + 1 ≤ -1` are in the
negative flexibility range), the sequence `Θⁿ(G,A) → Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A')` is
exact.  This is the flexibility-limit branch: `tateδLES` is `tateδLESNeg`
(`tateδLES_of_lt`), the profinite objects are identified via `flexibility` with
cofiltered limits of the finite-layer Tate groups, and the segment is the
cofiltered limit of the finite-layer Tate-LES segments (`unTateQuotExact`,
`unTateQuot_comp_zero`, `TateLESLimitExactInputDelta.lean`); apply the
cofiltered-limit exactness engine (`class-formations-6-2-1`). -/
-- blueprint.tex cf:tate-les-lc (Prop., long exact Tate sequence): exactness at Θⁿ(A''), n ≤ -2
theorem tateLES_exact_at_A''_negLt (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    (tateLESComplexA'' i j hij hexact hmono hA' hA hA'' hi hj h n hn).Exact :=
  ShortComplex.exact_of_iso
    (tateLESA''Iso i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1).symm
    (tateLESA''LimitExact A' A A'' i j hij hexact hmono hA hA'' hj h n hn hn1)

include hexact hmono hA' hA hA'' hi hj h in
/-- **`A''`-node profinite ≅ limit identification, terminal branch `n = -1`**
(`cf:tate-les-lc`(i)).  The terminal `A''`-node short complex
`tateLESComplexA'' … (-1)` is isomorphic to the terminal-snake limit short complex
`ShortComplex.mk (limMap unTateA''Zeroα) (limMap unSnakeδFactoredNatTrans)` of
`tateLESA''ZeroLimitExact` (`class-formations-6-2-3-2-1`).

The three term isos are:
* left `tateProfinite A (-1) ≅ limit unTateA''ZeroF₁` — the degree-`(-1)`
  flexibility iso for `A` composed with the cofinality iso;
* middle `tateProfinite A'' (-1) ≅ limit unTateA''ZeroF₂` — `tateδZeroSnakeSourceIso`
  (= the degree-`(-1)` flexibility iso for `A''`) composed with cofinality;
* right `tateProfinite A' 0 ≅ limit (ι ⋙ unSnakeTargetDiagram)` —
  `tateδZeroSnakeTargetIso` (target reconciliation) composed with cofinality,
  prefixed by the `(-1)+1 = 0` degree coercion.

The `j`-side square is the *same* square as `tateLESA''Iso`'s `sqj` at `n = -1`
(`middleSquareLeg` + `tateProfiniteMap_comp_flexibilityLimitπ_bridge`; note
`unTateA''Zeroα = unTateMiddlej … (-1)` and `unTateA''ZeroF₁/₂ = unTateMiddleF₂/₃ …
(-1)` definitionally).  The `δ`-side square unfolds `tateδLES … (-1)` via
`tateδLES_neg_one` to `eqToHom ≫ tateδZero ≫ eqToHom`, then
`tateδZero = tateδZeroSnake = tateδZeroSnakeSourceIso.hom ≫ unSnakeδFactoredLimit ≫
tateδZeroSnakeTargetIso.hom` with
`unSnakeδFactoredLimit = liS.inv ≫ limMap unSnakeδFactoredNatTrans ≫ liT.hom`
(cofinality isos `liS`/`liT`).  The target/source flexibility and cofinality isos
and the `eqToHom` degree coercions all cancel, leaving `limMap
unSnakeδFactoredNatTrans`. -/
-- blueprint.tex cf:tate-les-lc (i) (`A''`-node profinite/limit iso, terminal n = -1)
noncomputable def tateLESA''ZeroIso :
    tateLESComplexA'' i j hij hexact hmono hA' hA hA'' hi hj h (-1) (by norm_num) ≅
      ShortComplex.mk
        (limMap (unTateA''Zeroα A A'' j))
        (limMap (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono))
        (ContinuousCohomology.limMap_comp_eq_zero' _ _
          (unTateA''Zero_comp_zero A' A A'' i j hij hexact hmono)) := by
  -- Length (~60 lines): mostly explicit combinator arguments (`middleSquareLeg`) and the
  -- `δ`-side `simp only` unfolding chain. `jSquareLeg` does not apply verbatim: the
  -- middle term iso here is `tateδZeroSnakeSourceIso`, not the generic flexibility iso.
  -- Strategy is direct (`ShortComplex.isoMk`), not circular.
  haveI := unNormImageSurjProperty_ι_initial A A'' j h
  refine ShortComplex.isoMk
    ((flexibility hA (univNormFamily A)
        (fun V => layerUniversalNorms_isClosed hA V) (by norm_num : (-1 : ℤ) ≤ -1)).trans
      (unFlexibilityLimitRestrictedIso A'' j h (unUnivNormFamily A) (-1) (by norm_num)).symm)
    ((tateδZeroSnakeSourceIso A'' hA'').trans
      (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
        ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)))).symm)
    ((eqToIso (congrArg (tateProfinite A') (neg_add_cancel (1 : ℤ)))).trans
      ((tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).symm.trans
        (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).symm))
    ?sqj ?sqδ
  case sqj =>
    -- `j`-side square: identical to `tateLESA''Iso`'s `sqj` at `n = -1`.
    apply limit.hom_ext
    intro V
    have hπ2 := flexRestrictedInv_π j h (unUnivNormFamily A) (-1) (by norm_num) V
    have hπ3 : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)))).inv
          ≫ limit.π (unTateA''ZeroF₂ A A'' j) V
        = (unUnivNormFamily A'').flexibilityLimitπ (-1) (by norm_num) V.obj := by
      rw [Functor.Initial.limitIso_inv]
      exact limit.pre_π _ _ _
    exact middleSquareLeg
      (tateProfiniteMap A A'' j (-1))
      (flexibility hA (univNormFamily A) (fun V => layerUniversalNorms_isClosed hA V)
        (by norm_num : (-1 : ℤ) ≤ -1)).hom
      (unFlexibilityLimitRestrictedIso A'' j h (unUnivNormFamily A) (-1) (by norm_num)).inv
      (limMap (unTateA''Zeroα A A'' j))
      (limit.π (unTateA''ZeroF₁ A A'' j) V)
      ((unTateA''Zeroα A A'' j).app V)
      (limit.π (unTateA''ZeroF₂ A A'' j) V)
      (tateδZeroSnakeSourceIso A'' hA'').hom
      (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
        ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)))).inv
      ((unUnivNormFamily A).flexibilityLimitπ (-1) (by norm_num) V.obj)
      ((unUnivNormFamily A'').flexibilityLimitπ (-1) (by norm_num) V.obj)
      ((tateCohomologyFunctor (-1)).map (unNormImageRepHom A A'' j V.obj))
      (limMap_π (unTateA''Zeroα A A'' j) V)
      hπ2 hπ3
      (unTateA''Zeroα_app A A'' j V)
      (tateProfiniteMap_comp_flexibilityLimitπ_bridge A A'' j hA hA'' (-1) (by norm_num) V.obj)
  case sqδ =>
    -- `δ`-side square: expose `tateδLES … (-1)`, rewrite via `tateδLES_neg_one`, then
    -- unfold `tateδZero = tateδZeroSnake` and `unSnakeδFactoredLimit` (through their
    -- equation lemmas, not `unfold`, to avoid re-elaborating `norm_num` proofs under
    -- shifted transparency); the flexibility / cofinality isos and the `eqToHom`
    -- degree coercions cancel, leaving `limMap unSnakeδFactoredNatTrans`.
    dsimp only [tateLESComplexA'']
    rw [tateδLES_neg_one]
    -- The `rfl`-lemmas `Iso.trans_hom`/`Iso.symm_hom`/`eqToIso.hom`/`eqToHom_refl` go through
    -- `rw` (simp would apply them as defeq steps unfolding `Iso.trans`/`eqToHom`), and the two
    -- degree coercions `Θ⁰ → Θ⁽⁻¹⁾⁺¹ → Θ⁰` are merged first so `eqToHom_refl` meets a syntactic
    -- `X = X` (not `-1 + 1 =?= 0`): the term then re-checks at `.implicit`.
    rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Iso.symm_hom,
      eqToIso.hom]
    simp only [Category.assoc, eqToHom_trans_assoc]
    rw [eqToHom_refl, eqToHom_refl]
    simp only [tateδZero, tateδZeroSnake, unSnakeδFactoredLimit, Category.assoc,
      Category.id_comp, Category.comp_id,
      Iso.hom_inv_id, Iso.hom_inv_id_assoc]

/-- **Level-compact Tate LES, exactness at `Θ⁻¹(G,A'')`, terminal branch**
(blueprint `\label{cf:tate-les-lc}`(i)).  The terminal segment
`Θ⁻¹(G,A) → Θ⁻¹(G,A'') →ᵟ Θ⁰(G,A')` is exact.  Here `n = -1`, so `tateδLES` is
the terminal connecting map `tateδZero` (`tateδLES_neg_one`) at target degree `0`,
**not** the flexibility-limit route (which needs target degree `≤ -1`); this
branch is discharged by transporting the terminal-snake limit exactness
`tateLESA''ZeroLimitExact` (`class-formations-6-2-3-2-1`) across the short-complex
iso `tateLESA''ZeroIso`. -/
-- blueprint.tex cf:tate-les-lc (Prop., long exact Tate sequence): exactness at Θⁿ(A''), n = -1
theorem tateLES_exact_at_A''_negOne :
    (tateLESComplexA'' i j hij hexact hmono hA' hA hA'' hi hj h (-1) (by norm_num)).Exact :=
  ShortComplex.exact_of_iso
    (tateLESA''ZeroIso i j hij hexact hmono hA' hA hA'' hi hj h).symm
    (tateLESA''ZeroLimitExact A' A A'' i j hij hexact hmono hA hA'' hj h)

/-- **Level-compact Tate LES, exactness at `Θⁿ(G,A'')`** (blueprint
`\label{cf:tate-les-lc}`(i)).  For `n ≤ -1`, the sequence
`Θⁿ(G,A) → Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A')` is exact.  Case split on the terminal degree
`n = -1` (target degree `0`, terminal snake) versus the generic negative range
`n ≤ -2` (flexibility-limit route); the two branches use different machinery, so
they are discharged by `tateLES_exact_at_A''_negOne` / `_negLt` respectively. -/
-- blueprint.tex cf:tate-les-lc (Prop., long exact Tate sequence): exactness at Θⁿ(A'')
theorem tateLES_exact_at_A'' (n : ℤ) (hn : n ≤ -1) :
    (tateLESComplexA'' i j hij hexact hmono hA' hA hA'' hi hj h n hn).Exact := by
  rcases eq_or_lt_of_le hn with heq | hlt
  · -- terminal branch `n = -1` (target degree `0`)
    subst heq
    exact tateLES_exact_at_A''_negOne i j hij hexact hmono hA' hA hA'' hi hj h
  · -- generic branch `n ≤ -2`, so `n + 1 ≤ -1`
    exact tateLES_exact_at_A''_negLt i j hij hexact hmono hA' hA hA'' hi hj h n hn (by omega)

-- **Level-compact Tate LES, exactness at `Θⁿ⁺¹(G,A')`** (blueprint
-- `\label{cf:tate-les-lc}`(i)).  For `n ≤ -1`, the sequence
-- `Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A') → Θⁿ⁺¹(G,A)` is exact.
--
-- The proof (`tateLES_exact_at_A'`, `class-formations-6-2-4`) lives DOWNSTREAM in
-- `CFT/ClassFormations/TateLESExactA'Zero.lean`, not here: its two branches are
-- transported across the profinite↔limit isos `tateLESA'Iso` (n ≤ -2,
-- `TateLESExactA'.lean`) and `tateLESComplexA'ZeroIso` (n = -1,
-- `TateLESExactA'Zero.lean`), both of which reference `tateLESComplexA'` and hence
-- `import ClassFieldTheory.TateLESStatement`.  Placing the assembled theorem
-- in this module would create an import cycle, so it is assembled in the file
-- that already imports both branch isos.  (The `A''` node is assembled here only
-- because its branch isos happen to be built inline in this module.)

end ClassFieldTheory
