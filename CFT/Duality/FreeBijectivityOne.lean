/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.FiniteLayerDegOnePontryaginCoord
import CFT.Duality.TopologicalPairing
import CFT.Duality.TopologicalDual
import CFT.ClassFormations.Reciprocity

/-!
# ℤ-free branch, `i = 1`: bijectivity of the adjoint pairing `θ₁`

Blueprint `\label{dual:abstract}` part (i), `ℤ`-free branch, `i = 1`
stationary-limit clause of `\label{cf:nakayama-tate-profinite}`.  This is the
final assembly `dual-4-3-2-3`: it identifies the degree-`1` cup-adjoint
`thetaOne A C fmC hCd` with the assembled profinite Nakayama–Tate isomorphism
`nakayamaTateProfiniteOneAddEquiv A hA fm` read back through the finite
algebraic-`ℚ/ℤ` ↔ Pontryagin bridge `algDualPontryaginEquiv` (`dual-4-3-2-1`), and
reads off `Function.Bijective (thetaOne …)`.

## Regime

For `A : Rep ℤ G` finitely generated `ℤ`-free discrete (`IsDiscrete A`) and `C` a
level-compact `FormationModule` (`IsDiscrete C`), both `Ĥ¹(G, Hom(A,C))` and
`Ĥ¹(G, A)` are **finite** discrete torsion groups (`finite_tateProfiniteOne`).  So
plain `Function.Bijective (thetaOne …)` into the algebraic `ℚ/ℤ`-dual
`Ĥ¹(G, A) →+ QModZ` is the correct, faithful statement — no continuity refinement
of the codomain is needed (contrast the compact-infinite `i ≥ 2` case, where the
algebraic dual is FALSE and one must pass through the continuous dual).

## Route (layerwise coordinate agreement, then colimit collapse)

Fix a trivial-action open normal `U₀ ◁ G` (`exists_openNormal_isFixedBy`), so both
degree-`1` colimits are stationary from `U₀`
(`homStationaryLegAddEquiv` / `aSideStationaryLegOne`).  The exhibited `AddEquiv` is
```
E := nakayamaTateProfiniteOneAddEquiv A hA fm ≫ (algDualPontryaginEquiv _).symm .
```
We prove `⇑(thetaOne A C fmC hCd) = ⇑E` pointwise:

1. **theta side → finite layer.** `thetaOne = dualityPairing₁` (defeq).  Both
   inputs `x`, `y` inflate from the stationary layer `U₀`
   (`homStationaryLegAddEquiv_symm_apply` / `aSideStationaryLegOne_symm_apply`
   identify the stationary-leg inverses with the inflation coprojection
   `tateProfiniteι`), so `dualityPairing₁_reflection` gives
   `⟨x, y⟩₁ = finiteLayerDualityPairing₁ A C fmC U₀ x_U y_U`.
2. **NT side → finite layer.** By definition `nakayamaTateProfiniteOneAddEquiv` is
   `homStationaryLegAddEquiv ≫ finiteLayerDegOneTNPontryagin ≫
    addPontryaginDualCongr aSideStationaryLegOne` at the same `U₀`; the dual bridge
   `algDualPontryaginEquiv_symm_addPontryaginDualCongr` (naturality of
   `dual-4-3-2-1`) pulls the `A`-side leg back to `y`, leaving
   `(algDualPontryaginEquiv _).symm (finiteLayerDegOneTNPontryagin … x_U) y_U`.
3. **finite-layer coordinate agreement.** The two finite-layer values coincide by
   `finiteLayerDualityPairing₁_eq_pontryagin` (`dual-4-3-2-2`).

Hence `thetaOne` is the coercion of an `AddEquiv`, and `AddEquiv.bijective` reads
off `Function.Bijective (thetaOne A C fmC hCd)`.
-/

open CategoryTheory CategoryTheory.Limits
open CFT.ClassFormations CFT.ProfiniteCohomology
open CFT.ClassFormations (addPontryaginDualCongr nakayamaTateProfiniteOneAddEquiv
  homStationaryLegAddEquiv aSideStationaryLegOne finiteLayerDegOneTNPontryagin
  finite_tateProfiniteOne finite_degOneALayer)

namespace CFT.Duality

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Value of `addPontryaginDualCongr`** (API lemma): the contravariant transport of
Pontryagin characters along `e` is `PontryaginDual.map` of `e` read multiplicatively.
Consumers rewrite with this instead of unfolding `addPontryaginDualCongr`. -/
theorem toMul_addPontryaginDualCongr {X Y : Type}
    [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X]
    [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y] (e : X ≃+ Y)
    (z : Additive (PontryaginDual (Multiplicative Y))) :
    Additive.toMul (addPontryaginDualCongr e z)
      = PontryaginDual.map (multiplicativeCtsHom e.toAddMonoidHom) (Additive.toMul z) :=
  rfl

/-- **Naturality of the algebraic-`ℚ/ℤ` ↔ Pontryagin bridge under transport**
(`dual-4-3-2-1`).  For an additive isomorphism `e : M ≃+ N` of finite discrete
abelian groups, the bridge `algDualPontryaginEquiv` intertwines the contravariant
Pontryagin-dual transport `addPontryaginDualCongr e` with precomposition by `e` on
the algebraic side.  Evaluated on `z` and `y`:
`(algDualPontryaginEquiv M).symm (addPontryaginDualCongr e z) y
   = (algDualPontryaginEquiv N).symm z (e y)`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20) / cf:nakayama-tate-profinite (i = 1)
theorem algDualPontryaginEquiv_symm_addPontryaginDualCongr
    {M N : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [Finite M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [Finite N]
    (e : M ≃+ N) (z : Additive (PontryaginDual (Multiplicative N))) (y : M) :
    (algDualPontryaginEquiv M).symm (addPontryaginDualCongr e z) y
      = (algDualPontryaginEquiv N).symm z (e y) := by
  -- Unfold both `algDualPontryaginEquiv.symm` (an `@[implicit_reducible]` relabel) to
  -- `characterModulePontryaginDualEquiv.symm`, then read `addPontryaginDualCongr` through its API.
  have hM : (algDualPontryaginEquiv M).symm (addPontryaginDualCongr e z)
      = Multiplicative.toAdd ((characterModulePontryaginDualEquiv M).symm
          (Additive.toMul (addPontryaginDualCongr e z))) :=
    rfl
  have hN : (algDualPontryaginEquiv N).symm z
      = Multiplicative.toAdd ((characterModulePontryaginDualEquiv N).symm (Additive.toMul z)) :=
    rfl
  rw [hM, toMul_addPontryaginDualCongr, hN,
    characterModulePontryaginDualEquiv_symm_naturality e.toAddMonoidHom
      (Additive.toMul z)]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **The Hom-side stationary-leg inverse is the inflation coprojection**
(`class-formations-8-2-1`).  For a trivial-action `U₀`, the inverse of the
Hom-side stationary leg `homStationaryLegAddEquiv` is the degree-`1` inflation
coprojection `tateProfiniteι (Hom(A,C)) 1 U₀` — both are the (inverse of the)
colimit cocone leg at `U₀`. -/
theorem homStationaryLegAddEquiv_symm_apply
    (A C : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A)
    (fm : FormationModule C) (U₀ : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a)
    (w : ↥(groupCohomology (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U₀ : Subgroup G)) 1)) :
    (homStationaryLegAddEquiv A hA fm U₀ htriv).symm w
      = ModuleCat.Hom.hom
          (CFT.ProfiniteCup.tateProfiniteι (homRep A C) 1 (by norm_num) U₀) w := by
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **The A-side stationary-leg inverse is the inflation coprojection**
(`class-formations-8-2-2`).  For a trivial-action `U₀`, the inverse of the A-side
stationary leg `aSideStationaryLegOne` is the degree-`1` inflation coprojection
`tateProfiniteι A 1 U₀`. -/
theorem aSideStationaryLegOne_symm_apply
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (U₀ : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a)
    (w : ↥(groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1)) :
    (aSideStationaryLegOne A U₀ htriv).symm w
      = ModuleCat.Hom.hom
          (CFT.ProfiniteCup.tateProfiniteι A 1 (by norm_num) U₀) w := by
  rfl

-- Long proof (69 lines): the length is the stationary-layer setup (`U₀`, `htriv`, the finite
-- discrete topologies) that `nakayamaTateProfiniteOneAddEquiv` also builds internally, plus the
-- pointwise identification `hfun`. A construction fix would be for `ClassFormations.Reciprocity`
-- to export that stationary-layer choice as a definition (then `hfun` shrinks to the reflection
-- step); not done here, it re-elaborates a landed module with many dependents. The strategy
-- (exhibit the bijection `E`, prove `⇑thetaOne = ⇑E`) is direct and not circular.
-- `maxRecDepth`: the `rw [hNT, algDualPontryaginEquiv_symm_addPontryaginDualCongr]` step in
-- `key` exceeds the default recursion depth (measured: removing the option fails there).
set_option maxRecDepth 4000 in
/-- **Bijectivity of the degree-`1` adjoint pairing `θ₁`** (`dual:abstract` (i),
`ℤ`-free branch, `i = 1`; `cf:nakayama-tate-profinite` stationary-limit clause).

For `A : Rep ℤ G` finitely generated `ℤ`-free discrete and `C` a level-compact
`FormationModule`, the degree-`1` cup-adjoint `thetaOne A C fmC hCd` into the
algebraic `ℚ/ℤ`-dual `Ĥ¹(G, A) →+ QModZ` is bijective.  In this regime both
degree-`1` Tate groups are finite discrete torsion groups, so the algebraic dual
is the correct target and `thetaOne` is exactly the coercion of the assembled
profinite Nakayama–Tate isomorphism `nakayamaTateProfiniteOneAddEquiv` read back
through the finite algebraic-`ℚ/ℤ` ↔ Pontryagin bridge. -/
-- blueprint.tex dual:abstract (i), ℤ-free branch, i = 1; cf:nakayama-tate-profinite
theorem thetaOne_bijective (A C : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C) :
    Function.Bijective (thetaOne A C fmC hCd) := by
  classical
  -- Trivial-action stationary layer, identical to the one inside
  -- `nakayamaTateProfiniteOneAddEquiv`.
  set U₀ := (exists_openNormal_isFixedBy A hA
    (by convert (inferInstance : Module.Finite ℤ A) using 2; exact Subsingleton.elim _ _)
    ).choose with hU₀
  have hfx := (exists_openNormal_isFixedBy A hA
    (by convert (inferInstance : Module.Finite ℤ A) using 2; exact Subsingleton.elim _ _)
    ).choose_spec
  have htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a :=
    fun u a => hfx a (u : G) u.2
  -- Topology / finiteness on the module-side degree-1 group and its finite layer.
  let : TopologicalSpace ↥(tateProfinite A (2 - 1)) := aSideTopology A (2 - 1)
  have hMdisc : DiscreteTopology ↥(tateProfinite A (2 - 1)) := ⟨dite_eq_right (by norm_num)⟩
  have hMfin : Finite ↥(tateProfinite A (2 - 1)) := by
    rw [show (2 - 1 : ℤ) = 1 from by norm_num]; exact finite_tateProfiniteOne A hA
  let : TopologicalSpace ↥(groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1) := ⊥
  have hNdisc :
      DiscreteTopology ↥(groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1) :=
    ⟨rfl⟩
  have hNfin : Finite ↥(groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1) :=
    finite_degOneALayer A fmC U₀
  -- The exhibited additive isomorphism `E := NT-iso ≫ (algebraic–Pontryagin bridge)⁻¹`.
  set E := (nakayamaTateProfiniteOneAddEquiv A hA fmC).trans
      (algDualPontryaginEquiv ↥(tateProfinite A (2 - 1))).symm with hE
  -- Pointwise coercion identity `↥(thetaOne …) = ↥E`.
  have hfun : ⇑(thetaOne A C fmC hCd) = ⇑E := by
    funext x
    apply AddMonoidHom.ext
    intro y
    -- NT side: unfold the equiv and pull the A-side leg back to `y` (dual bridge).
    have hNT : nakayamaTateProfiniteOneAddEquiv A hA fmC x
        = addPontryaginDualCongr
            (show ↥(tateProfinite A (2 - 1)) ≃+
                ↥(groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1)
              from aSideStationaryLegOne A U₀ htriv)
            (finiteLayerDegOneTNPontryagin A fmC U₀ htriv
              (homStationaryLegAddEquiv A hA fmC U₀ htriv x)) := by
      simp only [nakayamaTateProfiniteOneAddEquiv, AddEquiv.trans_apply]
      rfl
    have key : E x y
        = (algDualPontryaginEquiv
            ↥(groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1)).symm
            (finiteLayerDegOneTNPontryagin A fmC U₀ htriv
              (homStationaryLegAddEquiv A hA fmC U₀ htriv x))
            (aSideStationaryLegOne A U₀ htriv y) := by
      change (algDualPontryaginEquiv ↥(tateProfinite A (2 - 1))).symm
          (nakayamaTateProfiniteOneAddEquiv A hA fmC x) y = _
      rw [hNT, algDualPontryaginEquiv_symm_addPontryaginDualCongr]
    -- theta side: reflect `thetaOne = dualityPairing₁` to the finite layer at `U₀`.
    have hLHS : thetaOne A C fmC hCd x y
        = finiteLayerDualityPairing₁ A C fmC U₀
            (homStationaryLegAddEquiv A hA fmC U₀ htriv x)
            (aSideStationaryLegOne A U₀ htriv y) := by
      have e1 := dualityPairing₁_reflection A C fmC hCd U₀
        (homStationaryLegAddEquiv A hA fmC U₀ htriv x)
        (aSideStationaryLegOne A U₀ htriv y)
      -- BUMP: A.1 translation 1 -- the `?w` / `?y_U` metavariables are instantiated
      -- explicitly (the `aSideStationaryLegOne` codomain vs `groupCohomology … 1` carrier seam).
      rw [← homStationaryLegAddEquiv_symm_apply A C hA fmC U₀ htriv,
        ← aSideStationaryLegOne_symm_apply A U₀ htriv (aSideStationaryLegOne A U₀ htriv y),
        AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply] at e1
      exact e1
    rw [hLHS, finiteLayerDualityPairing₁_eq_pontryagin A C fmC U₀ htriv
      (homStationaryLegAddEquiv A hA fmC U₀ htriv x) (aSideStationaryLegOne A U₀ htriv y)]
    exact key.symm
  -- Read off bijectivity.
  rw [hfun]
  exact E.bijective

/-- **Discrete algebraic dual ↔ continuous dual bridge** (`i = 1`).  For the
discrete degree-`1` `A`-side, the algebraic `ℚ/ℤ`-dual `Ĥ¹(G,A) →+ QModZ` and the
continuous dual `TateDisc A 1 →ₜ+ QModZd` are in bijection: continuity is automatic
(discrete source, discrete `QModZd`), the incarnation `TateDisc.equiv A 1` is an
`≃+`, and `QModZd`/`QModZ` are the same group.  Used to transport
`thetaOne_bijective` onto `thetaOneCts`. -/
@[implicit_reducible]
noncomputable def discreteDegOneDualEquiv (A : Rep ℤ G) :
    (↥(tateProfinite A 1) →+ QModZ) ≃ (TateDisc A 1 →ₜ+ QModZd) where
  toFun f := ⟨QModZd.ofHom (f.comp (TateDisc.equiv A 1).toAddMonoidHom),
      continuous_of_discreteTopology⟩
  invFun g := (QModZd.equiv.toAddMonoidHom.comp g.toAddMonoidHom).comp
      (TateDisc.equiv A 1).symm.toAddMonoidHom
  left_inv f := by
    ext y
    rfl
  right_inv g := by
    apply ContinuousAddMonoidHom.ext
    intro y
    rfl

/-- **Bijectivity of the continuous degree-`1` adjoint pairing `θ₁`**
(`dual:abstract` (i), `ℤ`-free branch, `i = 1`; discrete → profinite).  The
continuous adjoint pairing map `thetaOneCts` is a bijection, obtained from the
algebraic bijectivity `thetaOne_bijective` transported through the discrete source
incarnation `TateDisc.equiv (homRep A C) 1` and the discrete dual bridge
`discreteDegOneDualEquiv`.  Consumed by the `dual-4-2` packaging
(`thetaOne_iso_of_bijective_continuous_inv`) and the `dual-4-5` final assembly. -/
-- blueprint.tex dual:abstract (i), ℤ-free branch, i = 1; cf:nakayama-tate-profinite
theorem thetaOneCts_bijective (A C : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C) :
    Function.Bijective (thetaOneCts A C fmC hCd) := by
  have hfun : thetaOneCts A C fmC hCd
      = ⇑(discreteDegOneDualEquiv A) ∘ ⇑(thetaOne A C fmC hCd) ∘
          ⇑(TateDisc.equiv (homRep A C) 1) := by
    funext x
    apply ContinuousAddMonoidHom.ext
    intro y
    rfl
  rw [hfun]
  exact (discreteDegOneDualEquiv A).bijective.comp
    ((thetaOne_bijective A C hA fmC hCd).comp (TateDisc.equiv (homRep A C) 1).bijective)

end CFT.Duality
