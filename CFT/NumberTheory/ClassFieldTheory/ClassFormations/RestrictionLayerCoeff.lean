/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictionLayerSubstrate

public import CFT.RepresentationTheory.Homological.TateCohomology.CohomologyGroupIso


/-!
# Restriction layer coefficient iso: `(res_U C)^{V'}` over `U'/V'` vs `C^{resOpen V'}`

Mirror of `deflationLayerCoeffIso` (`CFT/ClassFormations/FiniteLayerDeflation.lean`)
for the restriction of a formation to an open subgroup `U : OpenSubgroup G`.  Where
deflation identifies `(D^K)^V` over `U/V` with `D^{Ṽ}` over `Ũ/Ṽ` across the
deflation layer-group iso, restriction identifies the layer coefficient
`((C|_U)|_{U'})^{V'.subgroupOf U'}` over `U'/V'` with the ambient layer coefficient
`(C|_{resOpen U'})^{(resOpen V').subgroupOf (resOpen U')}` over the mapped layer
`(resOpen U')/(resOpen V')`, transported along the layer-group equiv
`resLayerQuotEquiv` from the substrate.

Both invariants submodules live inside the common underlying module of `C`; the
inclusion `↥U ↪ G` is injective, so the two are identified by the identity on `C`.

## Main results (this file)

* `ClassFieldTheory.resLayerCoeffLinearEquiv` — the underlying identity-on-`C`
  `k`-linear identification of the two layer coefficient modules.
* `ClassFieldTheory.resLayerCoeffIso` — the representation isomorphism
  transporting the ambient layer coefficient across `resLayerQuotEquiv` onto the
  restriction layer coefficient.  Analog of `deflationLayerCoeffIso`.

Cites blueprint `cf:axioms` (a class formation restricts to open subgroups;
Serre, *Local Fields*).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ClassFieldTheory

universe u

section RestrictionCoeff

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (U : OpenSubgroup G) (U' V' : OpenSubgroup ↥(U : Subgroup G))
variable (C : Rep k G)

-- blueprint.tex cf:axioms — `C^{resOpen V'} ⊆ (res_U C)^{V'}` on vectors
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Forward membership.** A vector of `C` fixed by
`(resOpen V').subgroupOf (resOpen U')` (acting through `C|_{resOpen U'}`) is fixed by
`V'.subgroupOf U'` (acting through `(C|_U)|_{U'}`), since every element of `V'` maps
into `resOpen V' ≤ resOpen U'` under the injective inclusion `↥U ↪ G`. -/
theorem resCoeff_mem_layerU
    (y : Representation.invariants
      ((Rep.res (resOpen U U').toSubgroup.subtype C).ρ.comp
        ((resOpen U V').toSubgroup.subgroupOf (resOpen U U').toSubgroup).subtype)) :
    (y.1 : C) ∈ Representation.invariants
      ((Rep.res U'.toSubgroup.subtype (Rep.res (U : Subgroup G).subtype C)).ρ.comp
        (V'.toSubgroup.subgroupOf U'.toSubgroup).subtype) := by
  intro t
  -- The image of `t : ↥(V'.subgroupOf U')` under `↥U ↪ G` lies in `resOpen V' ≤ resOpen U'`.
  have hmemU' : ((U : Subgroup G).subtype (t.1 : ↥(U : Subgroup G)))
      ∈ (resOpen U U').toSubgroup := by
    rw [resOpen_toSubgroup]
    exact Subgroup.mem_map.mpr ⟨(t.1 : ↥(U : Subgroup G)), t.1.2, rfl⟩
  have hmemV' : ((U : Subgroup G).subtype (t.1 : ↥(U : Subgroup G)))
      ∈ (resOpen U V').toSubgroup := by
    rw [resOpen_toSubgroup]
    exact Subgroup.mem_map.mpr ⟨(t.1 : ↥(U : Subgroup G)), Subgroup.mem_subgroupOf.mp t.2, rfl⟩
  have hy := y.2 ⟨⟨_, hmemU'⟩, Subgroup.mem_subgroupOf.mpr hmemV'⟩
  -- Both actions are `C.ρ ((t : ↥U) : G)`; equal by defeq of the subtype composites.
  exact hy

-- blueprint.tex cf:axioms — `(res_U C)^{V'} ⊆ C^{resOpen V'}` on vectors
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Backward membership.** A vector of `C` fixed by `V'.subgroupOf U'` (acting
through `(C|_U)|_{U'}`) is fixed by `(resOpen V').subgroupOf (resOpen U')` (acting
through `C|_{resOpen U'}`): any `g ∈ resOpen V'` is the image of some `b ∈ V'`, and
injectivity of `↥U ↪ G` pins the preimage. -/
theorem resCoeff_mem_layerResOpen
    (z : Representation.invariants
      ((Rep.res U'.toSubgroup.subtype (Rep.res (U : Subgroup G).subtype C)).ρ.comp
        (V'.toSubgroup.subgroupOf U'.toSubgroup).subtype)) :
    (z.1 : C) ∈ Representation.invariants
      ((Rep.res (resOpen U U').toSubgroup.subtype C).ρ.comp
        ((resOpen U V').toSubgroup.subgroupOf (resOpen U U').toSubgroup).subtype) := by
  intro s
  -- `s.1 : ↥(resOpen U')`, with `(s.1 : G) ∈ resOpen U'` and (from `s.2`) `∈ resOpen V'`.
  have hs₁ := (SetLike.ext_iff.mp (resOpen_toSubgroup U U') (s.1 : G)).mp s.1.2
  have hs₂ := (SetLike.ext_iff.mp (resOpen_toSubgroup U V') (s.1 : G)).mp
    (Subgroup.mem_subgroupOf.mp s.2)
  obtain ⟨a, ha, hae⟩ := Subgroup.mem_map.mp hs₁
  obtain ⟨b, hb, hbe⟩ := Subgroup.mem_map.mp hs₂
  have hab : a = b := (U : Subgroup G).subtype_injective (by rw [hae, hbe])
  have haV : a ∈ V'.toSubgroup := hab ▸ hb
  have hz := z.2 ⟨⟨a, ha⟩, Subgroup.mem_subgroupOf.mpr haV⟩
  -- Goal is `C.ρ ((s.1 : ↥(resOpen U')) : G) z.1 = z.1`; rewrite the group element to
  -- `(U).subtype a` via `hae`, then it is exactly `hz` (defeq of the subtype composites).
  exact (congrArg (fun g => (C.ρ g) z.1) hae).symm.trans hz

-- Identity-on-vectors relabel (every field `rfl`), tagged like its deflation twin
-- `deflationLayerCoeffLinearEquiv`: the naturality squares below need it at `.implicit`.
/-- **Coefficient identification (linear).** The underlying `k`-linear identity-on-`C`
identification of the two layer coefficient modules: the
`(resOpen V').subgroupOf (resOpen U')`-invariants of `C|_{resOpen U'}` equal the
`V'.subgroupOf U'`-invariants of `(C|_U)|_{U'}`, both being the vectors of `C` fixed
by `resOpen V'`.  Analog of `deflationLayerCoeffLinearEquiv`. -/
-- blueprint.tex cf:axioms — `C^{resOpen V'} = (res_U C)^{V'}` on vectors
@[implicit_reducible]
noncomputable def resLayerCoeffLinearEquiv :
    Representation.invariants
      ((Rep.res (resOpen U U').toSubgroup.subtype C).ρ.comp
        ((resOpen U V').toSubgroup.subgroupOf (resOpen U U').toSubgroup).subtype)
      ≃ₗ[k] Representation.invariants
        ((Rep.res U'.toSubgroup.subtype (Rep.res (U : Subgroup G).subtype C)).ρ.comp
          (V'.toSubgroup.subgroupOf U'.toSubgroup).subtype) where
  toFun y := ⟨y.1, resCoeff_mem_layerU U U' V' C y⟩
  invFun z := ⟨z.1, resCoeff_mem_layerResOpen U U' V' C z⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable [(V'.toSubgroup.subgroupOf U'.toSubgroup).Normal]

-- Iso relabel (`Rep.mkIso` of `resLayerCoeffLinearEquiv`), tagged like `deflationLayerCoeffIso`.
/-- **The restriction coefficient isomorphism** (analog of `deflationLayerCoeffIso`):
`Rep.res (resLayerQuotEquiv U U' V').toMonoidHom (layerCoeff C (resOpen U') (resOpen V'))
  ≅ layerCoeff (res_U C) U' V'`, i.e.
`(C|_{resOpen U'})^{(resOpen V').subgroupOf (resOpen U')} ≅ ((C|_U)|_{U'})^{V'.subgroupOf U'}`
transported along the layer-group iso `(resOpen U')/(resOpen V') ≅ U'/V'`.
Identity-on-`C` on underlying vectors. -/
-- blueprint.tex cf:axioms — restriction layer coefficient iso
@[implicit_reducible]
noncomputable def resLayerCoeffIso :
    Rep.res (resLayerQuotEquiv U U' V').toMonoidHom
        (Rep.quotientToInvariants (Rep.res (resOpen U U').toSubgroup.subtype C)
          ((resOpen U V').toSubgroup.subgroupOf (resOpen U U').toSubgroup))
      ≅ Rep.quotientToInvariants
          (Rep.res U'.toSubgroup.subtype (Rep.res (U : Subgroup G).subtype C))
          (V'.toSubgroup.subgroupOf U'.toSubgroup) :=
  Rep.mkIso <| Representation.Equiv.mk (resLayerCoeffLinearEquiv U U' V' C) <| by
    intro g
    refine QuotientGroup.induction_on g fun t => ?_
    -- On underlying vectors both actions are `C.ρ ((t : ↥U) : G)`: the layer-group
    -- equiv sends `[t]` to `[equivMapOfInjective t]` (`QuotientGroup.congr_mk`, defeq,
    -- with `coe_equivMapOfInjective_apply` defeq), and the coefficient identity is the
    -- identity on `C`, so the intertwining square closes definitionally.
    refine LinearMap.ext fun x => ?_
    apply Subtype.ext
    rfl

/-!
### Cohomology isos (parent deliverable)

Applying the group-cohomology change-of-group transport
`TateCohomology.groupCohomologyIsoOfCompatiblePair` to the compatible pair
`(resLayerQuotEquiv U U' V', resLayerCoeffIso U U' V' C)` gives, in each degree
`n`, the isomorphism
  `groupCohomology (layerCoeff (res_U C) U' V') n ≅
     groupCohomology (layerCoeff C (resOpen U') (resOpen V')) n`.
We package degrees `1` and `2` as the `OpenSubgroup`-indexed `layerCohH1/H2`
(`AxiomsSubstrate`): the coefficient objects `layerCohH{1,2}` reads off are
definitionally the plain-`Subgroup` `Rep.quotientToInvariants` expressions that
`resLayerCoeffIso` uses, so the packaging is transparent.  Analog of
`deflationLayerCohH1Iso` / `deflationLayerCohH2Iso`. -/

/-- **The restriction degree-1 cohomology iso** of the parent deliverable:
`layerCohH1 (res_U C) U' V' ≅ layerCohH1 C (resOpen U') (resOpen V')`
(i.e. `Ĥ¹(U'/V', (res_U C)^{V'}) ≅ Ĥ¹((resOpen U')/(resOpen V'), C^{resOpen V'})`
in the ordinary/positive range), induced by the compatible pair
`(resLayerQuotEquiv, resLayerCoeffIso)` via `groupCohomology.map` along
`resLayerQuotEquiv`.  Analog of `deflationLayerCohH1Iso`. -/
-- blueprint.tex foundations:H1 / cf:axioms — restriction H¹ iso
noncomputable def resLayerCohH1Iso (hV'U' : V' ≤ U') :
    layerCohH1 (Rep.res (U : Subgroup G).subtype C) U' V' hV'U'
      ≅ layerCohH1 C (resOpen U U') (resOpen U V') (resOpen_mono U U' V' hV'U') :=
  TateCohomology.groupCohomologyIsoOfCompatiblePair
    (resLayerQuotEquiv U U' V') (resLayerCoeffIso U U' V' C) 1

/-- **The restriction degree-2 cohomology iso** of the parent deliverable:
`layerCohH2 (res_U C) U' V' ≅ layerCohH2 C (resOpen U') (resOpen V')`
(i.e. `Ĥ²(U'/V', (res_U C)^{V'}) ≅ Ĥ²((resOpen U')/(resOpen V'), C^{resOpen V'})`
in the ordinary/positive range), induced by the compatible pair
`(resLayerQuotEquiv, resLayerCoeffIso)` via `groupCohomology.map` along
`resLayerQuotEquiv`.  Analog of `deflationLayerCohH2Iso`. -/
-- blueprint.tex foundations:H2 / cf:axioms — restriction H² iso
noncomputable def resLayerCohH2Iso (hV'U' : V' ≤ U') :
    layerCohH2 (Rep.res (U : Subgroup G).subtype C) U' V' hV'U'
      ≅ layerCohH2 C (resOpen U U') (resOpen U V') (resOpen_mono U U' V' hV'U') :=
  TateCohomology.groupCohomologyIsoOfCompatiblePair
    (resLayerQuotEquiv U U' V') (resLayerCoeffIso U U' V' C) 2

end RestrictionCoeff

section RestrictionLayerNaturality

/-! ### Naturality of the restriction layer H² iso (axiom-(II) transport squares)

Mirror of `deflationLayerCohH2Iso_naturality_inf` /
`deflationLayerCohH2Iso_naturality_res`
(`CFT/ClassFormations/FiniteLayerDeflation.lean`) for the restriction to an open
subgroup `U ≤ G`.  For a chain `W' ≤ V' ≤ U'` of open subgroups of `↥U` (all
normal in `↥U`), the restriction layer H² iso `resLayerCohH2Iso` intertwines the
finite-layer inflation / restriction maps upstairs on `↥U` (for `res_U C`) with
the corresponding maps downstairs on `G` at the pushed-forward subgroups
`resOpen …` (for `C`).

Unlike the deflation naturality — where `deflationLayerCohH2Iso` was stated over
plain-`Subgroup` `Rep.quotientToInvariants` coefficients, forcing a plain-`Subgroup` mirror of
the layer machinery — `resLayerCohH2Iso` is packaged over the `OpenSubgroup`
`layerCohH2` (`AxiomsSubstrate`).  So the finite-layer maps here are the
`OpenSubgroup`-packaged `layerInf` / `layerRes` directly.

Proof shape follows the deflation naturality proofs: unfold `layerInf` /
`layerRes` to `inflationMap` / `groupCohomology.map` and `resLayerCohH2Iso` to
`groupCohomologyIsoOfCompatiblePair` (`groupCohomologyIsoOfCompatiblePair_hom`),
combine the composites with `groupCohomology.map_comp`, then close with
`groupCohomology.map_congr` — the underlying group homs agree on generators
(`resLayerQuotEquiv_symm_mk` + `QuotientGroup.map_mk`) and both coefficient
morphisms are the identity-on-`C`-vectors inclusion. -/

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (U : OpenSubgroup G) (U' V' W' : OpenSubgroup ↥(U : Subgroup G))
variable (C : Rep k G)

open ContinuousCohomology (inflationMap)
open TateCohomology (groupCohomologyIsoOfCompatiblePair_hom)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The inverse of the restriction layer-group equiv on a generator: since
`resLayerQuotEquiv = QuotientGroup.congr _ _ (equivMapOfInjective …)`, its inverse
sends `mk x` to `mk (equivMapOfInjective.symm x)`.  Analog of
`deflationLayerQuotEquiv_symm_mk`, used to match the group homs underneath the
inflation / restriction naturality squares. -/
-- blueprint.tex cf:axioms — `resLayerQuotEquiv⁻¹` on layer classes
theorem resLayerQuotEquiv_symm_mk
    [(V'.toSubgroup.subgroupOf U'.toSubgroup).Normal]
    (x : ↥(resOpen U U').toSubgroup) :
    (resLayerQuotEquiv U U' V').symm (QuotientGroup.mk x)
      = QuotientGroup.mk
          ((U'.toSubgroup.equivMapOfInjective (U : Subgroup G).subtype
            (U : Subgroup G).subtype_injective).symm x) := by
  rfl

variable [(V'.toSubgroup.subgroupOf U'.toSubgroup).Normal]
variable [(W'.toSubgroup.subgroupOf U'.toSubgroup).Normal]
variable [(W'.toSubgroup.subgroupOf V'.toSubgroup).Normal]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [(W'.toSubgroup.subgroupOf V'.toSubgroup).Normal] in
/-- **Inflation naturality of the restriction H² layer iso** (parent deliverable).
For a chain `W' ≤ V' ≤ U'` of open subgroups of `↥U` (all normal in `↥U`, with
push-forwards `resOpen W' ≤ resOpen V' ≤ resOpen U'` in `G`), the restriction H²
layer iso intertwines layer inflation upstairs on `↥U` (for `res_U C`) with layer
inflation downstairs on `G` (for `C`):

    coh(res_U C, U', V') --inf_{res_U C}--> coh(res_U C, U', W')
         | ≅ iso_{U',V'}                          | ≅ iso_{U',W'}
         v                                        v
    coh(C, resOpen U', resOpen V') --inf_C--> coh(C, resOpen U', resOpen W')

commutes.  Both inflations are `AxiomsSubstrate.layerInf`; the two vertical isos
are `resLayerCohH2Iso`. -/
-- blueprint.tex foundations:inf-res / cf:axioms (restriction H² inflation naturality)
theorem resLayerCohH2Iso_naturality_inf (hW'V' : W' ≤ V') (hV'U' : V' ≤ U') :
    layerInf (Rep.res (U : Subgroup G).subtype C) U' V' W' hW'V' hV'U'
        ≫ (resLayerCohH2Iso U U' W' C (hW'V'.trans hV'U')).hom
      = (resLayerCohH2Iso U U' V' C hV'U').hom
        ≫ layerInf C (resOpen U U') (resOpen U V') (resOpen U W')
            (resOpen_mono U V' W' hW'V') (resOpen_mono U U' V' hV'U') := by
  rw [layerInf, layerInf, inflationMap, inflationMap, resLayerCohH2Iso, resLayerCohH2Iso,
    groupCohomologyIsoOfCompatiblePair_hom, groupCohomologyIsoOfCompatiblePair_hom,
    ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ 2
  · refine MonoidHom.ext fun x => ?_
    induction x using QuotientGroup.induction_on with | H u =>
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, QuotientGroup.map_mk,
      MonoidHom.id_apply, resLayerQuotEquiv_symm_mk]
  · refine LinearMap.ext fun v => ?_
    apply Subtype.ext
    rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Restriction naturality of the restriction H² layer iso** (parent deliverable;
companion of `resLayerCohH2Iso_naturality_inf`).  For a chain `W' ≤ V' ≤ U'` of
open subgroups of `↥U` with push-forwards `resOpen W' ≤ resOpen V' ≤ resOpen U'`
in `G`, the restriction H² layer iso intertwines the change-of-base-group
restriction `V'/W' ↪ U'/W'` upstairs on `↥U` (for `res_U C`) with the
restriction `resOpen V'/resOpen W' ↪ resOpen U'/resOpen W'` downstairs on `G`
(for `C`):

    coh(res_U C, U', W') --res_{res_U C}--> coh(res_U C, V', W')
         | ≅ iso_{U',W'}                          | ≅ iso_{V',W'}
         v                                        v
    coh(C, resOpen U', resOpen W') --res_C--> coh(C, resOpen V', resOpen W')

commutes.  Both restrictions are `AxiomsSubstrate.layerRes`; the two vertical
isos are `resLayerCohH2Iso` at the two base groups `U'` and `V'`. -/
-- blueprint.tex foundations:inf-res / cf:axioms (restriction H² restriction naturality)
theorem resLayerCohH2Iso_naturality_res (hW'V' : W' ≤ V') (hV'U' : V' ≤ U') :
    layerRes (Rep.res (U : Subgroup G).subtype C) U' V' W' hW'V' hV'U'
        ≫ (resLayerCohH2Iso U V' W' C hW'V').hom
      = (resLayerCohH2Iso U U' W' C (hW'V'.trans hV'U')).hom
        ≫ layerRes C (resOpen U U') (resOpen U V') (resOpen U W')
            (resOpen_mono U V' W' hW'V') (resOpen_mono U U' V' hV'U') := by
  rw [layerRes, layerRes, resLayerCohH2Iso, resLayerCohH2Iso,
    groupCohomologyIsoOfCompatiblePair_hom, groupCohomologyIsoOfCompatiblePair_hom,
    ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ 2
  · refine MonoidHom.ext fun x => ?_
    induction x using QuotientGroup.induction_on with | H u =>
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, layerResHom,
      QuotientGroup.map_mk, resLayerQuotEquiv_symm_mk]
    refine congrArg QuotientGroup.mk ?_
    symm
    -- BUMP (A.1): `rw [MulEquiv.symm_apply_eq]` no longer unifies `↥↑(resOpen U U')` with
    -- `↥(Subgroup.map (↑U).subtype ↑U')` at implicit transparency; elaborate the lemma instead.
    refine (MulEquiv.symm_apply_eq _).mpr ?_
    apply Subtype.ext
    simp only [Subgroup.coe_inclusion, Subgroup.coe_equivMapOfInjective_apply]
    -- BUMP (A.1): the old `rw [← coe_equivMapOfInjective_apply, MulEquiv.apply_symm_apply]`
    -- left the `hf` metavariable untyped; give the equiv and the `apply_symm_apply` term.
    exact (congrArg Subtype.val (MulEquiv.apply_symm_apply
      (V'.toSubgroup.equivMapOfInjective (U : Subgroup G).subtype
        (U : Subgroup G).subtype_injective) u)).symm
  · refine LinearMap.ext fun v => ?_
    rfl

end RestrictionLayerNaturality

end ClassFieldTheory
