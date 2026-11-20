/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShift

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShiftIso

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInducedAcyclic

public import CFT.RepresentationTheory.Homological.ContCohomology.InvariantsLeftExact

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# The `V`-invariants short exact sequence of the continuous dimension shift

For an open normal subgroup `V ⊴ G` of a profinite group `G` and a discrete
`G`-module `A`, applying the `V`-invariants functor
`Rep.quotientToInvariantsFunctor V : Rep k G ⥤ Rep k (G ⧸ V)` to the defining
short exact sequence of the *continuous* dimension shift

  `contShiftUpShortComplex A : 0 → A → contInd A → contShiftUp A → 0`
  (`CFT/ProfiniteCohomology/ContinuousDimensionShift.lean`)

yields a short exact sequence of `G ⧸ V`-representations

  `0 → A^V → (contInd A)^V → (contShiftUp A)^V → 0`.

This is the layer-`V` invariants SES consumed by the continuous-shift layer
bridge (parent task `-4`): each term `B^V = Rep.quotientToInvariants B V`
(`CFT/ProfiniteCohomology/FiniteLayers.lean`) is a `G ⧸ V`-representation, and
the bridge feeds the resulting SES into the layer δ-iso comparison.

## Faithfulness / mechanism (blueprint `foundations:les` / `foundations:dim-shift`)

The invariants functor `A ↦ A^V` is **only left exact** over a general
`CommRing`, so:

* `mono_f` (injectivity of `A^V → (contInd A)^V`) and `exact` (exactness at the
  middle term) are automatic from left-exactness
  (`quotientToInvariantsFunctor_map_mono_f`, `quotientToInvariantsFunctor_map_exact`
  in `CFT/ProfiniteCohomology/InvariantsLeftExact.lean`), applied to the
  `G`-level short exactness `contShiftUpShortComplex_shortExact`;
* `epi_g` (surjectivity of `(contInd A)^V → (contShiftUp A)^V`) is exactly the
  vanishing of the connecting map into `H¹(V, res A)`.  Because `contInd A` is a
  *discrete* (smooth) `G`-module, the obstruction cocycle `v ↦ v·b − b` is
  continuous, so the obstruction lives in **continuous** cohomology
  `H¹_cont(V, res A)`; it is threaded through the hypothesis
  `IsZero (continuousCohomology 1 (discreteModel (Rep.res V.subtype A)))`
  — the `hvanish` supply at `i = 1` — with **no** strengthening to any new
  hypothesis on `A` (in particular *not* to abstract `groupCohomology`
  vanishing, which is strictly stronger and generally false here).

The right-exactness input `epi_g` is isolated as
`contShiftUpInvariants_epi_g` (the continuous analogue of
`ClassFieldTheory.RelativeTNDimShift.epi_invariantsMidMap_of_h1_isZero`,
threaded through the continuous long exact sequence
`ContinuousDimensionShiftLES` and the degree-zero identification
`forgottenContCohomologyZeroIso`, assembled from Mathlib's `ContinuousCohomology.zeroIso`,
made natural as `ContinuousCohomology.zeroNatIso`).  It is now proved: the LES
segment `H⁰_cont(V, res (contInd A)) → H⁰_cont(V, res (contShiftUp A)) →
H¹_cont(V, res A)` is exact, its target vanishes by `h1`, so the connecting `δ`
is zero and the middle `H⁰`-map is epi (`ShortComplex.Exact.epi_f`); transporting
that epi across the degree-0 iso and `quotientToInvariantsForgetIso` (then
stripping `forget₂`) yields epi of the invariants-mapped `.g`.

-- blueprint.tex foundations:les / foundations:dim-shift (layer-`V` invariants SES)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ContinuousCohomology ShortComplex

namespace ContinuousCohomology

universe u

section ZeroIso

/-! ## The degree-0 identification `H⁰_cont(H, -) ≅ (-)^H`

For a compact group `H`, the degree-0 forgotten continuous cohomology functor
`forgottenContCohomologyFunctor 0 : Rep k H ⥤ ModuleCat k` is naturally
isomorphic to the invariants functor `Rep.invariantsFunctor k H`.  This is the
continuous analogue of `groupCohomology.H0Iso`, assembled from
`forgottenContCohomologyNatIso 0` (homology of the forgotten cochain complex is
the forgotten continuous cohomology of the discrete model),
`ContinuousCohomology.zeroNatIso` (the natural version of Mathlib's
`ContinuousCohomology.zeroIso : continuousCohomology 0 X ≅ Xᴴ`, staged in upstream), and
the observation that the
topological invariants submodule of the discrete model `discreteModel B` is,
carrier for carrier, the ordinary invariants submodule `B.ρ.invariants`.

-- blueprint.tex foundations:les (degree-0 identification `H⁰_cont ≅ (-)^H`) -/

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]

/-- The `k`-linear equivalence identifying the topological `H`-invariants of the
discrete model `discreteModel B` with the ordinary invariants `B.ρ.invariants`.
Both are the submodule of `B` of vectors fixed by every `g : H` (the two
membership conditions are definitionally equal, since
`((discreteModel B).ρ g).hom x = B.ρ g x`). -/
-- blueprint.tex foundations:les
noncomputable def contInvariantsEquiv (B : Rep.{u} k H) :
    ((forgetTopModuleCat k).obj ((TopRep.invariantsFunctor k H).obj (discreteModel B)))
      ≃ₗ[k] ↥(B.ρ.invariants) where
  toFun x := ⟨x.val, fun g => x.property g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨x.val, fun g => x.property g⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The degree-0 identification, natural version**
`H⁰_cont(H, discreteModel -) ≅ (-)^H`.  On the discrete-model side the invariants
carrier coincides with `B.ρ.invariants` (`contInvariantsEquiv`); naturality is the
common fact that both functors act by restricting the underlying `k`-linear map to
the invariants submodule. -/
-- blueprint.tex foundations:les
noncomputable def contInvariantsZeroNatIso :
    discreteModelFunctor (k := k) (H := H) ⋙
        TopRep.invariantsFunctor k H ⋙ forgetTopModuleCat k ≅
      Rep.invariantsFunctor k H :=
  NatIso.ofComponents (fun B => (contInvariantsEquiv B).toModuleIso)
    (by intro X Y f; ext x; rfl)

/-- **The degree-0 identification** (continuous analogue of `groupCohomology.H0Iso`):
the degree-0 forgotten continuous cohomology functor is naturally isomorphic to the
invariants functor `Rep.invariantsFunctor k H`.  Assembled from
`forgottenContCohomologyNatIso 0`, `ContinuousCohomology.zeroNatIso` and
`contInvariantsZeroNatIso`. -/
-- blueprint.tex foundations:les (`H⁰_cont(H, -) ≅ (-)^H`)
noncomputable def forgottenContCohomologyZeroIso :
    forgottenContCohomologyFunctor (k := k) (H := H) 0 ≅ Rep.invariantsFunctor k H :=
  forgottenContCohomologyNatIso 0 ≪≫
    Functor.isoWhiskerLeft discreteModelFunctor
      (Functor.isoWhiskerRight (ContinuousCohomology.zeroNatIso k H)
        (forgetTopModuleCat k)) ≪≫
    contInvariantsZeroNatIso

end ZeroIso

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **General-ShortComplex continuous invariants right-exactness** (blueprint
`foundations:les` / `cf:tate-les-lc-surj`).  For an *arbitrary* short exact
sequence `Sc : 0 → X₁ → X₂ → X₃ → 0` of `G`-representations whose **middle term
`X₂` is discrete**, an open normal `V ⊴ G` (a closed normal subgroup) of a
profinite group `G`, and the vanishing of the *continuous* cohomology
`H¹_cont(V, res X₁) = 0`, the induced map on `V`-invariants `X₂^V → X₃^V` — i.e.
`.g` of the invariants-mapped sequence — is an epimorphism.

This is the honest general analogue of `contShiftUpInvariants_epi_g` (now the
special case `Sc = contShiftUpShortComplex A`, whose middle term `contInd A` is
discrete).  The invariants functor is only left exact, so this epi is a genuine
cohomological input; its obstruction is the continuous connecting map into
`H¹_cont(V, res X₁)`, forced to be **continuous** (not abstract `groupCohomology`)
cohomology by smoothness of the discrete middle term.  It is the continuous
replacement for
`ClassFieldTheory.RelativeTNDimShift.epi_invariantsMidMap_of_h1_isZero`
(whose abstract `groupCohomology (Rep.res W.subtype X₁) 1` vanishing over the
infinite open `V` is strictly stronger and generally false — see the module
docstring).  The discreteness hypothesis is on `X₂` (not `X₁`): it makes the
restricted cochain sequence short exact (`forgottenContCochain_epi`), hence the
continuous LES exists; the connecting target `H¹_cont(V, res X₁)` is where the
obstruction lives. -/
-- blueprint.tex foundations:les (invariants right-exactness under `H¹_cont(V, res Sc.X₁) = 0`)
theorem epi_invariantsMidMap_of_contH1_isZero {Sc : ShortComplex (Rep.{u} k G)}
    (hSE : Sc.ShortExact) (V : Subgroup G) [V.Normal]
    (hVc : IsClosed (V : Set G)) (hX₂d : IsDiscrete Sc.X₂)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} V.subtype Sc.X₁)))) :
    Epi ((Sc.map (Rep.quotientToInvariantsFunctor (k := k) V)).g) := by
  have : CompactSpace ↥V := isCompact_iff_compactSpace.mp hVc.isCompact
  set X : ShortComplex (Rep.{u} k ↥V) := Sc.map (Rep.resFunctor.{u} V.subtype) with hXdef
  have hSexact : X.ShortExact := hSE.map_of_exact (Rep.resFunctor.{u} V.subtype)
  have hX₂ : IsDiscrete X.X₂ := isDiscrete_res Sc.X₂ V hX₂d
  have hexact := mapShortComplex₃_exact hSexact hX₂ (i := 0) (j := 1) rfl
  have hz1 : IsZero ((forgottenContCohomologyFunctor 1).obj X.X₁) :=
    (isZero_forgottenContCohomology_iff 1 X.X₁).2 h1
  have hg0 : (mapShortComplex₃ hSexact hX₂ (i := 0) (j := 1) rfl).g = 0 :=
    hz1.eq_of_tgt _ _
  have hf_eq : (mapShortComplex₃ hSexact hX₂ (i := 0) (j := 1) rfl).f
      = (forgottenContCohomologyFunctor 0).map X.g := rfl
  have hepi_f : Epi ((forgottenContCohomologyFunctor 0).map X.g) :=
    hf_eq ▸ hexact.epi_f hg0
  have hnat := (forgottenContCohomologyZeroIso (k := k) (H := ↥V)).hom.naturality X.g
  have : Epi ((forgottenContCohomologyFunctor 0).map X.g ≫
      (forgottenContCohomologyZeroIso (k := k) (H := ↥V)).hom.app X.X₃) :=
    epi_comp _ _
  rw [hnat] at this
  have hepiInv : Epi ((Rep.invariantsFunctor k ↥V).map X.g) :=
    epi_of_epi ((forgottenContCohomologyZeroIso (k := k) (H := ↥V)).hom.app X.X₂) _
  have hgmap : X.g = (Rep.resFunctor V.subtype).map Sc.g := ShortComplex.map_g _ _
  rw [hgmap] at hepiInv
  have hepiInv' :
      Epi ((Rep.resFunctor V.subtype ⋙ Rep.invariantsFunctor k ↥V).map Sc.g) := hepiInv
  have hnat2 := (quotientToInvariantsForgetIso (k := k) V).inv.naturality Sc.g
  have : Epi ((Rep.resFunctor V.subtype ⋙ Rep.invariantsFunctor k ↥V).map Sc.g ≫
      (quotientToInvariantsForgetIso (k := k) V).inv.app Sc.X₃) :=
    epi_comp _ _
  rw [hnat2] at this
  have hepiForget :
      Epi ((Rep.quotientToInvariantsFunctor (k := k) V ⋙ forget₂ (Rep k (G ⧸ V)) (ModuleCat k)).map
        Sc.g) :=
    epi_of_epi ((quotientToInvariantsForgetIso (k := k) V).inv.app Sc.X₂) _
  have hepiQuot : Epi ((Rep.quotientToInvariantsFunctor (k := k) V).map Sc.g) :=
    (forget₂ (Rep k (G ⧸ V)) (ModuleCat k)).epi_of_epi_map hepiForget
  rw [ShortComplex.map_g]
  exact hepiQuot

/-- **Right-exactness of the layer-`V` invariants of the continuous dimension
shift** (blueprint `foundations:les`; the `H¹(V, res A)`-vanishing input).  For an
open normal `V ⊴ G` (given as a closed normal subgroup) of a profinite group `G`
and a discrete `G`-module `A` with vanishing *continuous* cohomology
`H¹_cont(V, res A) = 0`, the map on `V`-invariants
`(contInd A)^V → (contShiftUp A)^V` — i.e. `.g` of the invariants-mapped defining
sequence — is an epimorphism.  It is the special case of
`epi_invariantsMidMap_of_contH1_isZero` where the middle term is `contInd A`
(discrete). -/
-- blueprint.tex foundations:les (invariants right-exactness under `H¹_cont(V, res A) = 0`)
theorem contShiftUpInvariants_epi_g (A : Rep.{u} k G) (V : Subgroup G) [V.Normal]
    (hVc : IsClosed (V : Set G)) (hA : IsDiscrete A)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} V.subtype A)))) :
    Epi ((contShiftUpShortComplex A).map
      (Rep.quotientToInvariantsFunctor (k := k) V)).g :=
  epi_invariantsMidMap_of_contH1_isZero (contShiftUpShortComplex_shortExact A) V hVc
    (isDiscrete_contInd hA) h1

/-- **The layer-`V` invariants SES of the continuous dimension shift** (blueprint
`foundations:les` / `foundations:dim-shift`).  For an open normal `V ⊴ G` (a
closed normal subgroup) of a profinite group `G`, a discrete `G`-module `A` and
the continuous-cohomology vanishing `H¹_cont(V, res A) = 0`, applying the
`V`-invariants functor to the defining sequence
`0 → A → contInd A → contShiftUp A → 0` yields a short exact sequence of
`G ⧸ V`-representations

  `0 → A^V → (contInd A)^V → (contShiftUp A)^V → 0`.

Assembly: `mono_f` and `exact` are the automatic left-exactness of `A ↦ A^V`
(`quotientToInvariantsFunctor_map_mono_f`, `quotientToInvariantsFunctor_map_exact`)
applied to the `G`-level short exactness `contShiftUpShortComplex_shortExact`, and
`epi_g` is the cohomological right-exactness input `contShiftUpInvariants_epi_g`. -/
-- blueprint.tex foundations:les / foundations:dim-shift (layer-`V` invariants SES)
theorem contShiftUpInvariants_shortExact (A : Rep.{u} k G) (V : Subgroup G) [V.Normal]
    (hVc : IsClosed (V : Set G)) (hA : IsDiscrete A)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} V.subtype A)))) :
    ((contShiftUpShortComplex A).map
      (Rep.quotientToInvariantsFunctor (k := k) V)).ShortExact :=
  have hS := contShiftUpShortComplex_shortExact A
  { exact := quotientToInvariantsFunctor_map_exact hS V
    mono_f := quotientToInvariantsFunctor_map_mono_f hS V
    epi_g := contShiftUpInvariants_epi_g A V hVc hA h1 }

end ContinuousCohomology
