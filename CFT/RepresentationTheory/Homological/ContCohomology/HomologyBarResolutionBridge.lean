/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# Bar-resolution normal form for `groupHomology.groupHomologyIso`

This module records the first, resolution-*specific* stepping stone toward the
resolution-generic degree-`0` bridge
`groupHomologyIso M 0 P` ↔ `H0Iso M`
(task `profinite-cohom-…-h2-bridge`): the fact that, when the chosen projective
resolution is Mathlib's **bar resolution** `barResolution k G`, the general
presentation

    groupHomologyIso A n (barResolution k G) :
      groupHomology A n ≅ ((barResolution k G).complex.coinvariantsTensorObj A).homology n

collapses to the homology map of the *inhomogeneous-chains* comparison
`inhomogeneousChainsIso A`.

The reason is definitional: Mathlib defines
(`GroupHomology/Basic.lean`)

    groupHomologyIsoTor A n
      = isoOfQuasiIsoAt (HomotopyEquiv.ofIso (inhomogeneousChainsIso A)).hom n
        ≪≫ (torIso A (barResolution k G) n).symm
    groupHomologyIso A n P = groupHomologyIsoTor A n ≪≫ torIso A P n,

so for `P = barResolution k G` the two `torIso A (barResolution k G) n` factors
cancel and the surviving factor is `isoOfQuasiIsoAt … n`, whose `.hom` is
`homologyMap (inhomogeneousChainsIso A).hom n` (by `isoOfQuasiIsoAt_hom`).

This is the exact bar-resolution instance the H₀ handle needs on the `G`-side
(`M = Rep.ind S.subtype C`, `P = barResolution k G`).  It reduces the
still-open genuine-augmentation identification `… ↔ H0Iso M` to a comparison of
`homologyMap (inhomogeneousChainsIso M).hom 0` with `(H0Iso M).hom`, i.e. to the
degree-`0` opcycles/coinvariants identification for the bar complex — no longer
entangled with the `Tor`/`isoLeftDerivedObj` derived-functor comparison.

-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree; H₀-as-coinvariants)
-/

@[expose] public section

open CategoryTheory Rep Representation groupHomology Limits

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [DecidableEq G] (A : Rep k G)

omit [DecidableEq G] in
attribute [local implicit_reducible]
  HomotopyEquiv.ofIso Rep.barResolution groupHomologyIso groupHomologyIsoTor in
/-- **Bar-resolution normal form for `groupHomologyIso` (all degrees).**

When the projective resolution is the bar resolution `barResolution k G`, the
general-resolution homology presentation `groupHomologyIso A n (barResolution k G)`
has `.hom` equal to the homology map of the inhomogeneous-chains comparison
`inhomogeneousChainsIso A`.  The two `torIso A (barResolution k G) n` factors in
`groupHomologyIso = groupHomologyIsoTor ≪≫ torIso` cancel, leaving the
`isoOfQuasiIsoAt` of `inhomogeneousChainsIso A`, whose `.hom` is that homology
map (`isoOfQuasiIsoAt_hom`).

This is the reusable entry point for the degree-`0` bar-side of the
resolution-generic bridge to `H0Iso`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree)
theorem groupHomologyIso_barResolution_hom (n : ℕ) :
    (groupHomologyIso A n (barResolution k G)).hom
      = HomologicalComplex.homologyMap (inhomogeneousChainsIso A).hom n := by
  simp only [groupHomologyIso, groupHomologyIsoTor, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, isoOfQuasiIsoAt_hom]
  rfl

omit [DecidableEq G] in
open scoped Classical in
attribute [local implicit_reducible] Rep.barResolution in
/-- The `.inv` companion of `groupHomologyIso_barResolution_hom`: for the bar
resolution, `(groupHomologyIso A n (barResolution k G)).inv` is the homology map
of `(inhomogeneousChainsIso A).inv`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree)
theorem groupHomologyIso_barResolution_inv (n : ℕ) :
    (groupHomologyIso A n (barResolution k G)).inv
      = HomologicalComplex.homologyMap (inhomogeneousChainsIso A).inv n := by
  rw [← cancel_epi (groupHomologyIso A n (barResolution k G)).hom, Iso.hom_inv_id,
    groupHomologyIso_barResolution_hom, ← HomologicalComplex.homologyMap_comp,
    Iso.hom_inv_id, HomologicalComplex.homologyMap_id]
  rfl

/-!
## Degree-0 genuine augmentation for the bar complex (item (A))

We now deliver the degree-`0` identification of the bar-side homology
presentation against Mathlib's coinvariants presentation `groupHomology.H0Iso`,
via a *genuine* augmentation map — not the ad-hoc homology-level transport
`homologyMap (inhomogeneousChainsIso A).inv 0 ≫ (H0Iso A).hom`, which is opaque
on generators.

Instead we pin the augmentation through the **opcycles/cokernel** structure at
degree `0`.  Both `H0Iso A = (inhomogeneousChains A).isoHomologyι₀ ≪≫
opcyclesIso₀ A` and the bar homology at `0` are opcycles (= cokernel of the
degree-`1` differential, since a chain complex has no differential *out* of
degree `0`).  The genuine augmentation `opcyclesIso₀ A` is Mathlib's cokernel
comparison `d₁₀ArrowIso` identifying `(inhomogeneousChains A).opcycles 0` with
the coinvariants `A_G`, characterised on generators by
`pOpcycles_comp_opcyclesIso_hom` (`pOpcycles ≫ opcyclesIso₀.hom =
chainsIso₀.hom ≫ coinvariantsMk`).  Transporting it across the degree-`0`
component of `inhomogeneousChainsIso A` yields `barOpcyclesIso₀`, whose
defining generator formula is `pOpcycles_comp_barOpcyclesIso₀_hom` — the pin
that lets downstream (`h2`) compute `aug₀_bar` on `coinvariantsTensorMk` of the
degree-`0` generators.
-/

section Degree0

/-- **Genuine degree-`0` augmentation iso for the bar complex opcycles.**

The degree-`0` opcycles of `(barComplex k G).coinvariantsTensorObj A` are
isomorphic to the coinvariants `A_G = (coinvariantsFunctor k G).obj A`.  This is
Mathlib's cokernel-comparison augmentation `opcyclesIso₀ A` (for the
inhomogeneous chains, built from `d₁₀ArrowIso`), transported across the
degree-`0` component of the chain isomorphism `inhomogeneousChainsIso A`.  It is
characterised on generators by `pOpcycles_comp_barOpcyclesIso₀_hom`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree; H₀-as-coinvariants)
@[implicit_reducible]
noncomputable def barOpcyclesIso₀ :
    ((barComplex k G).coinvariantsTensorObj A).opcycles 0 ≅ (coinvariantsFunctor k G).obj A :=
  HomologicalComplex.opcyclesMapIso (inhomogeneousChainsIso A).symm 0 ≪≫ opcyclesIso₀ A

/-- **Genuine degree-`0` augmentation map** `aug₀_bar A` from the bar-side
homology presentation to the coinvariants `A_G`.

It factors through the degree-`0` opcycles via the canonical
`ChainComplex.isoHomologyι₀` (homology-`0` ≅ opcycles-`0` for an `ℕ`-indexed
chain complex) followed by the genuine cokernel augmentation `barOpcyclesIso₀`.
This is *not* the forbidden transport `homologyMap (inhomogeneousChainsIso
A).inv 0 ≫ (H0Iso A).hom`; it is pinned on generators by
`pOpcycles_comp_barOpcyclesIso₀_hom` through `isoHomologyι₀`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree; H₀-as-coinvariants)
noncomputable def aug₀_bar :
    ((barComplex k G).coinvariantsTensorObj A).homology 0 ⟶ (coinvariantsFunctor k G).obj A :=
  ((barComplex k G).coinvariantsTensorObj A).isoHomologyι₀.hom ≫ (barOpcyclesIso₀ A).hom

/-- `aug₀_bar A` is an isomorphism (a composite of the two isomorphisms
`isoHomologyι₀` and `barOpcyclesIso₀`). -/
instance : IsIso (aug₀_bar A) := by
  rw [aug₀_bar]; infer_instance

omit [DecidableEq G] in
/-- **Generator pin for `barOpcyclesIso₀`.**  Composed with the projection to
opcycles, the genuine augmentation `barOpcyclesIso₀ A` is the degree-`0`
component of `(inhomogeneousChainsIso A).inv` followed by `chainsIso₀` and the
coinvariants quotient `coinvariantsMk`.  This is the computable formula
downstream consumers use on `coinvariantsTensorMk` of degree-`0` generators. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree)
@[reassoc]
theorem pOpcycles_comp_barOpcyclesIso₀_hom :
    ((barComplex k G).coinvariantsTensorObj A).pOpcycles 0 ≫ (barOpcyclesIso₀ A).hom =
      (inhomogeneousChainsIso A).inv.f 0 ≫ (chainsIso₀ A).hom ≫ (coinvariantsMk k G).app A := by
  rw [barOpcyclesIso₀, Iso.trans_hom, HomologicalComplex.opcyclesMapIso_hom,
    ← Category.assoc, HomologicalComplex.p_opcyclesMap, Iso.symm_hom, Category.assoc,
    pOpcycles_comp_opcyclesIso_hom]

/-- Naturality of `ChainComplex.isoHomologyι₀` (`.hom` direction), derived from
the Mathlib `.inv` naturality lemma.  A general utility exposed (non-`private`)
for reuse in `HomologyIndIsoBaseCoinvariants`. -/
@[reassoc]
theorem homologyMap_comp_isoHomologyι₀_hom
    {K L : ChainComplex (ModuleCat k) ℕ} (φ : K ⟶ L) [K.HasHomology 0] [L.HasHomology 0] :
    HomologicalComplex.homologyMap φ 0 ≫ L.isoHomologyι₀.hom =
      K.isoHomologyι₀.hom ≫ HomologicalComplex.opcyclesMap φ 0 := by
  rw [← cancel_epi K.isoHomologyι₀.inv, ChainComplex.isoHomologyι₀_inv_naturality_assoc,
    Iso.inv_hom_id, Category.comp_id, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

omit [DecidableEq G] in
/-- **Item (A): the degree-`0` bar-side bridge to `H0Iso`.**

The coinvariants presentation `(H0Iso A).hom` equals the bar-side homology
presentation `homologyMap (inhomogeneousChainsIso A).hom 0` postcomposed with
the genuine augmentation `aug₀_bar A`.  Combined with the landed normal form
`groupHomologyIso_barResolution_hom`, this gives
`(H0Iso A).hom = (groupHomologyIso A 0 (barResolution k G)).hom ≫ aug₀_bar A`
(see `H0Iso_hom_eq_groupHomologyIso`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree; H₀-as-coinvariants)
theorem H0Iso_hom_eq :
    (H0Iso A).hom
      = HomologicalComplex.homologyMap (inhomogeneousChainsIso A).hom 0 ≫ aug₀_bar A := by
  rw [aug₀_bar, barOpcyclesIso₀, Iso.trans_hom, HomologicalComplex.opcyclesMapIso_hom,
    Iso.symm_hom, homologyMap_comp_isoHomologyι₀_hom_assoc,
    ← HomologicalComplex.opcyclesMap_comp_assoc, Iso.hom_inv_id,
    HomologicalComplex.opcyclesMap_id, Category.id_comp]
  rfl

omit [DecidableEq G] in
open scoped Classical in
attribute [local implicit_reducible] Rep.barResolution in
/-- **Item (A), `groupHomologyIso` form.**  Using the landed bar normal form,
the degree-`0` coinvariants presentation is the composite of the general
bar-resolution homology presentation `groupHomologyIso A 0 (barResolution k G)`
with the genuine augmentation `aug₀_bar A`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree; H₀-as-coinvariants)
theorem H0Iso_hom_eq_groupHomologyIso :
    (H0Iso A).hom
      = (groupHomologyIso A 0 (barResolution k G)).hom ≫ aug₀_bar A := by
  rw [groupHomologyIso_barResolution_hom, H0Iso_hom_eq]

end Degree0

/-!
## Degree-`0` genuine augmentation for an arbitrary projective resolution (item (B))

We now extend the degree-`0` bar-side bridge to an *arbitrary* projective
resolution `P : ProjectiveResolution (Rep.trivial k G k)`.

The genuine degree-`0` augmentation is the map induced by `P`'s own augmentation
`P.π : P.complex ⟶ (single₀).obj (trivial k G k)`: applying the functor
`F := (coinvariantsTensor k G).obj A` to `P.π.f 0 : P₀ ⟶ trivial k G k` and
using the cokernel/opcycles structure at degree `0` yields Mathlib's canonical
descent `ProjectiveResolution.fromLeftDerivedZero'`
`(F.mapHomologicalComplex _).obj P.complex |>.opcycles 0 ⟶ F.obj (trivial)`,
which we post-compose with the right-unitor identification
`F.obj (trivial k G k) = (A ⊗ 𝟙_)_G ≅ A_G` (`coinvTensorTrivialIso`).  Because
`trivial k G k` is the monoidal unit of `Rep k G` (`Rep.tensorUnit_V`), this
last iso is `(coinvariantsFunctor k G).mapIso (ρ_ A)`.

The key structural fact is *resolution-independence*: composed with the general
homology presentation `(groupHomologyIso A 0 P).hom`, the augmentation
`aug₀ P A` is **independent of `P`** — both `torIso A P 0 = P.isoLeftDerivedObj F 0`
and the descent `fromLeftDerivedZero'` are pinned by
`ProjectiveResolution.fromLeftDerivedZero_eq` to the single natural transformation
`F.fromLeftDerivedZero.app (trivial)`, whose factor `(torIso A P 0)` cancels
against the `torIso A P 0` inside `groupHomologyIso A 0 P`.  This is exactly
resolution-independence of the derived-functor comparison (`isoLeftDerivedObj`).
Specialising to `P = barResolution k G` and comparing against the bar-case
augmentation `aug₀_bar` (item (A)) transports the result to every `P`.
-/

section GeneralResolution

open MonoidalCategory

variable (P : ProjectiveResolution (Rep.trivial k G k))

/-- **Right-unitor identification** `F.obj (trivial k G k) ≅ A_G` for
`F = (coinvariantsTensor k G).obj A`.  Since `trivial k G k` is the monoidal unit
of `Rep k G`, `((coinvariantsTensor k G).obj A).obj (trivial k G k) =
(coinvariantsFunctor k G).obj (A ⊗ 𝟙_)`, and the right unitor `ρ_ A : A ⊗ 𝟙_ ≅ A`
induces the coinvariants iso to `A_G`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree; H₀-as-coinvariants)
@[implicit_reducible]
noncomputable def coinvTensorTrivialIso :
    ((coinvariantsTensor k G).obj A).obj (Rep.trivial k G k) ≅ (coinvariantsFunctor k G).obj A :=
  (coinvariantsFunctor k G).mapIso (ρ_ A)

/-- **Genuine degree-`0` augmentation map for an arbitrary resolution `P`.**

Induced by `P`'s augmentation `P.π`: it factors through the degree-`0` opcycles
via `ChainComplex.isoHomologyι₀`, then applies Mathlib's canonical descent
`P.fromLeftDerivedZero'` (which is `F.map (P.π.f 0)` on the opcycles generators,
see `pOpcycles_comp_aug₀'`), then the right-unitor identification to `A_G`.
This is *not* the ad-hoc transport `(groupHomologyIso A 0 P).inv ≫ (H0Iso A).hom`;
it is pinned on generators by `pOpcycles_comp_aug₀'`. -/
-- blueprint.tex profinite-cohom:functor-limit (b)
-- (Shapiro base-degree; H₀-as-coinvariants, any resolution)
noncomputable def aug₀ :
    (P.complex.coinvariantsTensorObj A).homology 0 ⟶ (coinvariantsFunctor k G).obj A :=
  (P.complex.coinvariantsTensorObj A).isoHomologyι₀.hom ≫
    P.fromLeftDerivedZero' ((coinvariantsTensor k G).obj A) ≫ (coinvTensorTrivialIso A).hom

omit [DecidableEq G] in
/-- **Generator pin for `aug₀`.**  On the degree-`0` opcycles, the augmentation is
`F.map (P.π.f 0)` followed by the right-unitor identification, where
`F = (coinvariantsTensor k G).obj A`.  This is the computable formula downstream
consumers use on `coinvariantsTensorMk` of the degree-`0` generators of `P`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree)
@[reassoc]
theorem pOpcycles_comp_aug₀' :
    (P.complex.coinvariantsTensorObj A).pOpcycles 0 ≫
        (P.fromLeftDerivedZero' ((coinvariantsTensor k G).obj A) ≫ (coinvTensorTrivialIso A).hom) =
      ((coinvariantsTensor k G).obj A).map (P.π.f 0) ≫ (coinvTensorTrivialIso A).hom := by
  exact ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc P
    ((coinvariantsTensor k G).obj A) (coinvTensorTrivialIso A).hom

omit [DecidableEq G] in
attribute [local implicit_reducible] Rep.Tor groupHomologyIso in
/-- **Resolution-independence of the degree-`0` derived-functor comparison.**

Composing the general homology presentation `(groupHomologyIso A 0 P).hom` with
the genuine augmentation `aug₀ P A` collapses (via
`ProjectiveResolution.fromLeftDerivedZero_eq` and cancellation of the two
`torIso A P 0` factors) to the single `P`-independent expression
`(groupHomologyIsoTor A 0).hom ≫ F.fromLeftDerivedZero.app (trivial) ≫
(coinvTensorTrivialIso A).hom`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree; resolution independence)
theorem groupHomologyIso_hom_comp_aug₀ :
    (groupHomologyIso A 0 P).hom ≫ aug₀ A P
      = (groupHomologyIsoTor A 0).hom ≫
          ((coinvariantsTensor k G).obj A).fromLeftDerivedZero.app (Rep.trivial k G k) ≫
            (coinvTensorTrivialIso A).hom := by
  rw [aug₀]
  simp only [groupHomologyIso, torIso, Iso.trans_hom,
    ProjectiveResolution.fromLeftDerivedZero_eq P ((coinvariantsTensor k G).obj A),
    Category.assoc]

omit [DecidableEq G] in
open scoped Classical in
/-- **Resolution-independence, symmetric form.** For any two projective
resolutions `P`, `Q` of `trivial k G k`, the degree-`0` augmentation composites
agree. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree; resolution independence)
theorem groupHomologyIso_hom_comp_aug₀_indep
    (Q : ProjectiveResolution (Rep.trivial k G k)) :
    (groupHomologyIso A 0 P).hom ≫ aug₀ A P = (groupHomologyIso A 0 Q).hom ≫ aug₀ A Q := by
  rw [groupHomologyIso_hom_comp_aug₀, groupHomologyIso_hom_comp_aug₀]

-- Local re-statements of Mathlib's two *private* `Resolution.lean` helper lemmas
-- (`Representation.μ_apply_single_single_leftRegular` /
-- `Representation.linearizeMap_single_diagonal`), which exist purely to sidestep the
-- `Action`/`Rep` defeq diamonds and are unusable by name from outside that file.
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree; bar augmentation scalar)
open scoped MonoidalCategory in
omit [DecidableEq G] in
private lemma barAug_mu (m : ℕ) (g : G) (r s : k) (f : Fin m → G) :
    @DFunLike.coe _ (TensorProduct k (MonoidAlgebra k (Action.leftRegular G).V) _)
      (fun _ ↦ MonoidAlgebra k ((Action.leftRegular G).V ⊗ (Fin m → G))) _
      (Representation.LinearizeMonoidal.μ (Action.leftRegular G) (Action.trivial G (Fin m → G)))
      (MonoidAlgebra.single g r ⊗ₜ[k] MonoidAlgebra.single f s)
    = MonoidAlgebra.single (g, f) (r * s) :=
  Representation.LinearizeMonoidal.μ_apply_single_single
    (X := Action.leftRegular G) (Y := Action.trivial G (Fin m → G)) g f r s

open scoped MonoidalCategory in
omit [DecidableEq G] in
private lemma barAug_linearizeMap (m : ℕ) (g : G) (f : Fin m → G) (r : k) :
    @DFunLike.coe _ (MonoidAlgebra k ((Action.leftRegular G).V ⊗ (Fin m → G)))
      (fun _ ↦ MonoidAlgebra k (Action.diagonal G (m + 1)).V) _
      (Representation.linearizeMap (Action.diagonalSuccIsoTensorTrivial G m).inv)
      (MonoidAlgebra.single (g, f) r)
    = MonoidAlgebra.single ((Action.diagonalSuccIsoTensorTrivial G m).inv.hom (g, f)) r :=
  Representation.linearizeMap_single (Action.diagonalSuccIsoTensorTrivial G m).inv (g, f) r


set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq G] in
/-- **Inverse value of `diagonalSuccIsoFree` on a degree-`0` generator.**  The
inverse of the free-side comparison sends `single idx (single 1 1)` to the
degree-`1` standard generator `single (fun _ => 1) 1`.  This is the layer-by-layer
computation through the five nested `Action`/`Rep` isomorphisms making up
`diagonalSuccIsoFree`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree; bar augmentation scalar)
private theorem diagonalSuccIsoFree_inv_hval (idx : Fin 0 → G) :
    (diagonalSuccIsoFree k G 0).inv.hom
        (Finsupp.single idx (MonoidAlgebra.single (1 : G) (1 : k)))
      = MonoidAlgebra.single (fun _ : Fin 1 => (1 : G)) (1 : k) := by
  simp only [diagonalSuccIsoFree, diagonalSuccIsoTensorTrivial, Iso.trans_inv, Iso.symm_inv,
    CategoryTheory.comp_apply]
  -- A single non-terminal `simp` collapses the four identity/coercion isomorphism layers
  -- (both `linearizeOfMulActionIso`, the tensor coercions, and the lax `μ`); the two remaining
  -- diamond-sensitive rewrites are then applied explicitly.
  simp only [Rep.μ_def, Representation.linearizeOfMulActionIso, Representation.Equiv.mk_symm,
    LinearEquiv.refl_symm, mkIso_inv,
    ConcreteCategory.hom_ofHom, Action.tensorObj_V, Functor.mapIso_inv,
    tensor_V, tensor_ρ, Functor.Monoidal.μIso_hom, tensorIso_inv, hom_tensorHom,
    Equiv.coe_toIntertwiningMap, leftRegularTensorTrivialIsoFree_symm_apply_single_single,
    IntertwiningMap.tensor_apply, Representation.Equiv.mk_apply, LinearEquiv.refl_apply]
  -- `erw` on the first step only: `rw`/`simp only`/`dsimp only [LinearEquiv.refl_apply …]` all
  -- fail ("did not find an occurrence" / "no progress") although the pattern prints identically —
  -- the goal left by the `simp only` above is not type-correct at `.implicit` (the carrier
  -- `(Action.ofMulAction G G).V` reaches its `k`-module structure through
  -- `(of (linearize k G (leftRegular G ⊗ trivial G _))).hV1`), an upstream `Action`/`Rep` diamond
  -- (PORT_STANDARD.md rule 5, TechDebt I §10). The second tensor factor is normalised by
  -- Mathlib's rfl-lemma `linearizeTrivialIso_symm_apply`, after which `barAug_mu` is a plain `rw`.
  erw [LinearEquiv.refl_apply (R := k) (M := MonoidAlgebra k (Action.ofMulAction G G).V)]
  rw [Representation.linearizeTrivialIso_symm_apply]
  rw [barAug_mu]
  rw [barAug_linearizeMap]
  rw [mul_one]
  -- Both sides are `single _ 1`; the two index functions `Fin 1 → G` agree definitionally
  -- (`1 • Fin.partialProd idx = fun _ => 1` on the empty `idx`), so `congr` closes the goal.
  congr 1

omit [DecidableEq G] in
/-- **Value of the bar augmentation on a degree-`0` generator.**  The composite
`(diagonalSuccIsoFree k G 0).inv ≫ standardComplex.ε k G` (which is
`(barResolution k G).π.f 0` after the standard-complex identification) sends the
free generator `single idx (single 1 1)` to `1 ∈ k`.  This is the scalar core of
the degree-`0` augmentation identity, isolated as its own obligation because it
is a pure computation about Mathlib's `diagonalSuccIsoFree`/`standardComplex.ε`
navigating the `Action`/`Rep` defeq diamonds. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree; bar case)
theorem aug₀_bar_hval (idx : Fin 0 → G) :
    ((diagonalSuccIsoFree k G 0).inv ≫ standardComplex.ε k G).hom
      (Finsupp.single idx (MonoidAlgebra.single (1 : G) (1 : k))) = (1 : k) := by
  rw [Rep.comp_apply, diagonalSuccIsoFree_inv_hval, standardComplex.ε]
  simp only [ConcreteCategory.hom_ofHom, IntertwiningMap.coe_mk, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply]
  rw [MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, smul_eq_mul, mul_one]

omit [DecidableEq G] in
open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **Bar-case coincidence of the two genuine augmentations.**  For
`P = barResolution k G` the resolution-generic augmentation `aug₀` agrees with
the bar-specific augmentation `aug₀_bar` (item (A)).  Both are maps out of the
degree-`0` opcycles of the (defeq) bar complex; on generators the former is
`F.map ((barResolution k G).π.f 0)` post-composed with the right-unitor
identification, the latter is `(inhomogeneousChainsIso A).inv.f 0 ≫ chainsIso₀ ≫
coinvariantsMk`, and the two coincide because `(barResolution k G).π.f 0` is the
bar augmentation `ε`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree; bar case)
-- Long proof (73 lines), PORT_STANDARD.md rule 7. (1) Is the length necessary? Yes, given the
-- statement: two maps out of the degree-`0` opcycles are equal, so the proof must (a) reduce to
-- generators through `pOpcycles_comp_aug₀'`, (b) evaluate both sides on
-- `single idx (single 1 1)`, and (c) cross the `Coinvariants`/`↑(F.obj _)` diamond twice.
-- (2) A general lemma to extract, or a construction to fix? The scalar core is already extracted:
-- `diagonalSuccIsoFree_inv_hval` and `aug₀_bar_hval` are separate lemmas above, which is what
-- keeps this proof to bookkeeping. The remaining two `change` steps exist because Mathlib's
-- `(coinvariantsTensor k G).obj A |>.map φ` has no `@[simp]` lemma on `Coinvariants.mk (a ⊗ₜ b)`;
-- that is an upstream API gap (the seams of this module are Mathlib-only: `Rep.barResolution`,
-- `groupHomologyIso`, `groupHomologyIsoTor`), not a wrong construction of ours.
-- (3) Suboptimal or circular? Not circular: `aug₀_bar`'s own characterisation
-- (`H0Iso_hom_eq_groupHomologyIso`) is proved independently, and the resolution-independence
-- lemma used downstream is proved from this one, not the other way round.
theorem aug₀_barResolution_eq_aug₀_bar :
    aug₀ A (barResolution k G) = aug₀_bar A := by
  have hpin :
      ((coinvariantsTensor k G).obj A).map ((barResolution k G).π.f 0) ≫
          (coinvTensorTrivialIso A).hom
        = (inhomogeneousChainsIso A).inv.f 0 ≫ (chainsIso₀ A).hom ≫
            (coinvariantsMk k G).app A := by
    have hπ0 : (barResolution k G).π.f 0
        = (diagonalSuccIsoFree k G 0).inv ≫ standardComplex.ε k G := by
      change (barComplex.isoStandardComplex k G).hom.f 0 ≫ (standardComplex.εToSingle₀ k G).f 0
          = (diagonalSuccIsoFree k G 0).inv ≫ standardComplex.ε k G
      rw [standardComplex.εToSingle₀, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
      rfl
    -- Machine-checked reduction: precompose with the free-coinvariants equivalence so the
    -- domain becomes the single-level finsupp `(Fin 0 → G) →₀ A`, then test on generators
    -- `single idx a`.  What remains is the concrete degree-0 augmentation identity on a
    -- generator (both sides equal `Coinvariants.mk a`, since here `g = r = 1`).
    rw [hπ0]
    have hiso : (inhomogeneousChainsIso A).inv.f 0
        = (coinvariantsTensorFreeLEquiv A (Fin 0 → G)).toModuleIso.hom := rfl
    rw [hiso, ← Iso.inv_comp_eq]
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun idx => LinearMap.ext fun a => ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Finsupp.lsingle_apply]
    have hb : (ModuleCat.Hom.hom (A.coinvariantsTensorFreeLEquiv (Fin 0 → G)).toModuleIso.inv)
        (Finsupp.single idx a)
        = Coinvariants.mk _ (a ⊗ₜ Finsupp.single idx (MonoidAlgebra.single (1 : G) (1 : k))) :=
      finsuppToCoinvariantsTensorFree_single idx a
    change (ModuleCat.Hom.hom (coinvTensorTrivialIso A).hom)
        ((ModuleCat.Hom.hom (((coinvariantsTensor k G).obj A).map
            ((diagonalSuccIsoFree k G 0).inv ≫ standardComplex.ε k G)))
          ((ModuleCat.Hom.hom (A.coinvariantsTensorFreeLEquiv (Fin 0 → G)).toModuleIso.inv)
            (Finsupp.single idx a)))
      = (ModuleCat.Hom.hom ((coinvariantsMk k G).app A))
          ((ModuleCat.Hom.hom (chainsIso₀ A).hom) (Finsupp.single idx a))
    rw [hb]
    have hval : ((diagonalSuccIsoFree k G 0).inv ≫ standardComplex.ε k G).hom
        (Finsupp.single idx (MonoidAlgebra.single (1 : G) (1 : k))) = (1 : k) :=
      aug₀_bar_hval idx
    -- The coinvariants-tensor functorial map on the generator is definitionally
    -- `mk (a ⊗ φ.hom b)`; restate the goal in that reduced form (defeq handles the
    -- `Coinvariants`/`↑(F.obj _)` diamond that blocks a bare `rw`).
    change (ModuleCat.Hom.hom (coinvTensorTrivialIso A).hom)
        (Coinvariants.mk (A ⊗ Rep.trivial k G k).ρ
          (a ⊗ₜ ((diagonalSuccIsoFree k G 0).inv ≫ standardComplex.ε k G).hom
            (Finsupp.single idx (MonoidAlgebra.single (1 : G) (1 : k)))))
      = (ModuleCat.Hom.hom ((coinvariantsMk k G).app A))
          ((ModuleCat.Hom.hom (chainsIso₀ A).hom) (Finsupp.single idx a))
    rw [hval]
    simp only [coinvTensorTrivialIso, Functor.mapIso_hom, coinvariantsFunctor_map_hom,
      hom_hom_rightUnitor, coinvariantsMk, chainsIso₀,
      LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom]
    -- `Coinvariants.map _ _ f (mk x) = mk (f x)` holds definitionally; restate in that form
    -- (defeq handles the `Coinvariants`/`↑(F.obj _)` diamond that blocks a bare `rw`).
    change (Coinvariants.mk A.ρ)
        (Representation.TensorProduct.rid k A.ρ (a ⊗ₜ (1 : k)))
      = (Coinvariants.mk A.ρ)
          (Finsupp.uniqueLinearEquiv k (A : Type u) default (Finsupp.single idx a))
    rw [Representation.TensorProduct.rid_apply, one_smul,
      Finsupp.uniqueLinearEquiv_apply, Subsingleton.elim (default : Fin 0 → G) idx,
      Finsupp.single_eq_same]
  have key :
      (barResolution k G).fromLeftDerivedZero' ((coinvariantsTensor k G).obj A) ≫
          (coinvTensorTrivialIso A).hom
        = (barOpcyclesIso₀ A).hom := by
    refine (cancel_epi
      (((barResolution k G).complex.coinvariantsTensorObj A).pOpcycles 0)).1 ?_
    rw [pOpcycles_comp_aug₀',
      show ((barResolution k G).complex.coinvariantsTensorObj A).pOpcycles 0
          = ((barComplex k G).coinvariantsTensorObj A).pOpcycles 0 from rfl,
      pOpcycles_comp_barOpcyclesIso₀_hom]
    exact hpin
  rw [aug₀, aug₀_bar, key]
  rfl

omit [DecidableEq G] in
open scoped Classical in
/-- **Item (B): the degree-`0` bridge to `H0Iso` for an arbitrary resolution.**

For any `P : ProjectiveResolution (Rep.trivial k G k)`, the coinvariants
presentation `(H0Iso A).hom` equals the general homology presentation
`(groupHomologyIso A 0 P).hom` post-composed with the genuine augmentation
`aug₀ A P`.  This is the resolution-generic base-degree lemma: by
resolution-independence (`groupHomologyIso_hom_comp_aug₀_indep`) it reduces to
the bar case (`H0Iso_hom_eq_groupHomologyIso` of item (A)), using the bar-case
coincidence `aug₀_barResolution_eq_aug₀_bar`. -/
-- blueprint.tex profinite-cohom:functor-limit (b)
-- (Shapiro base-degree; H₀-as-coinvariants, any resolution)
theorem H0Iso_hom_eq_aug₀ :
    (H0Iso A).hom = (groupHomologyIso A 0 P).hom ≫ aug₀ A P := by
  rw [groupHomologyIso_hom_comp_aug₀_indep A P (barResolution k G),
    aug₀_barResolution_eq_aug₀_bar, H0Iso_hom_eq_groupHomologyIso]

end GeneralResolution

end ContinuousCohomology

-- The `IsIso (aug₀ A P)` instance below does not mention `[DecidableEq G]` in its type
-- (`aug₀` does not need it), and `instance` auto-includes every in-scope instance binder:
-- `omit [DecidableEq G] in` only anonymises the binder, it does not drop it
-- (`linter.unusedDecidableInType`). So the instance is declared in a fresh namespace block
-- whose `variable` line has no `[DecidableEq G]`, and its proof — which uses the
-- `DecidableEq`-dependent `H0Iso_hom_eq_aug₀` — gets one from `classical`.
namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
  (P : ProjectiveResolution (Rep.trivial k G k))

/-- `aug₀ A P` is an isomorphism: from `H0Iso_hom_eq_aug₀`,
`aug₀ A P = (groupHomologyIso A 0 P).inv ≫ (H0Iso A).hom`, a composite of isos. -/
instance : IsIso (aug₀ A P) := by
  classical
  have h := H0Iso_hom_eq_aug₀ A P
  have : aug₀ A P = (groupHomologyIso A 0 P).inv ≫ (H0Iso A).hom := by
    rw [h, Iso.inv_hom_id_assoc]
  rw [this]; infer_instance

end ContinuousCohomology
