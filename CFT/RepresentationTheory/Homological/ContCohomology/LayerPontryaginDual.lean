/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.HMinusTwo

public import CFT.RepresentationTheory.Homological.TateCohomology.Annihilation

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.ContCohomology.Abelianization

public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Reconciling the finite `CharacterModule` dual with `PontryaginDual`

For a **finite** additive abelian group `M` (with the discrete topology) the two
notions of dual used in the blueprint agree:

* `CharacterModule M = M →+ ℚ/ℤ` (Mathlib `CharacterModule`, i.e.
  `M →+ AddCircle (1 : ℚ)`), the algebraic dual used by the finite-level duality
  `TateCohomology.hTwoZDualIsoAbelianization`; and
* `PontryaginDual (Multiplicative M) = (Multiplicative M →ₜ* Circle)` (Mathlib's
  topological Pontryagin dual, continuous characters into `Circle`).

The bridge is the embedding `ℚ/ℤ = AddCircle (1 : ℚ) ↪ ℝ/ℤ = AddCircle (1 : ℝ)`
(induced by `ℚ ↪ ℝ`) followed by `AddCircle.toCircle : AddCircle (1 : ℝ) → Circle`.
On a finite discrete group every character into `Circle` is torsion, so the
embedding induces a **group isomorphism**
`Multiplicative (CharacterModule M) ≃* PontryaginDual (Multiplicative M)`; since
both sides are finite discrete this is automatically a `ContinuousMulEquiv`.

This is the layer-level input to the profinite duality
`foundations:H-2-ab` (see `HMinusTwoAbelianization.lean`): applied at each open
normal layer `U`, with `M = H²(G/U, ℤ)` and the finite-level duality identifying
`CharacterModule M ≅ (G/U)ᵃᵇ`.
-/

@[expose] public section

open CategoryTheory AddCircle
open scoped BigOperators

namespace ContinuousCohomology

/-- The embedding `ℚ/ℤ = AddCircle (1 : ℚ) ↪ ℝ/ℤ = AddCircle (1 : ℝ)` induced by
the field embedding `ℚ ↪ ℝ` (`Rat.castHom ℝ`), which carries the integer lattice
into the integer lattice. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), ℚ/ℤ ↪ ℝ/ℤ coefficient bridge
noncomputable def ratCircleToRealCircle : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ)) (AddSubgroup.zmultiples (1 : ℝ))
    (Rat.castHom ℝ).toAddMonoidHom (by
      rintro _ ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      simp)

theorem ratCircleToRealCircle_injective : Function.Injective ratCircleToRealCircle := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | _ q =>
    -- `ratCircleToRealCircle ⟦q⟧ = ⟦(q : ℝ)⟧`; being `0` means `(q : ℝ) ∈ ℤ • 1`.
    rw [ratCircleToRealCircle, QuotientAddGroup.map_mk] at hx
    rw [QuotientAddGroup.eq_zero_iff] at hx ⊢
    obtain ⟨n, hn⟩ := hx
    refine ⟨n, ?_⟩
    have : ((n • (1 : ℚ) : ℚ) : ℝ) = ((q : ℚ) : ℝ) := by
      push_cast at hn ⊢
      simpa using hn
    exact_mod_cast (Rat.cast_injective this)

/-- The additive-to-multiplicative character `ℚ/ℤ → Circle` obtained by composing
`ratCircleToRealCircle` with `AddCircle.toCircle`, bundled as a monoid hom on
`Multiplicative (ℚ/ℤ)`. It is injective. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), ℚ/ℤ ↪ Circle
noncomputable def qCircleHom : Multiplicative (AddCircle (1 : ℚ)) →* Circle where
  toFun x := AddCircle.toCircle (ratCircleToRealCircle x.toAdd)
  map_one' := by
    change AddCircle.toCircle (ratCircleToRealCircle (0 : AddCircle (1 : ℚ))) = 1
    rw [map_zero, toCircle_zero]
  map_mul' a b := by
    change AddCircle.toCircle (ratCircleToRealCircle (a.toAdd + b.toAdd)) = _
    rw [map_add, toCircle_add]

/-- Unfolding API for `qCircleHom`: its value is `toCircle ∘ ratCircleToRealCircle` on the
additive point. Consumers rewrite with this instead of unfolding the bundled hom. -/
theorem qCircleHom_apply (x : Multiplicative (AddCircle (1 : ℚ))) :
    qCircleHom x = AddCircle.toCircle (ratCircleToRealCircle x.toAdd) :=
  rfl

theorem qCircleHom_injective : Function.Injective qCircleHom :=
  (AddCircle.injective_toCircle (by norm_num)).comp
    (ratCircleToRealCircle_injective.comp Multiplicative.toAdd.injective)

variable (M : Type) [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]

/-- `CharacterModule M` reinterpreted as `M →+ ℚ/ℤ` (definitional unfolding). -/
@[reducible] def charHom (f : CharacterModule M) : M →+ AddCircle (1 : ℚ) := f

/-- Postcomposition with `qCircleHom` turning an algebraic character
`f : CharacterModule M = M →+ ℚ/ℤ` into a continuous character
`Multiplicative M →ₜ* Circle`. -/
noncomputable def characterModuleToPontryaginDualHom :
    Multiplicative (CharacterModule M) →* PontryaginDual (Multiplicative M) where
  toFun f :=
    { toMonoidHom := qCircleHom.comp
        (AddMonoidHom.toMultiplicative (charHom (M := M) f.toAdd))
      continuous_toFun := continuous_of_discreteTopology }
  map_one' := by
    apply ContinuousMonoidHom.ext
    intro x
    exact map_one qCircleHom
  map_mul' a b := by
    apply ContinuousMonoidHom.ext
    intro x
    exact map_mul qCircleHom _ _

-- Transparent wrapper (`MonoidHom` literal: postcomposition of a character with
-- `qCircleHom`, bundled with `continuous_of_discreteTopology`).
attribute [implicit_reducible] characterModuleToPontryaginDualHom

omit [Finite M] in
theorem characterModuleToPontryaginDualHom_injective :
    Function.Injective (characterModuleToPontryaginDualHom M) := by
  intro a b hab
  -- Equality of continuous characters gives equality of the underlying `ℚ/ℤ`-valued homs.
  apply Multiplicative.toAdd.injective
  ext m
  have h := DFunLike.congr_fun hab (Multiplicative.ofAdd m)
  exact qCircleHom_injective h

/-- `PontryaginDual (Multiplicative M)` is in bijection with the circle-valued
additive characters `AddChar M Circle` (continuity is automatic on the discrete
group `Multiplicative M`). -/
noncomputable def pontryaginDualEquivAddChar :
    PontryaginDual (Multiplicative M) ≃ AddChar M Circle where
  toFun χ := AddChar.toMonoidHomEquiv.symm χ.toMonoidHom
  invFun ψ :=
    { toMonoidHom := AddChar.toMonoidHomEquiv ψ
      continuous_toFun := continuous_of_discreteTopology }
  left_inv χ := by
    apply ContinuousMonoidHom.ext
    intro x
    rfl
  right_inv ψ := by
    ext x
    rfl

theorem card_pontryaginDual :
    Nat.card (PontryaginDual (Multiplicative M)) = Nat.card M := by
  classical
  rw [Nat.card_congr (pontryaginDualEquivAddChar M)]
  rw [Nat.card_congr (AddChar.circleEquivComplex (α := M)).toEquiv]
  have := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact AddChar.card_eq

/-- **Layer-level reconciliation.** For a finite discrete abelian group `M`, the
algebraic character module `CharacterModule M = M →+ ℚ/ℤ` (viewed
multiplicatively) is isomorphic, as a group, to the topological Pontryagin dual
`PontryaginDual (Multiplicative M)`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), CharacterModule ≃ PontryaginDual
noncomputable def characterModulePontryaginDualEquiv :
    Multiplicative (CharacterModule M) ≃* PontryaginDual (Multiplicative M) := by
  classical
  haveI := Fintype.ofFinite M
  haveI : Finite (CharacterModule M) :=
    Nat.finite_of_card_ne_zero (by
      rw [TateCohomology.card_characterModule]; exact Nat.card_pos.ne')
  haveI := Fintype.ofFinite (Multiplicative (CharacterModule M))
  haveI := Fintype.ofFinite (PontryaginDual (Multiplicative M))
  refine MulEquiv.ofBijective (characterModuleToPontryaginDualHom M) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨characterModuleToPontryaginDualHom_injective M, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  rw [card_pontryaginDual]
  change Nat.card (CharacterModule M) = Nat.card M
  exact TateCohomology.card_characterModule M

/-- Bundle an additive-group hom `g : M →+ N` of finite discrete abelian groups as
a continuous monoid hom `Multiplicative M →ₜ* Multiplicative N` (continuity is
automatic on discrete groups). This is the map used to dualize via
`PontryaginDual.map`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), multiplicative continuous hom bundling
noncomputable def multiplicativeCtsHom {M N : Type} [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [AddCommGroup N] [TopologicalSpace N]
    (g : M →+ N) : ContinuousMonoidHom (Multiplicative M) (Multiplicative N) where
  toMonoidHom := AddMonoidHom.toMultiplicative g
  continuous_toFun := continuous_of_discreteTopology

-- Transparent wrapper (`ContinuousMonoidHom` literal over `AddMonoidHom.toMultiplicative`).
attribute [implicit_reducible] multiplicativeCtsHom

/-- **Naturality of the layer reconciliation hom under dualization.** For a hom
`g : M →+ N` of finite discrete abelian groups and a character `c : CharacterModule N`,
precomposition on `CharacterModule` (`c ↦ c.comp g`) is intertwined by
`characterModuleToPontryaginDualHom` with `PontryaginDual.map` of the bundled
continuous hom `Multiplicative g`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), hom-level naturality
theorem characterModuleToPontryaginDualHom_naturality
    {M N : Type} [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    [AddCommGroup N] [Finite N] [TopologicalSpace N] [DiscreteTopology N]
    (g : M →+ N) (c : CharacterModule N) :
    characterModuleToPontryaginDualHom M (Multiplicative.ofAdd (c.comp g))
      = PontryaginDual.map (multiplicativeCtsHom g)
          (characterModuleToPontryaginDualHom N (Multiplicative.ofAdd c)) := by
  apply ContinuousMonoidHom.ext
  intro _y
  rfl

/-- The reconciliation equiv agrees with the underlying hom (it is built via
`MulEquiv.ofBijective` of `characterModuleToPontryaginDualHom`). -/
theorem characterModulePontryaginDualEquiv_apply
    (x : Multiplicative (CharacterModule M)) :
    characterModulePontryaginDualEquiv M x = characterModuleToPontryaginDualHom M x := by
  rfl

/-- **Naturality of `characterModulePontryaginDualEquiv` under dualization.** For
`g : M →+ N` of finite discrete abelian groups and `c : CharacterModule N`, the
bridge intertwines precomposition on `CharacterModule` with `PontryaginDual.map`
of `Multiplicative g`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), equiv-level naturality
theorem characterModulePontryaginDualEquiv_naturality
    {M N : Type} [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    [AddCommGroup N] [Finite N] [TopologicalSpace N] [DiscreteTopology N]
    (g : M →+ N) (c : CharacterModule N) :
    characterModulePontryaginDualEquiv M (Multiplicative.ofAdd (c.comp g))
      = PontryaginDual.map (multiplicativeCtsHom g)
          (characterModulePontryaginDualEquiv N (Multiplicative.ofAdd c)) := by
  rw [characterModulePontryaginDualEquiv_apply, characterModulePontryaginDualEquiv_apply]
  exact characterModuleToPontryaginDualHom_naturality g c

/-- **`_symm` naturality**, in the form consumed by
`layerPontryaginDualEquiv`: dualizing a character `χ : PontryaginDual (Multiplicative N)`
by `PontryaginDual.map (Multiplicative g)` back through the `.symm` bridge equals
precomposing the corresponding algebraic character with `g`. Note the
contravariance: for `g : M →+ N`, `PontryaginDual.map (Multiplicative g)` sends
`PontryaginDual (Multiplicative N) → PontryaginDual (Multiplicative M)`, and on
the `CharacterModule` side it is precomposition `c ↦ c.comp g : CharacterModule N →
CharacterModule M`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), symm-level naturality (layer factor)
theorem characterModulePontryaginDualEquiv_symm_naturality
    {M N : Type} [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    [AddCommGroup N] [Finite N] [TopologicalSpace N] [DiscreteTopology N]
    (g : M →+ N) (χ : PontryaginDual (Multiplicative N)) :
    (characterModulePontryaginDualEquiv M).symm
        (PontryaginDual.map (multiplicativeCtsHom g) χ)
      = Multiplicative.ofAdd
          (((characterModulePontryaginDualEquiv N).symm χ).toAdd.comp g) := by
  set c : CharacterModule N := ((characterModulePontryaginDualEquiv N).symm χ).toAdd with hc
  have hχ : χ = characterModulePontryaginDualEquiv N (Multiplicative.ofAdd c) :=
    (MulEquiv.apply_symm_apply (characterModulePontryaginDualEquiv N) χ).symm
  conv_lhs => rw [hχ]
  rw [← characterModulePontryaginDualEquiv_naturality g c, MulEquiv.symm_apply_apply]
  rfl

/-- The reconciliation as a **topological** group isomorphism: both sides are
finite discrete, so the group isomorphism is a `ContinuousMulEquiv`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), ContinuousMulEquiv version
noncomputable def characterModulePontryaginDualContinuousEquiv :
    letI : TopologicalSpace (Multiplicative (CharacterModule M)) := ⊥
    ContinuousMulEquiv (Multiplicative (CharacterModule M))
      (PontryaginDual (Multiplicative M)) :=
  letI : TopologicalSpace (Multiplicative (CharacterModule M)) := ⊥
  haveI : DiscreteTopology (Multiplicative (CharacterModule M)) := ⟨rfl⟩
  { (characterModulePontryaginDualEquiv M) with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

/-! ### Assembling the layer-level topological Pontryagin duality -/

section Layer

open CategoryTheory

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] (U : OpenNormalSubgroup G)

/-- **Coefficient identification at a layer** (`rem:finrec-inflation-lean`, profinite
form). The fixed-point representation `ℤ^U` of the finite quotient `G ⧸ U` is the
trivial representation `ℤ`: the `U`-invariants of the trivial `G`-module `ℤ` are
all of `ℤ` and the induced `G ⧸ U`-action is trivial. This is the `Fintype`-free
re-proof of `ClassFieldTheory.zrepQuotInvIso` (whose proof body uses no
finiteness), needed here because `G` is profinite/infinite. -/
-- blueprint.tex foundations:H-2-ab (profinite remark), (ℤ)^U = ℤ at each layer
-- `@[implicit_reducible]`: transparent wrapper, `Rep.mkIso` of a composite of known linear equivs.
@[implicit_reducible]
noncomputable def layerRepIso :
    Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) U.toSubgroup
      ≅ Rep.trivial ℤ (G ⧸ U.toSubgroup) ℤ :=
  haveI : Representation.IsTrivial
      ((Rep.trivial ℤ G ℤ).ρ.comp U.toSubgroup.subtype) := ⟨fun g => by ext; simp⟩
  Rep.mkIso <| Representation.Equiv.mk
    ((LinearEquiv.ofEq _ _
        (Representation.invariants_eq_top
          ((Rep.trivial ℤ G ℤ).ρ.comp U.toSubgroup.subtype))).trans Submodule.topEquiv)
    (fun g => by refine QuotientGroup.induction_on g fun a => ?_; ext x; rfl)

/-- The finite quotient `G ⧸ U`, packaged with the `Fintype`/`DecidableEq`
instances (obtained from `Finite (G ⧸ U)` for an open normal subgroup of a
compact group). -/
noncomputable instance instFiniteQuotientOpenNormalSubgroup :
    Finite (G ⧸ U.toSubgroup) :=
  Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen'

omit [TotallyDisconnectedSpace G] in
/-- Finiteness of the trivial-quotient layer `H²(G ⧸ U, ℤ)` (finite group,
f.g. coefficients): `Ĥ²(G ⧸ U, ℤ)` is finite by `TateCohomology.finite_tateCohomology`
and `Ĥ² ≅ H²` (`tateCohomologyIsoGroupCohomology`). -/
theorem finite_hTwoTrivialLayer :
    Finite (groupCohomology (Rep.trivial ℤ (G ⧸ U.toSubgroup) ℤ) 2) := by
  classical
  let := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have : Finite (tateCohomology (Rep.trivial ℤ (G ⧸ U.toSubgroup) ℤ) 2) :=
    TateCohomology.finite_tateCohomology (Rep.trivial ℤ (G ⧸ U.toSubgroup) ℤ) 2
  exact Finite.of_equiv _
    (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.trivial ℤ (G ⧸ U.toSubgroup) ℤ) 2).toLinearEquiv.toEquiv

/-- The cohomology isomorphism `H²(ℤ^U) ≅ H²(G ⧸ U, ℤ)` induced by the coefficient
identification `layerRepIso`, as a `ℤ`-linear equivalence. -/
-- `@[implicit_reducible]`: transparent wrapper, `(functor.mapIso _).toLinearEquiv`.
@[implicit_reducible]
noncomputable def layerCohIso :
    (groupCohomology (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) U.toSubgroup) 2 : Type) ≃ₗ[ℤ]
      groupCohomology (Rep.trivial ℤ (G ⧸ U.toSubgroup) ℤ) 2 :=
  ((groupCohomology.functor ℤ (G ⧸ U.toSubgroup) 2).mapIso (layerRepIso G U)).toLinearEquiv

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- API for `layerCohIso`: it applies the cohomology map of the coefficient
identification `layerRepIso G U`. This is the intended unfolding point of the
wrapper (consumers rewrite with it instead of unfolding `Iso.toLinearEquiv`). -/
theorem layerCohIso_apply
    (x : (groupCohomology (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) U.toSubgroup) 2 :
      Type)) :
    layerCohIso G U x =
      groupCohomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (layerRepIso G U).hom 2 x :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- Finiteness of the finite-layer `H²(ℤ^U)` itself, transported from
`finite_hTwoTrivialLayer` along `layerCohIso`. -/
theorem finite_hTwoLayer :
    Finite (groupCohomology (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) U.toSubgroup) 2) := by
  have := finite_hTwoTrivialLayer G U
  exact Finite.of_equiv _ (layerCohIso G U).symm.toEquiv

/-- **Factor 1 of the layer duality (finite-level clause).** The finite-level
duality `TateCohomology.hTwoZDualIsoAbelianization (G ⧸ U)` repackaged as a bare
`AddEquiv` (avoiding the `Module ℤ` diamond on `CharacterModule` that
`.toLinearEquiv` would trip over). -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), finite-level duality factor
-- `@[implicit_reducible]`: transparent wrapper, the `Iso` `hTwoZDualIsoAbelianization (G ⧸ U)`
-- relabelled as an `AddEquiv` (fields are its `hom`/`inv` and their inverse laws).
@[implicit_reducible]
noncomputable def layerDualAddEquiv :
    CharacterModule (groupCohomology (Rep.trivial ℤ (G ⧸ U.toSubgroup) ℤ) 2) ≃+
      Additive (Group.Abelianization (G ⧸ U.toSubgroup)) :=
  haveI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  let f2 := TateCohomology.hTwoZDualIsoAbelianization (G ⧸ U.toSubgroup)
  { toFun := f2.hom
    invFun := f2.inv
    left_inv := ModuleCat.inv_hom_apply f2
    right_inv := ModuleCat.hom_inv_apply f2
    map_add' := map_add _ }

/-- The coefficient identification `layerCohIso` as a bare additive equivalence
(the `eAdd` factor of the old `let`-chain), used to build `layerCongrAdd`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), coefficient identification (additive)
-- `@[implicit_reducible]`: transparent wrapper, `(layerCohIso G U).toAddEquiv`.
@[implicit_reducible]
noncomputable def layerCohAddEquiv :
    ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)) ≃+
      groupCohomology (Rep.trivial ℤ (G ⧸ U.toSubgroup) ℤ) 2 :=
  (layerCohIso G U).toAddEquiv

/-- **Factor 2 of the layer duality (coefficient identification clause).** The
coefficient identification as a purely additive congruence of character modules
(precomposition with `layerCohAddEquiv`), staying out of
`CharacterModule.instModule` to dodge the `Module ℤ` diamond. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), CharacterModule congruence factor
-- `@[implicit_reducible]`: transparent wrapper, the `CharacterModule` congruence along
-- `layerCohAddEquiv G U` (both maps are precompositions, the fields only their inverse laws).
@[implicit_reducible]
noncomputable def layerCongrAdd :
    CharacterModule ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)) ≃+
      CharacterModule (groupCohomology (Rep.trivial ℤ (G ⧸ U.toSubgroup) ℤ) 2) :=
  { toFun := fun c => c.comp (layerCohAddEquiv G U).symm.toAddMonoidHom
    invFun := fun c => c.comp (layerCohAddEquiv G U).toAddMonoidHom
    left_inv := fun c => by ext x; exact congrArg c ((layerCohAddEquiv G U).symm_apply_apply x)
    right_inv := fun c => by ext x; exact congrArg c ((layerCohAddEquiv G U).apply_symm_apply x)
    map_add' := fun a b => by ext x; rfl }

/-- **The layer duality as a bare `MulEquiv`**, assembled from the four factors:
the reconciliation `characterModulePontryaginDualEquiv` (inverse), the coefficient
congruence `layerCongrAdd`, the finite-level duality `layerDualAddEquiv`, and
`MulEquiv.multiplicativeAdditive`. This is the underlying-`MulEquiv` content of
`layerPontryaginDualEquiv`, exposed as a top-level (hence `rfl`-transparent)
definition so downstream naturality proofs can reduce its application through the
factors (see `layerPontryaginDualMulEquiv_apply`). -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), layer duality (MulEquiv)
noncomputable def layerPontryaginDualMulEquiv :
    letI : TopologicalSpace
        ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)) := ⊥
    PontryaginDual
      (Multiplicative ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U))) ≃*
      Group.Abelianization (G ⧸ U.toSubgroup) :=
  haveI : Finite ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)) :=
    finite_hTwoLayer G U
  letI : TopologicalSpace
      ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)) := ⊥
  haveI : DiscreteTopology
      ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)) := ⟨rfl⟩
  (characterModulePontryaginDualEquiv
      ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U))).symm.trans <|
  ((layerCongrAdd G U).toMultiplicative).trans <|
  ((layerDualAddEquiv G U).toMultiplicative).trans
    (MulEquiv.multiplicativeAdditive (Group.Abelianization (G ⧸ U.toSubgroup)))

/-- **Layer-level topological Pontryagin duality** (`foundations:H-2-ab`, profinite
remark, per open-normal layer `U`). For a profinite group `G` and an open normal
subgroup `U`, the topological Pontryagin dual of the finite discrete layer
`H²(G ⧸ U, ℤ)` (as it appears in `finiteLayerSystem (Rep.trivial ℤ G ℤ) 2`) is
topologically isomorphic to the abelianization `(G/U)ᵃᵇ = Group.Abelianization (G ⧸ U)`
(the value of `abelianizedFiniteQuotientFunctor` at `U`).

Both groups are finite discrete, so the group isomorphism
`layerPontryaginDualMulEquiv` (assembled from `characterModulePontryaginDualEquiv`,
the finite-level duality `layerDualAddEquiv`, and the coefficient identification
`layerCongrAdd`) is automatically a `ContinuousMulEquiv`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), layer clause
-- `@[implicit_reducible]`: transparent wrapper, `layerPontryaginDualMulEquiv G U` with the two
-- (discrete-topology) continuity fields.
@[implicit_reducible]
noncomputable def layerPontryaginDualEquiv :
    letI : TopologicalSpace
        ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)) := ⊥
    letI : TopologicalSpace (Group.Abelianization (G ⧸ U.toSubgroup)) := ⊥
    ContinuousMulEquiv
      (PontryaginDual
        (Multiplicative ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U))))
      (Group.Abelianization (G ⧸ U.toSubgroup)) :=
  haveI : Finite ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)) :=
    finite_hTwoLayer G U
  letI : TopologicalSpace
      ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)) := ⊥
  haveI : DiscreteTopology
      ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)) := ⟨rfl⟩
  haveI : CompactSpace
      ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)) := Finite.compactSpace
  letI : TopologicalSpace (Group.Abelianization (G ⧸ U.toSubgroup)) := ⊥
  haveI : DiscreteTopology (Group.Abelianization (G ⧸ U.toSubgroup)) := ⟨rfl⟩
  { layerPontryaginDualMulEquiv G U with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

omit [TotallyDisconnectedSpace G] in
/-- The underlying `MulEquiv` of `layerPontryaginDualEquiv` is definitionally the
factor chain `layerPontryaginDualMulEquiv`. -/
@[simp] theorem layerPontryaginDualEquiv_toMulEquiv :
    letI : TopologicalSpace
        ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)) := ⊥
    letI : TopologicalSpace (Group.Abelianization (G ⧸ U.toSubgroup)) := ⊥
    (layerPontryaginDualEquiv G U).toMulEquiv = layerPontryaginDualMulEquiv G U :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Computation lemma for the layer duality.** The applied equivalence
`layerPontryaginDualMulEquiv G U χ` unwinds, through its four factors, as
`MulEquiv.multiplicativeAdditive ∘ layerDualAddEquiv.toMultiplicative ∘
layerCongrAdd.toMultiplicative ∘ (characterModulePontryaginDualEquiv …).symm`.
Provable by `rfl` because the factors are now top-level definitions; this makes the
applied equiv transparent for the naturality proof `foundations-14-3-4-3-1-2`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), layer duality apply lemma
@[simp] theorem layerPontryaginDualMulEquiv_apply
    (χ : letI : TopologicalSpace
          ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)) := ⊥
      PontryaginDual
        (Multiplicative ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)))) :
    layerPontryaginDualMulEquiv G U χ =
      haveI : Finite ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)) :=
        finite_hTwoLayer G U
      letI : TopologicalSpace
          ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)) := ⊥
      haveI : DiscreteTopology
          ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)) := ⟨rfl⟩
      MulEquiv.multiplicativeAdditive (Group.Abelianization (G ⧸ U.toSubgroup))
        ((layerDualAddEquiv G U).toMultiplicative
          ((layerCongrAdd G U).toMultiplicative
            ((characterModulePontryaginDualEquiv
              ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U))).symm χ))) :=
  rfl

end Layer

end ContinuousCohomology
