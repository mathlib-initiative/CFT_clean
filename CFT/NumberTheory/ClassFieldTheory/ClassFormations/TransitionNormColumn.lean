/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormColumns

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms


/-!
# Part 9: the level-pair `Γ = U/V` universal-norm column (crux `hsurj`/`hdiv`-free
infrastructure, Q1)

For a level pair `V ≤ U` of open normal subgroups of a profinite group `G` and a
discrete `G`-module `A : Rep k G`, the finite deck group
`Γ = U/V = U ⧸ (V.subgroupOf U)` acts on the layer `A^V = fixedRep A V` (via the
residual representation `resQuotRep A V U`, whose `Representation.norm` is the
partial norm `N_{U/V} = layerNormTransition h`).  Applying the finite-group
degree-0 Tate short exact sequence of `\label{foundations:tate-def}` to this
action gives the **level-pair degree-0 universal-norm column**

  `0 → N_{U/V}A^V → (A^V)^Γ → Ĥ⁰(Γ, A^V) → 0`,

where `(A^V)^Γ = A^U = Rep.quotientToInvariants A U` (the `Γ`-invariants of the layer `A^V` are
exactly the `U`-fixed points), the left term is the **partial** norm image
`N_{U/V}A^V = transitionNormImage A h = range (layerNormTransition h) ⊆ A^U`, and
the quotient is the finite-group degree-0 Tate group
`Ĥ⁰(Γ, A^V) = A^U / N_{U/V}A^V`.

This is the level-pair `(V ≤ U)`, **partial-norm** analogue of the whole-layer
degree-0 column `normColumnZero A U` (`CFT/ClassFormations/UniversalNormColumns.lean`),
which is indexed by the *full* deck group `G/U` and carries the *full* norm
`N_{G/U}`.  It is the object the firewall-clean crux
`exists_fixedRep_A'_normTransition_eq` (task `…-steering-3-1-2-1`) needs to be
able to *instantiate*: unlike `unSurjColumn_shortExact`
(`CFT/ClassFormations/UNSurjectivityColumn.lean`) it requires **no**
`UNNormImageSurjAt` (`hsurj`) hypothesis and **no** divisibility (`hdiv`); it is
built from `A` and `h : V ≤ U` alone.  The crux goal `z ∈ range (N_{U/V})` is, by
`mem_transitionNormImage`, exactly `z ∈ transitionNormImage A' h`, i.e. the class
`[z] ∈ Ĥ⁰(Γ, (A')^V)` vanishes — the read-off the connecting-map vanishing (Q2,
`…-steering-3-1-2-1-3`) targets.

This module also carries **Q1 piece (b)**: the `Γ = U/V`-equivariant, level-`V`
**left-exact** fragment `(A')^V →ⁱ A^V →ʲ (A'')^V` of the injection/quotient
`i : A' ⟶ A`, `j : A ⟶ A''`, packaged as a `ShortComplex` of the residual
`Γ`-representations `resQuotRepObj _ V U` (whose underlying representation is
`resQuotRep _ V U`).  The coefficient maps are the level-`V` maps
`fixedRepMap _ _ _ V` (`G/V`-morphisms) restricted along `quotInclHom V U` to
`Γ`-morphisms; middle-exactness at `A^V` is read off verbatim from
`fixedRepMap_exact` (firewall-clean, `hdiv`-free), and `i` is a mono.  It is only
LEFT-exact — `j` is NOT level-`V` surjective — so no `.ShortExact` is claimed
here; right-exactness is supplied through the limit engine in Q1 piece (c)
(sibling `…-steering-3-1-2-1-2-3`).

## Main definitions

* `ClassFieldTheory.transitionNormImage A h : Submodule k (fixedRep A U)` — the
  partial norm image `N_{U/V}A^V = range (layerNormTransition h) ⊆ A^U`.
  -- blueprint.tex cf:universal-norms (`N_{U/V}A^V`)
* `ClassFieldTheory.transitionColumnZeroModule A h : ShortComplex (ModuleCat k)`
  — the module-level level-pair degree-0 column
  `0 → N_{U/V}A^V → A^U → Ĥ⁰(Γ, A^V) → 0`, with
  `transitionColumnZeroModule_shortExact`.
  -- blueprint.tex cf:tate-les-lc / foundations:tate-def (degree-0 column, `Γ = U/V`)
* `ClassFieldTheory.transitionColumnZero A h : ShortComplex (Rep k (U ⧸ V.subgroupOf U))`
  — the same column as trivial `Γ`-representations, with
  `transitionColumnZero_shortExact`.

## Scope note (Q1 fragments)

This module supplies **both** the degree-0 and the degree-`(-1)` halves of the Q1
connecting-map object:

* degree-0 (`transitionColumnZero`): the target `Ĥ⁰(Γ, (A')^V)` carrying the
  partial norm `N_{U/V}`, with its defining short exact sequence;
* degree-`(-1)` (`transitionColumnNegOne`, Q1 piece (a)): the column
  `0 → I_Γ A^V → ₙA^V → Ĥ⁻¹(Γ, A^V) → 0` for the residual `Γ = U/V`-action
  `resQuotRep A V U` on the layer `A^V`, obtained by abstracting
  `negOneColumn`'s proof pattern to an arbitrary finite-group representation
  (`repTateNegOneColumn`) and instantiating it at the residual layer.

The remaining Q1 pieces — the `Γ`-equivariant left-exact fragment
`(A')^V → A^V → (A'')^V` (available on underlying modules from `fixedRepMap_exact`,
sibling `…-steering-3-1-2-1-2-1`) and the named connecting map
`δ : Ĥ⁻¹(Γ, (A'')^V) → Ĥ⁰(Γ, (A')^V)` assembled through the compact cofiltered
limit over `{W ≤ V}` (mirroring `layerNormLimitMap_exact` /
`normImageFibre_nonempty`) with its exactness read-off `ker(δ) = image(N_{U/V})`,
sibling `…-steering-3-1-2-1-2-3` — are filed as the other children of Q1.

## Reuse

We reuse the partial norm transition `layerNormTransition`
(`CFT/ClassFormations/UniversalNormLimits.lean`), the tautological module short
exact sequence `subQuotSESModule` / `subQuotSESModule_shortExact` and the exact
trivial-representation functor `Rep.trivialFunctor`
(`CFT/ClassFormations/UniversalNormColumns.lean`).  No new norm machinery is
introduced.  `hdiv`-free and `hsurj`-free by construction.
-/

@[expose] public section

open CategoryTheory Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- The **partial norm image** `N_{U/V}A^V = range (layerNormTransition h)`, a
submodule of the layer `A^U = Rep.quotientToInvariants A U`.  This is the degree-0 finite-group
norm image `N_Γ(A^V)` for the deck group `Γ = U/V` acting on `A^V`; its cokernel
inside `A^U = (A^V)^Γ` is the degree-0 Tate group `Ĥ⁰(Γ, A^V)`. -/
-- blueprint.tex cf:universal-norms (`N_{U/V}A^V` as the deg-0 norm image over `Γ = U/V`)
@[implicit_reducible]
noncomputable def transitionNormImage (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) : Submodule k (Rep.quotientToInvariants A U.toSubgroup) :=
  LinearMap.range (layerNormTransition (A := A) h)

/-- Membership in the partial norm image is exactly the crux's target predicate:
`z ∈ N_{U/V}A^V` iff `z` is a norm transition `N_{U/V} c` from some `c ∈ A^V`. -/
-- blueprint.tex cf:tate-les-lc(i) (`z ∈ N_{U/V}A^V ↔ ∃ c, N_{U/V} c = z`)
theorem mem_transitionNormImage {A : Rep k G} {V U : OpenNormalSubgroup G} (h : V ≤ U)
    {z : Rep.quotientToInvariants A U.toSubgroup} :
    z ∈ transitionNormImage A h ↔
      ∃ c : Rep.quotientToInvariants A V.toSubgroup, layerNormTransition (A := A) h c = z :=
  LinearMap.mem_range

/-- The **module-level level-pair degree-0 universal-norm column**
`0 → N_{U/V}A^V → A^U → Ĥ⁰(Γ, A^V) → 0` for the deck group `Γ = U/V`: the
tautological short complex of the submodule `N_{U/V}A^V ⊆ A^U`. -/
-- blueprint.tex cf:tate-les-lc / foundations:tate-def (degree-0 column, `Γ = U/V`, module level)
noncomputable def transitionColumnZeroModule (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) : ShortComplex (ModuleCat.{u} k) :=
  subQuotSESModule (transitionNormImage A h)

/-- The module-level level-pair degree-0 column is short exact: `N_{U/V}A^V ↪ A^U`
is injective, the quotient `A^U ↠ Ĥ⁰(Γ, A^V)` is surjective, and they are exact in
the middle (`LinearMap.exact_subtype_mkQ`). -/
-- blueprint.tex cf:tate-les-lc / foundations:tate-def (degree-0 column `.ShortExact`)
lemma transitionColumnZeroModule_shortExact (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) : (transitionColumnZeroModule A h).ShortExact :=
  subQuotSESModule_shortExact _

/-- The **level-pair degree-0 universal-norm column** as a short complex of
*trivial* `Γ = U/V`-representations:

  `0 → N_{U/V}A^V → (A^V)^Γ → Ĥ⁰(Γ, A^V) → 0`.

The middle term is `(A^V)^Γ = A^U = Rep.quotientToInvariants A U`; the left term is the partial
norm image `N_{U/V}A^V = transitionNormImage A h`; the quotient is the
finite-group degree-0 Tate group `Ĥ⁰(Γ, A^V) = A^U / N_{U/V}A^V`.  All three carry
the trivial `Γ`-action, so this is `Rep.trivialFunctor` applied to
`transitionColumnZeroModule`. -/
-- blueprint.tex cf:tate-les-lc / foundations:tate-def (degree-0 column, `Γ = U/V`)
noncomputable def transitionColumnZero (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) :
    ShortComplex (Rep k (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)) :=
  (Rep.trivialFunctor k (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)).mapShortComplex.obj
    (transitionColumnZeroModule A h)

/-- The level-pair degree-0 universal-norm column is short exact in `Rep k Γ`: it
is the image under the exact functor `Rep.trivialFunctor` of the tautological
module short exact sequence of `foundations:tate-def` in degree 0. -/
-- blueprint.tex cf:tate-les-lc / foundations:tate-def (degree-0 column `.ShortExact`)
lemma transitionColumnZero_shortExact (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) : (transitionColumnZero A h).ShortExact :=
  (transitionColumnZeroModule_shortExact A h).map_of_exact
    (Rep.trivialFunctor k (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup))

/-- The middle term of the level-pair degree-0 column is the trivial
`Γ`-representation on `(A^V)^Γ = A^U = fixedRep A U`. -/
@[simp] lemma transitionColumnZero_X₂ (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) :
    (transitionColumnZero A h).X₂
      = Rep.trivial k (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)
          (Rep.quotientToInvariants A U.toSubgroup) := rfl

/-! ## Q1 piece (b): the `Γ = U/V`-equivariant level-`V` left-exact fragment
`(A')^V → A^V → (A'')^V`

The level-`V` coefficient maps `fixedRepMap A B f V` are `G/V`-morphisms; the
residual `Γ = U ⧸ V.subgroupOf U`-action on the layer `A^V` is the restriction of
the `G/V`-action along `quotInclHom V U : Γ →* G/V` (this is exactly
`resQuotRep A V U`).  Because restriction along a monoid hom is a functor
(`Rep.resFunctor`), each `G/V`-morphism restricts to a `Γ`-morphism on the SAME
underlying linear map, so the level-`V` fragment upgrades to a fragment of
`Γ`-representations with no new content, and its middle-exactness/mono are read
off from the already-available module statement `fixedRepMap_exact`. -/

-- The residual coefficient functoriality below routes through the profinite-layer
-- coefficient functor `fixedRepMap`, whose composition/naturality API assumes the
-- ambient profinite hypothesis `TotallyDisconnectedSpace G` (as in
-- `CFT/ProfiniteCohomology/TateFunctor.lean`).  Kept in a local section so this
-- profinite hypothesis does not leak into the finite-group Q1 piece (a) below.
section ResidualFragment

variable [TotallyDisconnectedSpace G]

/-- The layer `A^V = Rep.quotientToInvariants A V` bundled as an object of `Rep k Γ` for the
residual deck group `Γ = U ⧸ V.subgroupOf U`: the restriction of the
`G/V`-representation `fixedRep A V` along the inclusion
`quotInclHom V U : Γ ↪ G/V`.  Its underlying representation is `resQuotRep A V U`
(`CFT/ClassFormations/UniversalNormLimits.lean`). -/
-- blueprint.tex cf:tate-les-lc(i) (residual `Γ = U/V`-action on the layer `A^V`)
@[implicit_reducible]
noncomputable def resQuotRepObj (A : Rep k G) (V U : OpenNormalSubgroup G) :
    Rep k (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) :=
  Rep.res (quotInclHom V U) (Rep.quotientToInvariants A V.toSubgroup)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp] lemma resQuotRepObj_ρ (A : Rep k G) (V U : OpenNormalSubgroup G) :
    (resQuotRepObj A V U).ρ = resQuotRep A V U := rfl

/-- The **residual coefficient map**
`resQuotMap A B f V U : resQuotRepObj A V U ⟶ resQuotRepObj B V U` induced by
`f : A ⟶ B`: the level-`V` coefficient map `fixedRepMap A B f V`
(`CFT/ProfiniteCohomology/TateFunctor.lean`, a `G/V`-morphism) restricted along
`quotInclHom V U` to a `Γ = U/V`-morphism.  Its underlying linear map is
`(fixedRepMap A B f V).hom` (`resQuotMap_hom_toLinearMap`). -/
-- blueprint.tex cf:tate-les-lc(i) (`Γ`-equivariant coefficient map on the layer `A^V`)
@[implicit_reducible]
noncomputable def resQuotMap (A B : Rep k G) (f : A ⟶ B) (V U : OpenNormalSubgroup G) :
    resQuotRepObj A V U ⟶ resQuotRepObj B V U :=
  (Rep.resFunctor (quotInclHom V U)).map (fixedRepMap A B f V.toSubgroup)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The residual coefficient map `resQuotMap` has the level-`V` coefficient map
`fixedRepMap A B f V` as its underlying linear map: restriction along
`quotInclHom V U` does not change the underlying map, it only weakens the
equivariance from `G/V` to `Γ = U/V`. -/
@[simp] lemma resQuotMap_hom_toLinearMap (A B : Rep k G) (f : A ⟶ B)
    (V U : OpenNormalSubgroup G) :
    (resQuotMap A B f V U).hom.toLinearMap
      = (fixedRepMap A B f V.toSubgroup).hom.toLinearMap := rfl

/-- The **`Γ = U/V`-equivariant level-`V` left-exact fragment**
`(A')^V →ⁱ A^V →ʲ (A'')^V` of the injection/quotient `i : A' ⟶ A`, `j : A ⟶ A''`,
packaged as a `ShortComplex (Rep k Γ)` of the residual representations
`resQuotRepObj _ V U`.  The two maps are the residual coefficient maps
`resQuotMap _ _ i V U` and `resQuotMap _ _ j V U`; it is a complex because
`i ≫ j = 0` and `fixedRepMap`/`resFunctor` are functorial and additive.

This is only a LEFT-exact fragment (`resQuotFragment_f_mono` +
`resQuotFragment_exact`); it is NOT `.ShortExact`, since `j` is not level-`V`
surjective. -/
-- blueprint.tex cf:tate-les-lc(i) (level-`V` left-exact fragment as `Γ`-reps)
@[implicit_reducible]
noncomputable def resQuotFragment (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0) (V U : OpenNormalSubgroup G) :
    ShortComplex (Rep k (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)) :=
  ShortComplex.mk (resQuotMap A' A i V U) (resQuotMap A A'' j V U) <| by
    have h0 : fixedRepMap A' A i V.toSubgroup ≫ fixedRepMap A A'' j V.toSubgroup = 0 := by
      rw [← fixedRepMap_comp, hij, fixedRepMap_zero]
    exact ((Rep.resFunctor (quotInclHom V U)).map_comp _ _).symm.trans
      ((congrArg _ h0).trans (Functor.map_zero _ _ _))

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The first map `i : (A')^V → A^V` of the level-`V` fragment is a monomorphism
of `Γ`-representations: on underlying modules it is `(fixedRepMap A' A i V).hom`,
which is injective because `i.hom` is (`hmono`) and the fixed-point coefficient
map acts as `i.hom` on the layer (`fixedRepMap_val`). -/
-- blueprint.tex cf:tate-les-lc(i) (`i` a mono on the level-`V` fragment)
lemma resQuotFragment_f_mono (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0) (hmono : Function.Injective i.hom.toLinearMap)
    (V U : OpenNormalSubgroup G) :
    Mono (resQuotFragment A' A A'' i j hij V U).f := by
  rw [Rep.mono_iff_injective]
  change Function.Injective (Rep.Hom.hom (fixedRepMap A' A i V.toSubgroup))
  intro x y hxy
  apply Subtype.ext
  apply hmono
  have hc := congrArg (fun t : Rep.quotientToInvariants A V.toSubgroup => (t : A)) hxy
  rw [fixedRepMap_val, fixedRepMap_val] at hc
  exact hc

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The level-`V` fragment `(A')^V → A^V → (A'')^V` is **exact in the middle** at
`A^V`: `ker(resQuotMap j) = range(resQuotMap i)`.  Exactness of `Γ`-reps is
reflected through the faithful exact forgetful functor to modules, where the
sequence is exactly the firewall-clean, `hdiv`-free module middle-exactness
`fixedRepMap_exact` at level `V`. -/
-- blueprint.tex cf:tate-les-lc(i) (level-`V` middle-exactness as `Γ`-reps)
lemma resQuotFragment_exact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (V U : OpenNormalSubgroup G) :
    (resQuotFragment A' A A'' i j hij V U).Exact := by
  apply Functor.reflects_exact_of_faithful
    (forget₂ (Rep k (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)) (ModuleCat k))
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact fixedRepMap_exact A' A A'' i j hij hexact hmono V

end ResidualFragment

/-! ## The degree-`(-1)` Tate column of a finite-group representation (Q1 piece (a))

The degree-`(-1)` universal-norm column `negOneColumn A U`
(`CFT/ClassFormations/UniversalNormColumns.lean`) is the defining degree-`(-1)`
Tate short exact sequence of `\label{foundations:tate-def}` for the *full* deck
group `G/U` acting on the layer `A^U`.  The Q1 connecting-map object needs the
same degree-`(-1)` column for the *residual* deck group `Γ = U/V` acting on the
layer `A''^V` (via `resQuotRep A'' V U`), NOT the full-group version.  Rather than
copy the construction, we abstract `negOneColumn`'s proof pattern to an arbitrary
finite-group representation `M : Rep k H` (the norm `Representation.norm M.ρ`, its
kernel `ₙM`, the augmentation submodule `I_H M = Representation.Coinvariants.ker`,
and the resulting degree-`(-1)` column `0 → I_H M → ₙM → Ĥ⁻¹(H, M) → 0`), then
instantiate it at `M = Rep.of (resQuotRep A V U)` at the level pair.
-/

section FiniteTateNegOne

variable {H : Type u} [Group H] [Finite H]

-- Route P: the binder is `[Finite H]`; the enumeration `Representation.norm` binds
-- (`[Fintype H]`) is supplied from `Fintype.ofFinite` by a named local instance scoped
-- to this section, rather than a file-level `attribute [local instance]`
-- (PORT_STANDARD.md rule 1).
noncomputable local instance instFintypeTransitionNormColumn : Fintype H :=
  Fintype.ofFinite _

/-- The **norm kernel** `ₙM = ker (N_H)` of a finite-group representation, as a
submodule of the carrier `M`.  For `M = Rep.of (resQuotRep A V U)` this is the
kernel of the partial norm `N_{U/V} = Representation.norm (resQuotRep A V U)`. -/
-- blueprint.tex foundations:tate-def (`ₙM = {}_{N_H}M`, deg `-1` numerator)
@[implicit_reducible]
noncomputable def repNormKer (M : Rep k H) : Submodule k M :=
  LinearMap.ker (Representation.norm M.ρ)

/-- The **augmentation submodule** `I_H M = ⟨σ·x - x⟩ = Representation.Coinvariants.ker`
of a finite-group representation, as a submodule of the carrier `M`. -/
-- blueprint.tex foundations:tate-def (`I_H M`, deg `-1` denominator)
noncomputable def repAugSub (M : Rep k H) : Submodule k M :=
  Representation.Coinvariants.ker M.ρ

/-- The augmentation submodule sits inside the norm kernel: `N_H(σ·x - x) = 0`
(`Representation.norm_self_apply`). -/
-- blueprint.tex foundations:tate-def (`I_H M ⊆ ₙM`)
theorem repAugSub_le_repNormKer (M : Rep k H) : repAugSub M ≤ repNormKer M := by
  rw [repAugSub, repNormKer, Representation.Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨g, a, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Representation.norm_self_apply,
    sub_self]

/-- The norm kernel `ₙM` is invariant under the `H`-action: `N_H(σ·x) = N_H(x)`
(`Representation.norm_self_apply`), so `N_H(σ·x) = 0` whenever `N_H(x) = 0`. -/
-- blueprint.tex foundations:tate-def (`ₙM` is an `H`-submodule)
theorem repNormKer_le_comap (M : Rep k H) (g : H) :
    repNormKer M ≤ (repNormKer M).comap (M.ρ g) := by
  intro x hx
  rw [repNormKer, LinearMap.mem_ker] at hx
  rw [Submodule.mem_comap, repNormKer, LinearMap.mem_ker, Representation.norm_self_apply]
  exact hx

omit [Finite H] in
/-- The augmentation submodule `I_H M` is invariant under the `H`-action:
`σ·(τ·x - x) = (στ·x - x) - (σ·x - x)`, a difference of generators of `I_H M`. -/
-- blueprint.tex foundations:tate-def (`I_H M` is an `H`-submodule)
theorem repAugSub_le_comap (M : Rep k H) (g : H) :
    repAugSub M ≤ (repAugSub M).comap (M.ρ g) := by
  rw [repAugSub, Representation.Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨h, x⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  have hmul : M.ρ g (M.ρ h x) = M.ρ (g * h) x := by
    rw [map_mul]; rfl
  have e : M.ρ g (M.ρ h x - x)
      = (M.ρ (g * h) x - x) - (M.ρ g x - x) := by
    rw [map_sub, hmul]; abel
  rw [e]
  exact sub_mem
    (Representation.Coinvariants.sub_mem_ker (ρ := M.ρ) (g * h) x)
    (Representation.Coinvariants.sub_mem_ker (ρ := M.ρ) g x)

/-- The norm kernel `ₙM` as a subrepresentation of `M`. -/
-- blueprint.tex foundations:tate-def (`ₙM` as an `H`-module)
@[implicit_reducible]
noncomputable def repNormKerRep (M : Rep k H) : Rep k H :=
  Rep.subrepresentation M (repNormKer M) (repNormKer_le_comap M)

/-- The augmentation submodule `I_H M`, viewed inside the norm kernel `ₙM` (via
`repAugSub_le_repNormKer`), as a submodule of `repNormKerRep M`.  Its quotient is
the finite-group degree-`(-1)` Tate group `Ĥ⁻¹(H, M) = ₙM / I_H M`. -/
@[implicit_reducible]
noncomputable def repAugInNormKer (M : Rep k H) : Submodule k (repNormKerRep M) :=
  (repAugSub M).comap (repNormKer M).subtype

/-- The residual `H`-action on `ₙM` preserves `I_H M` (as a submodule of `ₙM`),
because it preserves `I_H M` inside `M` (`repAugSub_le_comap`). -/
theorem repAugInNormKer_le_comap (M : Rep k H) (g : H) :
    repAugInNormKer M ≤ (repAugInNormKer M).comap ((repNormKerRep M).ρ g) := by
  intro x hx
  have hx1 : (x.1 : M) ∈ repAugSub M := hx
  change ((repNormKerRep M).ρ g x).1 ∈ repAugSub M
  have e : ((repNormKerRep M).ρ g x).1 = M.ρ g x.1 := rfl
  rw [e]
  exact repAugSub_le_comap M g hx1

/-- The **degree-`(-1)` Tate column** of a finite-group representation `M : Rep k H`
as a short complex of `H`-representations:

  `0 → I_H M → ₙM → Ĥ⁻¹(H, M) → 0`,

with `f =` inclusion of the augmentation submodule into the norm kernel and
`g =` quotient map onto `Ĥ⁻¹(H, M) = ₙM / I_H M`.  This is the abstraction of
`negOneColumn A U` (keyed to `H = G/U`, `M = A^U`) to an arbitrary finite `H`;
instantiating at `M = Rep.of (resQuotRep A V U)` gives the level-pair `Γ = U/V`
column. -/
-- blueprint.tex foundations:tate-def (deg `-1` defining SES for finite `H`)
@[implicit_reducible]
noncomputable def repTateNegOneColumn (M : Rep k H) : ShortComplex (Rep k H) :=
  ShortComplex.mk
    (Rep.subtype (repNormKerRep M) (repAugInNormKer M) (repAugInNormKer_le_comap M))
    (Rep.mkQ (repNormKerRep M) (repAugInNormKer M) (repAugInNormKer_le_comap M))
    (by
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).2 x.2)

/-- The middle term of the finite-group degree-`(-1)` Tate column is the norm
kernel `ₙM`. -/
@[simp]
theorem repTateNegOneColumn_X₂ (M : Rep k H) :
    (repTateNegOneColumn M).X₂ = repNormKerRep M := rfl

/-- **The finite-group degree-`(-1)` Tate column is short exact.** This is the
defining quotient short exact sequence of `Ĥ⁻¹(H, M) = ₙM / I_H M`
(`\label{foundations:tate-def}` in degree `-1`): the inclusion `I_H M ↪ ₙM` is
injective, the quotient `ₙM ↠ Ĥ⁻¹(H, M)` is surjective, and `range f = ker g`.
Exactness is reflected through the exact faithful forgetful functor to modules,
where the sequence is the standard `LinearMap.exact_subtype_mkQ`. -/
-- blueprint.tex foundations:tate-def (deg `-1` defining SES, `.ShortExact`)
theorem repTateNegOneColumn_shortExact (M : Rep k H) :
    (repTateNegOneColumn M).ShortExact := by
  have hmono : Mono (repTateNegOneColumn M).f := by
    rw [Rep.mono_iff_injective]
    exact Submodule.injective_subtype _
  have hepi : Epi (repTateNegOneColumn M).g := by
    rw [Rep.epi_iff_surjective]
    exact Submodule.mkQ_surjective _
  have hexact : (repTateNegOneColumn M).Exact := by
    apply Functor.reflects_exact_of_faithful (forget₂ (Rep k H) (ModuleCat k))
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact LinearMap.exact_subtype_mkQ (repAugInNormKer M)
  exact { mono_f := hmono, epi_g := hepi, exact := hexact }

end FiniteTateNegOne

/-! ## The level-pair `Γ = U/V` degree-`(-1)` column (Q1 piece (a)) -/

/-- The layer `A^V = Rep.quotientToInvariants A V` equipped with the **residual `Γ = U/V`-action**
`resQuotRep A V U`, as a representation `Rep k Γ`.  Its `Representation.norm` is
the partial norm `N_{U/V} = layerNormTransition h`, so the finite-group Tate
machinery of `repTateNegOneColumn` applies to it at the deck group `Γ`. -/
-- blueprint.tex cf:universal-norms (residual `Γ = U/V`-action on the layer `A^V`)
@[implicit_reducible]
noncomputable def transitionLayerRep (A : Rep k G) (V U : OpenNormalSubgroup G) :
    Rep k (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) :=
  Rep.of (resQuotRep A V U)

/-- The **level-pair degree-`(-1)` universal-norm column** for the residual deck
group `Γ = U/V` acting on the layer `A^V`:

  `0 → I_Γ A^V → ₙA^V → Ĥ⁻¹(Γ, A^V) → 0`,

as a short complex of `Γ = U ⧸ V.subgroupOf U`-representations.  The middle term
`ₙA^V` is the kernel of the partial norm `N_{U/V} = Representation.norm
(resQuotRep A V U)`; the left term `I_Γ A^V` is the augmentation submodule for
the `Γ`-action; the quotient is `Ĥ⁻¹(Γ, A^V) = ₙA^V / I_Γ A^V`.  This is the
`resQuotRep`-analogue of `negOneColumn A U` (keyed instead to the FULL deck group
`G/U` on `A^U`), obtained by instantiating `repTateNegOneColumn` at the residual
layer representation `transitionLayerRep A V U`.  It is the degree-`(-1)` half of
the Q1 connecting-map object (Q1 piece (a), task `…-steering-3-1-2-1-2-2`). -/
-- blueprint.tex foundations:tate-def / cf:tate-les-lc (deg `-1` column, `Γ = U/V`)
noncomputable def transitionColumnNegOne (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) :
    ShortComplex (Rep k (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)) :=
  letI : V ≤ U := h
  repTateNegOneColumn (transitionLayerRep A V U)

/-- The level-pair degree-`(-1)` universal-norm column is short exact in
`Rep k Γ`: it is the defining degree-`(-1)` Tate SES of `foundations:tate-def`
for the residual `Γ = U/V`-action on the layer `A^V`. -/
-- blueprint.tex foundations:tate-def / cf:tate-les-lc (deg `-1` column `.ShortExact`)
lemma transitionColumnNegOne_shortExact (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) : (transitionColumnNegOne A h).ShortExact :=
  repTateNegOneColumn_shortExact _

/-- The middle term of the level-pair degree-`(-1)` column is the norm kernel
`ₙA^V = repNormKerRep (transitionLayerRep A V U)`, the kernel of the partial norm
`N_{U/V}` as a `Γ`-subrepresentation of the layer `A^V`. -/
@[simp] lemma transitionColumnNegOne_X₂ (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) :
    (transitionColumnNegOne A h).X₂ = repNormKerRep (transitionLayerRep A V U) := rfl

end ClassFieldTheory
