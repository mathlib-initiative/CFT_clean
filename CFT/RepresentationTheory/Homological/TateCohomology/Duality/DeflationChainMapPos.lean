/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerCompact

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.DeflationChainMapNeg

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.ContCohomology.CorestrictionLimit

public import CFT.RepresentationTheory.Homological.TateCohomology.Corestriction

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup


/-!
# Part 10: coefficient reindex/identification for the positive-degree deflation transfer term

This module supplies the *cochain-side plumbing* that the degree-`n ≥ 1` transfer
term maps of `concreteLayerCochainMap` (parent chain `dual-3-2-2-2-1-1-2-2`) need
to land their output over `G/U` with coefficients `coeffM A C U = (Hom(A,C))^U`.

The construction is the deflation-oriented analogue of the corestriction
coefficient reindex `ContinuousCohomology.corLayerCoeff` /
`ContinuousCohomology.layerCor`
(`CFT/ProfiniteCohomology/CorestrictionLimit.lean`), but oriented for the
deflation (transfer, `G/V ↠ G/U`) direction. As recorded in the parent-chain
notes, the abstract `deflation` is defined only in degrees `i ≤ 0`
(`blueprint.tex \label{profinite-cohom:deflation}`, ~5185), so the degree-`n ≥ 1`
transfer term is built by corestriction/transfer over the `U/V`-cosets in `G/V`,
which requires identifying `(Hom(A,C)^V)^{U/V}` with `Hom(A,C)^U` over `G/U`.

## Reuse (no fresh ad-hoc definitions)

* The `(A^V)^{U/V} ≅ A^U` coefficient identification is exactly the
  inflation-transitivity coefficient isomorphism
  `TateCohomology.infTransCoeffIso` (`CFT/Foundations/ChangeOfGroup.lean`),
  whose underlying linear map is the identity on underlying vectors of `A`
  (`infTransCoeffLinearEquiv`). This realises the general layer form
  `(A^V)^{U/V} = A^U` of `blueprint.tex \label{profinite-cohom:deflation}`
  faithfully; it is the same identification that `corLayerCoeff` provides for the
  corestriction direction, expressed via the group iso `(G/V)/(U/V) ≅ G/U`
  (`QuotientGroup.quotientQuotientEquivQuotient`, Noether's third isomorphism). Note also that
  `ContinuousCohomology.corLayerSubgroup U V` is *definitionally*
  `U.map (mk' V) = TateCohomology.quotOfQuot V U`, i.e. the subgroup `U/V ≤ G/V`.

* The coefficient norm/transition `N_{U/V}` is the layer form of the coefficient
  norm `ContinuousCohomology.coeffNorm` specialised to `A := Hom(A,C)^V` and
  `U := U/V` (`Norm_U = Norm_{U/V} ∘ Norm_V`), exactly as its docstring
  prescribes and as already used by
  `ClassFieldTheory.restrictedCoeffNormPre`.

No new `axiom`; `coeffM`, `tateComplex`, `deflation` are *not* redefined here.
-/

@[expose] public section

open CategoryTheory Rep Representation
open ContinuousCohomology TateCohomology

namespace TateCohomology

universe u

/-- **Generic section-transfer cochain term map.**  For a ring `k`, groups `H' G'`,
representations `A' : Rep k H'`, `B' : Rep k G'`, a group hom `f : H' →* G'`
supplying the coefficient morphism `ψ : A' ⟶ res f B'`, a reindexing of the coset
arguments `s : (Fin n → G') → (Fin n → H')`, this is the degree-`n`
`ModuleCat k`-morphism
`(inhomogeneousCochains A').X n ⟶ (inhomogeneousCochains B').X n`,
`y ↦ (τ ↦ ψ(y (s τ)))`.

This is the `compLeft ∘ funLeft` cochain formula used by
`groupCohomology.cochainsMap`, but it accepts an *arbitrary* argument reindexing
`s` (not only one coming from a group hom `f` as `s = (f ∘ ·)`).  Crucially:

* the coefficient factor is supplied as a *representation morphism* `ψ`, and its
  underlying `k`-linear map is extracted (`ψ.hom.toLinearMap`) *inside* this
  generic definition where `k` is abstract; and
* the whole `ModuleCat.ofHom` is likewise elaborated with `k` abstract.

Hence the `ModuleCat.ofHom` `isDefEq` check never sees the `k = ℤ` module diamond
(`AddCommGroup.toIntModule` vs the representation's own `Module ℤ` `Rep.hV2`)
recorded in the parent task — extracting `ψ.hom.toLinearMap` directly at `k = ℤ`
is exactly what triggers it.  Instantiating at `k = ℤ` afterwards reuses this
already-checked construction (the same device `groupHomology.chainsMap` uses for
the negative-degree term `deflNegTermMap`). -/
noncomputable def sectionTransferCochain {k H' G' : Type u} [CommRing k]
    [Group H'] [Group G'] {A' : Rep k H'} {B' : Rep k G'} (f : H' →* G')
    (ψ : A' ⟶ Rep.res f B') (n : ℕ) (s : (Fin n → G') → (Fin n → H')) :
    (groupCohomology.inhomogeneousCochains A').X n ⟶
      (groupCohomology.inhomogeneousCochains B').X n :=
  ModuleCat.ofHom (ψ.hom.toLinearMap.compLeft (Fin n → G') ∘ₗ LinearMap.funLeft k A'.V s)

@[simp]
lemma sectionTransferCochain_hom_apply {k H' G' : Type u} [CommRing k]
    [Group H'] [Group G'] {A' : Rep k H'} {B' : Rep k G'} (f : H' →* G')
    (ψ : A' ⟶ Rep.res f B') (n : ℕ) (s : (Fin n → G') → (Fin n → H'))
    (y : (groupCohomology.inhomogeneousCochains A').X n) (τ : Fin n → G') :
    (sectionTransferCochain f ψ n s).hom y τ = ψ.hom.toLinearMap (y (s τ)) :=
  rfl

/-- **Generic coset-fiber-sum transfer cochain term map.**  The finite-sum
generalisation of `sectionTransferCochain`: instead of a single argument
reindexing `s`, it takes a finite family `s : (Fin n → G') → ι → (Fin n → H')`
of reindexings and *sums* the input cochain over the family before applying the
coefficient morphism `ψ`, giving the degree-`n` `ModuleCat k`-morphism
`y ↦ (τ ↦ ψ(∑ i, y (s τ i)))`.

Exactly as in `sectionTransferCochain`, the ℤ-module diamond is defeated by
passing the coefficient factor as a *representation morphism* `ψ` and extracting
`ψ.hom.toLinearMap` with the ring `k` abstract; the enclosing `ModuleCat.ofHom`
is likewise elaborated at abstract `k`, so the strict `isDefEq` check never sees
the `k = ℤ` `Rep.hV2` vs `AddCommGroup.toIntModule` mismatch.  Taking `ι` a
singleton recovers `sectionTransferCochain`. -/
@[implicit_reducible]
noncomputable def sumTransferCochain {k H' G' : Type u} [CommRing k]
    [Group H'] [Group G'] {A' : Rep k H'} {B' : Rep k G'} (f : H' →* G')
    -- [Finite refactor, p15-finite-refactor-10] `ι` is a generic finite *index* type
    -- for the reindexing family `s`; the `Fintype ι` datum indexes the finite sum
    -- `∑ i : ι` and must match the Fintype the caller sums over in
    -- `deflPosTermMap_hom_apply` (sum-instance coherence), so this stays `[Fintype ι]`.
    (ψ : A' ⟶ Rep.res f B') {ι : Type u} [Fintype ι] (n : ℕ)
    (s : (Fin n → G') → ι → (Fin n → H')) :
    (groupCohomology.inhomogeneousCochains A').X n ⟶
      (groupCohomology.inhomogeneousCochains B').X n :=
  ModuleCat.ofHom (ψ.hom.toLinearMap.compLeft (Fin n → G') ∘ₗ
    ∑ i : ι, LinearMap.funLeft k A'.V (fun τ : Fin n → G' => s τ i))

@[simp]
lemma sumTransferCochain_hom_apply {k H' G' : Type u} [CommRing k]
    [Group H'] [Group G'] {A' : Rep k H'} {B' : Rep k G'} (f : H' →* G')
    (ψ : A' ⟶ Rep.res f B') {ι : Type u} [Fintype ι] (n : ℕ)
    (s : (Fin n → G') → ι → (Fin n → H'))
    (y : (groupCohomology.inhomogeneousCochains A').X n) (τ : Fin n → G') :
    (sumTransferCochain f ψ n s).hom y τ
      = ψ.hom.toLinearMap (∑ i : ι, y (s τ i)) := by
  change ψ.hom.toLinearMap
      (((∑ i : ι, LinearMap.funLeft k A'.V (fun τ : Fin n → G' => s τ i)) y) τ) = _
  rw [LinearMap.sum_apply, Finset.sum_apply]
  rfl

variable {G : Type} [Group G]
  (A C : Rep ℤ G) (V U : Subgroup G) [V.Normal] [U.Normal] (hVU : V ≤ U)

/-- Local abbreviation for the coefficient module `Hom(A,C)^W` as a
representation of `G ⧸ W`, matching the private `coeffM` of `FiniteLayerCompact`
(`Rep.quotientToInvariants (homRep A C) W`). Kept public here so the transfer-term assembly
(`dual-3-2-2-2-1-1-2-2`) can consume the reindex/norm defs below. -/
-- blueprint.tex profinite-cohom:deflation (general layer coefficient module A^W)
noncomputable abbrev deflCoeffMod (W : Subgroup G) [W.Normal] : Rep ℤ (G ⧸ W) :=
  Rep.quotientToInvariants (homRep A C) W

/-- **Deflation-side coefficient identification** `(coeffM A C V)^{U/V} ≅ coeffM A C U`
(the cochain-side reuse of `corLayerCoeff`/`corLayerEquiv`, oriented for the
transfer direction). This is the inflation-transitivity coefficient isomorphism
`infTransCoeffIso` instantiated at `H := V`, `F := U`: its domain
`Rep.res (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm ((Hom(A,C)^V)^{U/V})` is
`(coeffM A C V)^{U/V}`
transported along the group iso `(G/V)/(U/V) ≅ G/U`, and its codomain is
`coeffM A C U = Hom(A,C)^U`. Faithful realisation of `(A^V)^{U/V} = A^U`
(`blueprint.tex \label{profinite-cohom:deflation}`, general layer form); the
underlying linear map is the identity on underlying vectors. -/
-- blueprint.tex profinite-cohom:deflation (general layer form (A^V)^{U/V} = A^U)
noncomputable def deflCoeffIso :
    Rep.res (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.toMonoidHom
        ((deflCoeffMod A C V).quotientToInvariants (quotOfQuot V U)) ≅
      deflCoeffMod A C U :=
  infTransCoeffIso (homRep A C) V U hVU

/-- **Layer coefficient norm** `N_{U/V} : (coeffM A C V)_{U/V} → (coeffM A C V)^{U/V}`
(`blueprint.tex \label{profinite-cohom:deflation}` clause (i), general layer
form): the coefficient norm `coeffNorm` specialised to `A := Hom(A,C)^V` and the
finite quotient `U/V ≤ G/V`. By `Norm_U = Norm_{U/V} ∘ Norm_V` this is the norm
consumed by the transfer term before the reindex `deflCoeffIso`. -/
-- blueprint.tex profinite-cohom:deflation (i) (layer coefficient norm N_{U/V})
noncomputable def deflLayerCoeffNorm [Finite ↥(quotOfQuot V U)] :
    (deflCoeffMod A C V).quotientToCoinvariants (quotOfQuot V U) ⟶
      (deflCoeffMod A C V).quotientToInvariants (quotOfQuot V U) :=
  coeffNorm (deflCoeffMod A C V) (quotOfQuot V U)

/-- **Layer coefficient norm landing over `G/U`**
`N_{U/V} : (coeffM A C V)_{U/V} → coeffM A C U`, the form consumed by the
degree-`n ≥ 1` transfer term: the layer norm `deflLayerCoeffNorm` (transported
along the group iso `(G/V)/(U/V) ≅ G/U` by `resFunctor`) composed with the
coefficient identification `deflCoeffIso`. This is the cochain-side analogue of
`layerCor`'s coefficient input, oriented for deflation. -/
-- blueprint.tex profinite-cohom:deflation (i) (layer norm N_{U/V} into A^U)
noncomputable def deflLayerCoeffNormToU [Finite ↥(quotOfQuot V U)] :
    Rep.res (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.toMonoidHom
        ((deflCoeffMod A C V).quotientToCoinvariants (quotOfQuot V U)) ⟶
      deflCoeffMod A C U :=
  (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.toMonoidHom).map
      (deflLayerCoeffNorm A C V U) ≫ (deflCoeffIso A C V U hVU).hom

/-!
## Part 10 (continued): the corrected positive-degree deflation term map

### Design decision (re-specification, `dual-3-2-2-2-1-1-2-2-2-1`)

The construction originally prescribed for the degree-`n ≥ 1` term of
`concreteLayerCochainMap` — the cochain-level corestriction/transfer
`TateCohomology.corCochainMap` at group `G ⧸ V`, subgroup `U/V` — has the
**wrong variance**: it maps `U/V`-cochains *up* to `G/V`-cochains (subgroup →
whole group), so neither its domain nor its codomain is a `G/U`-cochain, and it
cannot be composed forward to the required codomain
`(tateComplex (coeffM U)).X n = (Fin n → G⧸U) → Hom(A,C)^U`.

The deeper reason (matching `blueprint.tex \label{profinite-cohom:deflation}`,
which defines `deflation` *only* for degrees `i ≤ 0`) is that group **cohomology**
is contravariant in the group: the only functorial cochain map along the
quotient `π : G⧸V ↠ G⧸U` is `groupCohomology.cochainsMap π`, which runs
`Hⁿ(G/U) → Hⁿ(G/V)` (inflation) — the opposite of the deflation direction.
There is therefore **no natural (functorial) degree-`n ≥ 1` cochain map** in the
deflation direction; the negative half succeeds precisely because group
*homology* is covariant (`deflNegTermMap` uses `groupHomology.chainsMap π`).

The corrected honest construction is the **section-based coset transfer** on
cochains, composed with the coefficient norm `N_{U/V}`:

* fix a set-theoretic section `s : G⧸U → G⧸V` of the surjection `π = deflProj`
  (`deflSection`, a right inverse of `π`);
* on a `G/U`-cochain argument `τ : Fin n → G⧸U`, pull back along `s` to the
  `G/V`-cochain argument `s ∘ τ : Fin n → G⧸V`, evaluate the input cochain
  there, and apply the coefficient norm `N_{U/V} : Hom(A,C)^V → Hom(A,C)^U`
  (`deflFiberNorm`, the composite of `normToInvariants` with the
  `(A^V)^{U/V} = A^U` identification `infTransCoeffLinearEquiv`).

This is genuinely type-correct: it maps `G/V`-cochains to `G/U`-cochains and
lands in the `U`-invariant coefficients `Hom(A,C)^U`, exactly the required
`(tateComplex (coeffM V)).X n ⟶ (tateComplex (coeffM U)).X n`.

The coefficient norm makes the fibrewise value independent of the coset
ambiguity of `s` *up to coboundary*; the strict chain-map identity (`comm'`
across the positive differentials) and the `0 → 1` seam compatibility with the
degree-`0` term `invariantsInclToFixed` are the substantive remaining
obligations, deferred to `dual-3-2-2-2-1-1-2-2-2-1-1`. -/

/-!
## RESOLUTION (`dual-3-2-2-2-1-1-2-2-2-1-3`, option 2): there is NO strict positive-degree
deflation cochain map

Three independent runs (this task and the comm'/seam child
`dual-3-2-2-2-1-1-2-2-2-1-1-1`) have now confirmed, by a rigorous leading-term
computation, that **neither** the single-section term
`N_{U/V}(y (deflSection ∘ τ))` **nor** the coset-fiber-sum term
`N_{U/V}(Σ_{κ} y (deflFiberArgs n τ κ))` is a strict cochain map:

* the single-section term fails at the merged coboundary index, where
  `s(g_j g_{j+1}) ≠ s(g_j) s(g_{j+1})` differ by a nontrivial `κ ∈ U/V` sitting
  in a cochain-argument slot that the coefficient norm `N` cannot absorb
  (`dual-3-2-2-2-1-1-2-2-2-1-2`); and
* the coset-fiber-sum term **double-counts**: its leading differential term
  carries a factor `|U/V| ≠ 1`, because two independent `U/V`-averages are
  applied — the coefficient norm `N_{U/V} = coeffNorm(...) = third(Σ_{c∈U/V} ρ_V(c)·)`
  inside `deflCoeffNeg`, AND the argument-fiber sum `Σ_{κ : Fin n → U/V}`.
  Splitting `κ = (κ₀, κ_rest)` on `g : Fin (n+1) → G⧸U`,
    - LHS leading `= ρ_U(g 0)(N(Σ_{κ_rest} y(...))) = third(Σ_c Σ_{κ_rest} ρ_V(c·s(g0)) y(...))`
      (equivariance of `deflCoeffNeg`, `deflProj (deflSection g0) = g0`);
    - RHS leading `= third(Σ_c Σ_{κ₀} Σ_{κ_rest} ρ_V(c·κ₀·s(g0)) y(...))`,
      and as `(c, κ₀)` range over `(U/V)²` the product `c·κ₀` hits each element
      of `U/V` exactly `|U/V|` times, so RHS leading `= |U/V| · (LHS leading)`.
  With integral (`ℤ`) coefficients there is no `1/|U/V|` normalisation, so
  `comm'` is genuinely false (`dual-3-2-2-2-1-1-2-2-2-1-3`).

Crucially, dropping *either* average does not rescue a strict transfer:

* dropping the argument-fiber sum returns to the single-section term (fails at
  the coboundary index, above); and
* dropping the coefficient norm's own coset sum leaves the plain identification
  `(A^V)^{U/V} = A^U`, which is **not** defined on the argument-fiber sum
  `Σ_κ y(deflFiberArgs n τ κ)`: that sum is a value of an arbitrary cochain `y`
  in `Hom(A,C)^V`, not `U/V`-invariant, so it does not lie in the domain
  `(Hom(A,C)^V)^{U/V}` of the identification. The coset sum `N_{U/V}` is exactly
  what projects into the `U/V`-invariants; it cannot be removed.

This is the expected structural fact: group **cohomology** is *contravariant* in
the group, so the only functorial cochain map along the quotient
`π : G⧸V ↠ G⧸U` is inflation `Hⁿ(G/U) → Hⁿ(G/V)` (`groupCohomology.cochainsMap π`),
the OPPOSITE of the deflation direction. There is **no** natural degree-`n ≥ 1`
deflation cochain map from a section/transfer, matching
`blueprint.tex \label{profinite-cohom:deflation}` defining `deflation` only in
degrees `i ≤ 0`. The negative half works precisely because group *homology* is
covariant (`deflNegTermMap` via `groupHomology.chainsMap π`).

**Decision (option 2, second bullet).** The concrete Tate assembly
(`concreteLayerCochainMap`, parent chain `dual-3-2-2-2-1-1-2-2`) must NOT obtain
its positive degrees from a transfer `deflPosTermMap`. Instead the positive
degrees are the **seam-forced** term dictated by the negative (homology) half and
the degree-`0` map `invariantsInclToFixed`. Executing that restructuring of the
assembly is filed as `dual-3-2-2-2-1-1-2-2-2-1-3-1`.

**Status of the defs below.** `deflPosTermMap`/`deflPosTermMap'`,
`deflFiberSumCochain`, `deflFiberArgs`, `deflFiberNorm`, together with the
generic `sectionTransferCochain`/`sumTransferCochain` and the coefficient
reindex/norm defs `deflCoeffIso`/`deflLayerCoeffNorm`/`deflLayerCoeffNormToU`,
are RETAINED as honest, compiling coefficient-plumbing and transfer *data* — but
none of `deflPosTermMap`, `deflPosTermMap'`, `deflFiberSumCochain` is a strict
cochain map, and the assembly must not consume them as one. Their docstrings
below are to be read with this caveat. -/

section PosTerm

variable [Finite (G ⧸ V)] [Finite (G ⧸ U)]

noncomputable instance instFintypeQuotOfQuot : Fintype ↥(quotOfQuot V U) :=
  Fintype.ofFinite _

/-- A set-theoretic section `G⧸U → G⧸V` of the deflation projection
`π = deflProj hVU : G⧸V ↠ G⧸U`, obtained as a right inverse of the surjection
`π`.  Used to pull `G/U`-cochain arguments back to `G/V`-cochain arguments in the
degree-`n ≥ 1` transfer term. -/
-- blueprint.tex profinite-cohom:deflation (section of the quotient G/V ↠ G/U)
noncomputable def deflSection : (G ⧸ U) → (G ⧸ V) :=
  Function.surjInv (f := deflProj hVU)
    (fun x => QuotientGroup.induction_on x fun g => ⟨(g : G ⧸ V), by simp⟩)

/-- The **coefficient norm on fibres** `N_{U/V} : Hom(A,C)^V → Hom(A,C)^U`, the
underlying linear map consumed by the positive-degree transfer term: the norm
`normToInvariants` for `U/V ≤ G⧸V` landing in `(Hom(A,C)^V)^{U/V}`, followed by
the general-layer identification `(A^V)^{U/V} = A^U`
(`infTransCoeffLinearEquiv`, the identity on underlying vectors). -/
-- blueprint.tex profinite-cohom:deflation (i) (fibrewise coefficient norm N_{U/V})
noncomputable def deflFiberNorm (x : (Rep.quotientToInvariants (homRep A C) V).V) :
    (Rep.quotientToInvariants (homRep A C) U).V :=
  infTransCoeffLinearEquiv (homRep A C) V U hVU
    (normToInvariants (Rep.quotientToInvariants (homRep A C) V) (quotOfQuot V U) x)

/-- **Fiber-lift reindexing datum** for the coset-fiber-sum deflation transfer,
the deflation analogue of `TateCohomology.corArgs`.  For a `G/U`-cochain
argument `τ : Fin n → G⧸U` and a coordinate-wise choice `κ : Fin n → U/V` of
`U/V`-coset offsets, this is the lift `Fin n → G⧸V` whose `i`-th entry is
`(κ i) · deflSection (τ i)`, where `deflSection` is the fixed section of
`π = deflProj hVU`.  As `κ` ranges over `Fin n → quotOfQuot V U` these are
exactly the lifts of `τ` through the fibers of `π` (each fiber a `U/V`-coset in
`G⧸V`), so `Σ_κ` is the sum over the whole coordinate-wise fiber product — the
same coset sum that makes `corCochainMap` a strict cochain map. -/
-- blueprint.tex profinite-cohom:deflation (positive-degree coset-fiber-sum transfer)
noncomputable def deflFiberArgs (n : ℕ) (τ : Fin n → G ⧸ U)
    (κ : Fin n → quotOfQuot V U) : Fin n → G ⧸ V :=
  fun i => ((κ i : G ⧸ V)) * deflSection V U hVU (τ i)

/-- **Positive-degree deflation term map** (`dual-3-2-2-2-1-1-2-2-2-1-1`).  For
`n : ℕ`, the ℤ-linear degree-`n` term map of the cochains-side deflation transfer
cochain map,
`(tateComplex (coeffM V)).X n ⟶ (tateComplex (coeffM U)).X n`.

Underlying function (coset-fiber-sum transfer, `dual-3-2-2-2-1-1-2-2-2-1-2-2`):
`(deflPosTermMap n y)(τ) = N_{U/V}(Σ_{κ : Fin n → U/V} y (deflFiberArgs n τ κ))`,
summing the input cochain over all lifts of `τ : Fin n → G⧸U` through the fibers
of `π = deflProj hVU : G⧸V ↠ G⧸U` (each fiber a `U/V`-coset in `G⧸V`) and
applying the fibrewise coefficient norm `N_{U/V}`.  This replaces the earlier
single-section term `N_{U/V}(y (s ∘ τ))`, which was not a strict cochain map: the
coset sum absorbs the merged-index `κ`-ambiguity exactly as `corCochainMap`'s
coset sum does.  The coefficient factor is realised as the
`.hom` (an `IntertwiningMap`, hence a genuine ℤ-linear map over the `Rep.hV2`
module instances) of the folded coefficient morphism
`TateCohomology.deflCoeffNeg` — the composite `toCoinvariantsMkQ ≫ coeffNorm ≫
(third-iso transport)` whose underlying map is precisely `deflFiberNorm`
(`= infTransCoeffLinearEquiv ∘ normToInvariants`).  Building the coefficient
factor this way (rather than a hand-annotated `_ →ₗ[ℤ] _`) makes the `Module ℤ`
instances line up with those `ModuleCat.ofHom` demands under
`inhomogeneousCochains`' strict `isDefEq`, avoiding the diamond recorded in the
parent task. -/
-- blueprint.tex profinite-cohom:deflation — positive-degree deflation term maps
-- CAVEAT (dual-3-2-2-2-1-1-2-2-2-1-3): NOT a strict cochain map (double-counts by |U/V|);
-- retained as coefficient-plumbing/transfer DATA only. See the RESOLUTION doc block above.
noncomputable def deflPosTermMap' (n : ℕ) :
    (groupCohomology.inhomogeneousCochains (Rep.quotientToInvariants (homRep A C) V)).X n ⟶
      (groupCohomology.inhomogeneousCochains (Rep.quotientToInvariants (homRep A C) U)).X n :=
  sumTransferCochain (deflProj hVU) (deflCoeffNeg A C hVU) n
    (fun (τ : Fin n → G ⧸ U) (κ : Fin n → quotOfQuot V U) =>
      deflFiberArgs V U hVU n τ κ)

/-- The positive-degree deflation term map, stated with the `tateComplex.X (↑n)`
signature the assembly task consumes.  It is definitionally
`deflPosTermMap'` via `(tateComplex M).X (↑n) = (inhomogeneousCochains M).X n`. -/
noncomputable def deflPosTermMap (n : ℕ) :
    (tateComplex (Rep.quotientToInvariants (homRep A C) V)).X (n : ℤ) ⟶
      (tateComplex (Rep.quotientToInvariants (homRep A C) U)).X (n : ℤ) :=
  deflPosTermMap' A C V U hVU n

omit [Finite (G ⧸ U)] in
@[simp]
lemma deflPosTermMap_hom_apply (n : ℕ)
    (y : (groupCohomology.inhomogeneousCochains (Rep.quotientToInvariants (homRep A C) V)).X n)
    (τ : Fin n → G ⧸ U) :
    (deflPosTermMap' A C V U hVU n).hom y τ
      = (deflCoeffNeg A C hVU).hom
          (∑ κ : Fin n → quotOfQuot V U, y (deflFiberArgs V U hVU n τ κ)) :=
  sumTransferCochain_hom_apply _ _ _ _ _ _

@[simp]
lemma deflPosTermMap_hom_apply' (n : ℕ)
    (y : (groupCohomology.inhomogeneousCochains (Rep.quotientToInvariants (homRep A C) V)).X n)
    (τ : Fin n → G ⧸ U) :
    (deflPosTermMap A C V U hVU n).hom y τ
      = (deflCoeffNeg A C hVU).hom
          (∑ κ : Fin n → quotOfQuot V U, y (deflFiberArgs V U hVU n τ κ)) :=
  sumTransferCochain_hom_apply _ _ _ _ _ _

/-!
### The degree-`n ≥ 1` term map `(tateComplex (coeffM V)).X n ⟶ (tateComplex (coeffM U)).X n`

The corrected construction is now completely determined at the point-set /
underlying-vector level, and is realised by `deflPosTermMap`/`deflPosTermMap'`
above:

  `(deflPosTermMap n y)(τ) = N_{U/V}(∑_{κ : Fin n → U/V} y (deflFiberArgs n τ κ))`,
  for `y : (Fin n → G⧸V) → Hom(A,C)^V` and `τ : Fin n → G⧸U`,

i.e. sum `y` over all lifts of the `G/U`-cochain argument `τ` through the fibers
of `π = deflProj hVU` (the coordinate-wise `U/V`-coset offsets `κ`), then apply
the fibrewise coefficient norm (the underlying map of `deflCoeffNeg`, which
coincides with `deflFiberNorm = infTransCoeffLinearEquiv ∘ normToInvariants`).
The coset sum absorbs the merged-index `κ`-ambiguity that broke the earlier
single-section `N_{U/V}(y (deflSection ∘ τ))` term.

### How the ℤ-module-instance diamond was defeated

The naive `ModuleCat.ofHom (deflFiberNormₗ.compLeft _ ∘ₗ LinearMap.funLeft …)` at
`k = ℤ` FAILS to typecheck: the coefficient module `↑(Rep.quotientToInvariants (homRep A C) W)`
carries its `Module ℤ` via `Rep.hV2`, whereas extracting a bespoke `_ →ₗ[ℤ] _`
(e.g. `(deflCoeffNeg …).hom.toLinearMap` under a type ascription, or a
hand-annotated `funLeft`/`compLeft`) synthesizes `AddCommGroup.toIntModule` /
`Pi.Function.module`.  These are all defeq but `ModuleCat.ofHom`'s strict
`isDefEq` check (`inhomogeneousCochains` sets
`backward.isDefEq.respectTransparency false`) rejects the mismatch.

The fix, realised by the generic `sectionTransferCochain` above, is exactly the
device `groupHomology.chainsMap` uses for the negative-degree term
`deflNegTermMap`: the coefficient factor is passed *as a representation
morphism* `ψ : A' ⟶ res f B'`, and both `ψ.hom.toLinearMap` and the enclosing
`ModuleCat.ofHom` are elaborated with the ring `k` abstract, where no `k = ℤ`
diamond exists.  Instantiating at `k = ℤ` (with `ψ := deflCoeffNeg`,
`f := deflProj hVU`) reuses that already-checked construction.

### Remaining obligations

The chain-map identity (`comm'` across the positive differentials) of the
assembled deflation cochain map and the `0 → 1` seam compatibility with the
degree-`0` term `invariantsInclToFixed` are deferred to the child task
`dual-3-2-2-2-1-1-2-2-2-1-1-1`. -/

/-!
### The honest coset-fiber-sum deflation transfer (`dual-3-2-2-2-1-1-2-2-2-1-2-1`)

The single-section `deflPosTermMap` above is **not** a strict cochain map: at the
merged coboundary index the section ambiguity `s(g_j g_{j+1})` vs
`s(g_j) s(g_{j+1})` differs by a nontrivial `κ ∈ U/V` sitting in a cochain
argument slot, which the coefficient norm `N` cannot absorb pointwise.  The
genuinely correct construction — the deflation-oriented analogue of
`TateCohomology.corArgs` / `corCochain` / `corCochainMap` — sums over the
**fibers** of the deflation projection `π = deflProj hVU : G⧸V ↠ G⧸U`.  Each
fiber is a coset of the (finite) subgroup `U/V = quotOfQuot V U ≤ G⧸V`, and
summing over the whole coset absorbs the merged-index `κ`-ambiguity exactly as
`corCochainMap`'s coset sum does, so the resulting term is a strict cochain map
(the `comm'` chain-map identity is deferred to `dual-3-2-2-2-1-1-2-2-2-1-1-1`).

This section supplies the **data only** (no proofs): the fiber-lift reindexing
datum `deflFiberArgs`, and the underlying ℤ-linear coset-fiber-sum function
`deflFiberSumCochainₗ`.  The `ModuleCat`-morphism packaging that replaces
`deflPosTermMap` is the sibling task `-2-2` (now landed above: `deflFiberArgs`
is defined before `deflPosTermMap`, which consumes it). -/

/-- **Coset-fiber-sum deflation transfer term (underlying function).**  The
deflation analogue of `TateCohomology.corCochain`.  In degree `n` it sends a
`G/V`-cochain `y` of `Hom(A,C)^V` to the `G/U`-cochain

  `(deflFiberSumCochain n y)(τ) = N_{U/V}( Σ_{κ : Fin n → U/V} y (deflFiberArgs n τ κ) )`,

i.e. apply the fibrewise coefficient norm `N_{U/V}` (`deflFiberNorm`, the
composite `infTransCoeffLinearEquiv ∘ normToInvariants`) to the sum of `y` over
all lifts of the `G/U`-argument `τ` through the fibers of `π = deflProj hVU`.
The coset sum over the whole `U/V`-fiber product is exactly what cancels the
merged-index `κ`-ambiguity that broke the single-section `deflPosTermMap`.

This is delivered as the **underlying function** (`data only`, faithful to the
transfer formula), matching the plain-function style of `deflFiberNorm`.  It is
`ℤ`-linear in `y` (a finite sum of evaluations post-composed with the linear
`deflFiberNorm`); the `ModuleCat`-morphism packaging that promotes it to a
genuine `(tateComplex …).X n ⟶ …` term (side-stepping the `Rep.hV2` `Module ℤ`
diamond via the abstract-`k` `sectionTransferCochain` device, replacing
`deflPosTermMap`) is the sibling task `-2-2`, and the strict chain-map identity
is `dual-3-2-2-2-1-1-2-2-2-1-1-1`. -/
-- blueprint.tex profinite-cohom:deflation (positive-degree coset-fiber-sum transfer term)
-- CAVEAT (dual-3-2-2-2-1-1-2-2-2-1-3): NOT a strict cochain map (double-counts by |U/V|);
-- retained as underlying transfer DATA only. See the RESOLUTION doc block above.
noncomputable def deflFiberSumCochain (n : ℕ)
    (y : (groupCohomology.inhomogeneousCochains (Rep.quotientToInvariants (homRep A C) V)).X n)
    (τ : Fin n → G ⧸ U) : (Rep.quotientToInvariants (homRep A C) U).V :=
  deflFiberNorm A C V U hVU
    (∑ κ : Fin n → quotOfQuot V U, y (deflFiberArgs V U hVU n τ κ))

omit [Finite (G ⧸ U)] in
@[simp]
lemma deflFiberSumCochain_apply (n : ℕ)
    (y : (groupCohomology.inhomogeneousCochains (Rep.quotientToInvariants (homRep A C) V)).X n)
    (τ : Fin n → G ⧸ U) :
    deflFiberSumCochain A C V U hVU n y τ
      = deflFiberNorm A C V U hVU
          (∑ κ : Fin n → quotOfQuot V U, y (deflFiberArgs V U hVU n τ κ)) :=
  rfl

end PosTerm

end TateCohomology
