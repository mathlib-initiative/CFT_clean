/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Corestriction


/-!
# Foundations: the transfer norm `N` on Hom-modules (corestriction, ingredient (b))

This module builds the **coefficient-changing transfer norm** on Hom-modules that
supplies the `res A → A` half of the resolution-level corestriction, ingredient
(b) of the corrected route-B substrate for the transversal-independence homotopy
(blueprint.tex `\label{foundations:cor}`, remark: independence of the choice of
coset representatives).

For a `G`-representation `A`, an open (finite-index) subgroup `H ⊆ G`, a
`G`-representation `P` (a term of the bar resolution in the intended use), and a
right-coset section `rep : Quotient (rightRel H) → G`, the transfer norm sends an
`H`-linear map `f : res P ⟶ res A` to the `G`-linear map
`corHomNorm f = Σ_{q ∈ H\G} A.ρ (rep q)⁻¹ ∘ f ∘ P.ρ (rep q) : P ⟶ A`.

The key point (as flagged in the recon on `foundations-9-1-4-3-1-2-1-1`) is that
the coset sum uses the **`G`-action** `A.ρ (rep q)` with `rep q ∈ G` (not `H`):
this is a transfer/NORM over `G/H`, not a pullback along a `Rep`-morphism, and it
is exactly what changes coefficients from the restricted representation `res A`
(over `H`) to `A` (over `G`). It is the resolution/Hom-level lift of the
degree-0 `corNorm` / `corNormRaw` of `CFT/Foundations/Corestriction.lean`.

## Main definition

* `corHomNorm A H rep hrep P : (res P ⟶ res A) →ₗ[k] (P ⟶ A)` — the transfer norm,
  a `k`-linear map on Hom-modules. Its `G`-equivariance (that the coset sum lands
  in `k[G]`-linear maps `P ⟶ A`, not merely `k`-linear ones) is the content of
  `corHomNormLin_intertwine`, the Hom-level analogue of
  `corNormRaw_mem_invariants`.

The assembly of these degreewise maps into a chain map of Hom-complexes and the
identification of its degree-0 specialisation with `corNorm` are the remaining
sub-deliverables, decomposed into children of `foundations-9-1-4-3-1-2-1-1-2`.
-/

@[expose] public section

open CategoryTheory QuotientGroup

namespace TateCohomology

universe u

variable {G : Type u} [Group G] {k : Type u} [CommRing k]
variable (A : Rep k G) (H : Subgroup G) [Fintype (G ⧸ H)]
variable (rep : Quotient (QuotientGroup.rightRel H) → G)
  (hrep : ∀ q, Quotient.mk _ (rep q) = q)

-- blueprint.tex foundations:cor (remark: transfer norm on Hom-modules, ingredient (b))
/-- The underlying `k`-linear map of the transfer norm: for a `G`-representation
`P` and an `H`-linear map `f : res P ⟶ res A`,
`Σ_{q ∈ H\G} A.ρ (rep q)⁻¹ ∘ f ∘ P.ρ (rep q) : P.V →ₗ[k] A.V`. -/
noncomputable def corHomNormLin (P : Rep k G) (f : Rep.res H.subtype P ⟶ Rep.res H.subtype A) :
    P.V →ₗ[k] A.V :=
  Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel H) =>
    (A.ρ (rep q)⁻¹ : Module.End k A) ∘ₗ f.hom.toLinearMap ∘ₗ (P.ρ (rep q) : Module.End k P)

theorem corHomNormLin_apply (P : Rep k G) (f : Rep.res H.subtype P ⟶ Rep.res H.subtype A)
    (v : P.V) :
    corHomNormLin A H rep P f v =
      Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel H) =>
        A.ρ (rep q)⁻¹ (f.hom (P.ρ (rep q) v)) := by
  rw [corHomNormLin, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply]

include hrep in
-- blueprint.tex foundations:cor (`N_{G/H}` lands in `k[G]`-linear maps: Hom-level `C^H ⊆ C^G`)
/-- **The transfer norm lands in `k[G]`-linear maps.**  The `k`-linear map
`corHomNormLin f` intertwines `P.ρ` with `A.ρ`, i.e. it is a morphism of
`G`-representations `P ⟶ A`.  This is the Hom-module analogue of
`corNormRaw_mem_invariants` (`N_{G/H}(Aᴴ) ⊆ Aᴳ`): here `f` is only `H`-linear,
and summing the conjugates `A.ρ (rep q)⁻¹ ∘ f ∘ P.ρ (rep q)` over the right
cosets `H\G` produces a `G`-linear map. -/
theorem corHomNormLin_intertwine (P : Rep k G)
    (f : Rep.res H.subtype P ⟶ Rep.res H.subtype A) (g : G) (v : P.V) :
    corHomNormLin A H rep P f (P.ρ g v) = A.ρ g (corHomNormLin A H rep P f v) := by
  rw [corHomNormLin_apply, corHomNormLin_apply, map_sum]
  -- The reindexing bijection of the right cosets `H\G`: `q ↦ q · g`.
  let e : Quotient (QuotientGroup.rightRel H) ≃ Quotient (QuotientGroup.rightRel H) :=
    { toFun := fun p => Quotient.mk _ (rep p * g)
      invFun := fun p => Quotient.mk _ (rep p * g⁻¹)
      left_inv := fun p => by
        dsimp only
        rw [← rep_coset_mul rep hrep, mul_assoc, mul_inv_cancel, mul_one]
        exact hrep p
      right_inv := fun p => by
        dsimp only
        rw [← rep_coset_mul rep hrep, mul_assoc, inv_mul_cancel, mul_one]
        exact hrep p }
  refine Fintype.sum_equiv e _ _ (fun q => ?_)
  -- Per-term identity: the summand at `q` (with the shifted argument `P.ρ g v`)
  -- equals `A.ρ g` of the summand at `e q`.
  set q' : Quotient (QuotientGroup.rightRel H) := Quotient.mk _ (rep q * g) with hq'
  have heq : e q = q' := rfl
  have hmem : rep q * g * (rep q')⁻¹ ∈ H := rep_mul_mem hrep q g
  set h : H := ⟨rep q * g * (rep q')⁻¹, hmem⟩ with hh
  -- `H`-linearity of `f` on the correction factor `h`.
  have hcomm : f.hom (P.ρ (h : G) (P.ρ (rep q') v))
      = A.ρ (h : G) (f.hom (P.ρ (rep q') v)) := by
    have hc := Rep.hom_comm_apply f h (P.ρ (rep q') v)
    simpa only [Rep.res_obj_ρ, MonoidHom.comp_apply, Subgroup.coe_subtype] using hc
  -- `rep q * g = h * rep q'`.
  have hfactor : rep q * g = (h : G) * rep q' := by
    change rep q * g = (rep q * g * (rep q')⁻¹) * rep q'
    group
  -- Pure group identity: `(rep q)⁻¹ * h = g * (rep q')⁻¹`.
  have hgrp : (rep q)⁻¹ * (h : G) = g * (rep q')⁻¹ := by
    change (rep q)⁻¹ * (rep q * g * (rep q')⁻¹) = g * (rep q')⁻¹
    group
  rw [heq]
  -- Combine the `P.ρ` factors, apply `H`-linearity, then combine the `A.ρ` factors.
  rw [← Module.End.mul_apply (P.ρ (rep q)) (P.ρ g), ← map_mul, hfactor, map_mul,
    Module.End.mul_apply, hcomm, ← Module.End.mul_apply, ← map_mul, hgrp, map_mul,
    Module.End.mul_apply]

-- blueprint.tex foundations:cor (remark: the transfer norm `N` on Hom-modules, ingredient (b))
/-- **The transfer norm on Hom-modules.**  For a `G`-representation `P`, the
`k`-linear map sending an `H`-linear map `f : res P ⟶ res A` to the `G`-linear map
`Σ_{q ∈ H\G} A.ρ (rep q)⁻¹ ∘ f ∘ P.ρ (rep q) : P ⟶ A`.

This is the resolution/Hom-level lift of the degree-0 norm `corNorm` /
`corNormRaw`; in the intended use `P` ranges over the terms of the bar resolution
of `k`, and precomposing with the coset comparison map `corBarTau`
(`foundations-9-1-4-3-1-2-1-1-1`) yields the resolution-level corestriction. -/
noncomputable def corHomNorm (P : Rep k G) :
    (Rep.res H.subtype P ⟶ Rep.res H.subtype A) →ₗ[k] (P ⟶ A) where
  toFun f := Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (corHomNormLin A H rep P f) (fun g v => corHomNormLin_intertwine A H rep hrep P f g v)
  map_add' f₁ f₂ := by
    apply Rep.hom_ext
    ext v
    change corHomNormLin A H rep P (f₁ + f₂) v
        = corHomNormLin A H rep P f₁ v + corHomNormLin A H rep P f₂ v
    simp only [corHomNormLin_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Rep.add_hom]
    simp only [Representation.IntertwiningMap.coe_add, Pi.add_apply, map_add]
  map_smul' r f := by
    apply Rep.hom_ext
    ext v
    change corHomNormLin A H rep P (r • f) v = r • corHomNormLin A H rep P f v
    simp only [corHomNormLin_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Rep.smul_hom]
    simp only [Representation.IntertwiningMap.smul_apply, map_smul]

@[simp] theorem corHomNorm_hom_apply (P : Rep k G)
    (f : Rep.res H.subtype P ⟶ Rep.res H.subtype A) (v : P.V) :
    (corHomNorm A H rep hrep P f).hom v = corHomNormLin A H rep P f v := rfl

/-!
## Degree-0 specialisation: `corHomNorm` recovers `corNorm` / `corNormRaw`

The degree-0 term of the bar resolution is `(barComplex k G).X 0 = free k G (Fin 0 → G)`,
which is `k[G]` (the type `Fin 0 → G` is a singleton, `Fin.elim0`).  We show that the
transfer norm `corHomNorm` on this term recovers the degree-0 raw norm
`Σ_{q ∈ H\G} A.ρ (rep q)⁻¹` (with the choice `rep = corRep`, exactly `corNormRaw`).

The `k[G]`-Hom evaluation isomorphism `Hom_{k[G]}(k[G], A) ≅ A` sends a morphism to its
value at the generator `single Fin.elim0 (single 1 1)` (this is `freeLiftLEquiv`
evaluated at `Fin.elim0`).  On the `H`-side the analogous evaluation of an `H`-linear
map `f : res k[G] ⟶ res A` at the coset-representative generators
`single Fin.elim0 (single (rep q) 1)` recovers the coset data; the coinduced diagonal
section `corTransversalSection a` realises a constant `a ∈ A` as such an `f`, and running
it through `corHomNorm` returns the norm `Σ_q A.ρ (rep q)⁻¹ a`.
-/

open Finsupp

/-- Abbreviation for the degree-0 bar term `k[G] = free k G (Fin 0 → G)`. -/
noncomputable abbrev barZero : Rep k G := Rep.free k G (Fin 0 → G)

/-- The generator `single Fin.elim0 (single 1 1)` of the degree-0 bar term `k[G]`,
the image of `1 ∈ k[G]` under `free k G (Fin 0 → G) ≅ k[G]`.  The `k[G]`-Hom evaluation
isomorphism `Hom_{k[G]}(k[G], A) ≅ A` is `φ ↦ φ.hom barGen`. -/
noncomputable def barGen : (barZero (k := k) (G := G)).V :=
  Finsupp.single Fin.elim0 (MonoidAlgebra.single 1 1)

-- blueprint.tex foundations:cor (degree-0: the coinduced diagonal section `A → Hom_H(k[G], res A)`)
/-- The underlying `k`-linear map of the coinduced diagonal section: for `a ∈ A`,
`single i (single g r) ↦ r • A.ρ (g * (rep (mk g))⁻¹) a`.  It is `H`-equivariant
(`corTransversalSectionLin_intertwine`), sends the coset generator `single Fin.elim0
(single (rep q) 1)` to `a`, and is the `H`-side preimage of `a` under the evaluation
`Hom_{k[H]}(k[G], res A) ≅ A` used in the degree-0 recovery. -/
noncomputable def corTransversalSectionLin (a : A.V) : (barZero (k := k) (G := G)).V →ₗ[k] A.V :=
  Finsupp.lsum k fun _ : (Fin 0 → G) =>
    (Finsupp.lsum k fun g : G =>
      LinearMap.toSpanSingleton k A.V (A.ρ (g * (rep (Quotient.mk _ g))⁻¹) a)) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

omit [Fintype (G ⧸ H)] in
theorem corTransversalSectionLin_single (a : A.V) (i : Fin 0 → G) (g : G) (r : k) :
    corTransversalSectionLin A H rep a (Finsupp.single i (MonoidAlgebra.single g r))
      = r • A.ρ (g * (rep (Quotient.mk _ g))⁻¹) a := by
  rw [corTransversalSectionLin, Finsupp.lsum_single, LinearMap.comp_apply]
  -- `(MonoidAlgebra.single g r).coeff` is `Finsupp.single g r` definitionally.
  change (Finsupp.lsum k fun x : G =>
      LinearMap.toSpanSingleton k A.V (A.ρ (x * (rep (Quotient.mk _ x))⁻¹) a))
        (Finsupp.single g r) = _
  simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

set_option linter.unusedSectionVars false in
include hrep in
omit [Fintype (G ⧸ H)] in
/-- The coinduced diagonal section is `H`-equivariant, hence a morphism `res k[G] ⟶ res A`.
The hypothesis `hrep` is not needed for equivariance but is kept so that the bundled
`corTransversalSection` (and its downstream identifications) share a uniform section interface. -/
theorem corTransversalSectionLin_intertwine (a : A.V) (h : H) (v : (barZero (k := k) (G := G)).V) :
    corTransversalSectionLin A H rep a ((Rep.res H.subtype barZero).ρ h v)
      = (Rep.res H.subtype A).ρ h (corTransversalSectionLin A H rep a v) := by
  -- Reduce to a linear-map equation and check on generators `single i (single g r)`.
  suffices hmap : (corTransversalSectionLin A H rep a) ∘ₗ (Rep.res H.subtype barZero).ρ h
      = (Rep.res H.subtype A).ρ h ∘ₗ (corTransversalSectionLin A H rep a) by
    exact congr($hmap v)
  refine Finsupp.lhom_ext' (fun i => MonoidAlgebra.lhom_ext' (fun g => LinearMap.ext_ring ?_))
  -- `mk (h * g) = mk g` since `h ∈ H`.
  have hcoset : Quotient.mk (QuotientGroup.rightRel H) ((h : G) * g)
      = Quotient.mk _ g := by
    refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
    simp
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, Finsupp.lsingle_apply,
    MonoidHom.comp_apply, Subgroup.coe_subtype, Representation.free_single_single]
  rw [corTransversalSectionLin_single, corTransversalSectionLin_single, map_smul]
  congr 1
  rw [hcoset, ← Module.End.mul_apply, ← map_mul]
  congr 2
  group

-- blueprint.tex foundations:cor (degree-0: coinduced diagonal section, `H`-side of `Hom(k[G],-)`)
/-- The coinduced diagonal section `a ↦ f_a : res k[G] ⟶ res A`, `H`-linear, with
`f_a (single Fin.elim0 (single (rep q) 1)) = a` for every coset `q`.  This is the `H`-side
preimage of `a` under the evaluation isomorphism `Hom_{k[H]}(k[G], res A) ≅ A`. -/
noncomputable def corTransversalSection (a : A.V) :
    Rep.res H.subtype barZero ⟶ Rep.res H.subtype A :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (corTransversalSectionLin A H rep a)
    (fun h v => corTransversalSectionLin_intertwine A H rep hrep a h v)

omit [Fintype (G ⧸ H)] in
@[simp] theorem corTransversalSection_hom (a : A.V) (v : (barZero (k := k) (G := G)).V) :
    (corTransversalSection A H rep hrep a).hom v = corTransversalSectionLin A H rep a v := rfl

include hrep in
omit [Fintype (G ⧸ H)] in
/-- The coinduced section evaluates to `a` at every coset-representative generator. -/
theorem corTransversalSection_apply_repGen (a : A.V)
    (q : Quotient (QuotientGroup.rightRel H)) :
    (corTransversalSection A H rep hrep a).hom
        (Finsupp.single Fin.elim0 (MonoidAlgebra.single (rep q) 1)) = a := by
  rw [corTransversalSection_hom, corTransversalSectionLin_single, one_smul, hrep]
  simp

include hrep in
-- blueprint.tex foundations:cor (degree-0 evaluation of the transfer norm at the generator)
/-- **Degree-0 evaluation.**  For any `H`-linear `f : res k[G] ⟶ res A`, the value of the
transfer norm `corHomNorm f` at the `k[G]`-generator `barGen` is the coset sum
`Σ_{q ∈ H\G} A.ρ (rep q)⁻¹ (f (single Fin.elim0 (single (rep q) 1)))`. -/
theorem corHomNorm_barGen (f : Rep.res H.subtype barZero ⟶ Rep.res H.subtype A) :
    (corHomNorm A H rep hrep barZero f).hom barGen
      = Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel H) =>
          A.ρ (rep q)⁻¹ (f.hom (Finsupp.single Fin.elim0 (MonoidAlgebra.single (rep q) 1))) := by
  rw [corHomNorm_hom_apply, corHomNormLin_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 2
  rw [barGen, Representation.free_single_single, mul_one]

include hrep in
-- blueprint.tex foundations:cor (degree 0: `corHomNorm` recovers the norm `N_{G/H}`)
/-- **Degree-0 recovery of the raw norm.**  Running the coinduced diagonal section of `a`
through the transfer norm and evaluating at the `k[G]`-generator returns the raw norm
`Σ_{q ∈ H\G} A.ρ (rep q)⁻¹ a`.  This is the resolution/Hom-level lift of the degree-0 norm
endomorphism; with the canonical choice `rep = corRep` it is exactly `corNormRaw A H a`
(see `corHomNorm_corTransversalSection_corRep`). -/
theorem corHomNorm_corTransversalSection (a : A.V) :
    (corHomNorm A H rep hrep barZero (corTransversalSection A H rep hrep a)).hom barGen
      = Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel H) => A.ρ (rep q)⁻¹ a := by
  rw [corHomNorm_barGen]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [corTransversalSection_apply_repGen]

-- blueprint.tex foundations:cor (degree 0: identification with `corNormRaw`)
/-- **Degree-0 recovery of `corNormRaw`.**  For the canonical coset section `rep = corRep H`,
the degree-0 transfer norm on the coinduced diagonal section of `a` is exactly the raw norm
endomorphism `corNormRaw A H a = Σ_{c ∈ H\G} A.ρ (c̄)⁻¹ a`. -/
theorem corHomNorm_corTransversalSection_corRep (a : A.V) :
    (corHomNorm A H (corRep H) (corRep_spec H) barZero
        (corTransversalSection A H (corRep H) (corRep_spec H) a)).hom barGen
      = corNormRaw A H a := by
  rw [corHomNorm_corTransversalSection, corNormRaw]
  simp only [LinearMap.sum_apply]

-- blueprint.tex foundations:cor (In degree 0 it is the norm `N_{G/H} : Aᴴ → Aᴳ`)
/-- **Degree-0 recovery of `corNorm` on invariants.**  Restricted to an `H`-invariant `a ∈ Aᴴ`,
the degree-0 transfer norm (canonical section `rep = corRep`) is the norm `N_{G/H} : Aᴴ → Aᴳ`
(`corNorm A H a`), as an element of the `G`-invariants `Aᴳ`. -/
theorem corHomNorm_corTransversalSection_corNorm (a : (Rep.res H.subtype A).ρ.invariants) :
    (corHomNorm A H (corRep H) (corRep_spec H) barZero
        (corTransversalSection A H (corRep H) (corRep_spec H) (a : A.V))).hom barGen
      = (corNorm A H a : A.V) := by
  rw [corHomNorm_corTransversalSection_corRep, corNorm_apply_coe]

include hrep in
-- blueprint.tex foundations:cor (remark: the transfer norm slides past the bar differential)
/-- Precomposition by a `Rep k G` morphism `d : Q ⟶ P` commutes with the transfer
norm: the coset sum `corHomNorm` slides past precomposition, because `d` is
`G`-equivariant so `P.ρ (rep q) ∘ d = d ∘ Q.ρ (rep q)`.  This is the per-degree
chain-map identity underlying `corHomNormComplex`. -/
theorem corHomNorm_precomp {P Q : Rep k G} (d : Q ⟶ P)
    (f : Rep.res H.subtype P ⟶ Rep.res H.subtype A) :
    d ≫ corHomNorm A H rep hrep P f
      = corHomNorm A H rep hrep Q ((Rep.resFunctor H.subtype).map d ≫ f) := by
  apply Rep.hom_ext
  ext v
  rw [Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, corHomNorm_hom_apply,
    corHomNorm_hom_apply, corHomNormLin_apply, corHomNormLin_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  have hcomm := Rep.hom_comm_apply d (rep q) v
  change f.hom (P.ρ (rep q) (d.hom v)) = f.hom (d.hom (Q.ρ (rep q) v))
  rw [← hcomm]

include hrep in
/-- `corHomNorm_precomp` stated at the `Linear.leftComp` spelling in which Mathlib's
`ChainComplex.linearYonedaObj_d` presents the Hom-complex differentials: the transfer norm
commutes with precomposition `Linear.leftComp` by a `Rep k G` morphism `d : Q ⟶ P`. -/
theorem corHomNorm_leftComp {P Q : Rep k G} (d : Q ⟶ P)
    (f : Rep.res H.subtype P ⟶ Rep.res H.subtype A) :
    Linear.leftComp k A d (corHomNorm A H rep hrep P f)
      = corHomNorm A H rep hrep Q (Linear.leftComp k _ ((Rep.resFunctor H.subtype).map d) f) := by
  rw [Linear.leftComp_apply, Linear.leftComp_apply]
  exact corHomNorm_precomp A H rep hrep d f

include hrep in
-- blueprint.tex foundations:cor (remark: ingredient (b) assembled into a chain map of
-- Hom-complexes)
/-- The transfer norm as a chain map of Hom-complexes: the degreewise transfer
norms bundled into a morphism of cochain complexes of `ModuleCat k`
`(res barComplex).linearYonedaObj k (res A) ⟶ barComplex.linearYonedaObj k A`.
The chain-map condition is `corHomNorm_precomp` at `d = (barComplex k G).d j i`. -/
@[implicit_reducible]
noncomputable def corHomNormComplex :
    ChainComplex.linearYonedaObj
        (((Rep.resFunctor H.subtype).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (Rep.barComplex k G)) k (Rep.res H.subtype A) ⟶
      (Rep.barComplex k G).linearYonedaObj k A where
  f i := ModuleCat.ofHom (corHomNorm A H rep hrep ((Rep.barComplex k G).X i))
  comm' i j _ := by
    -- `φ` lives in `(linearYonedaObj (res barComplex) …).X i`, which is the Hom-module
    -- `res (barComplex.X i) ⟶ res A` only through Mathlib's plain `ChainComplex.linearYonedaObj`
    -- and `Functor.mapHomologicalComplex` (upstream junction, see dashboard/annotations.json
    -- `…::upstream::corHomNormComplex`); `corHomNorm_leftComp` is the chain-map identity at the
    -- `Linear.leftComp` spelling of `ChainComplex.linearYonedaObj_d`.
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => ?_)
    simp only [ChainComplex.linearYonedaObj_d, Functor.mapHomologicalComplex_obj_d]
    exact corHomNorm_leftComp A H rep hrep ((Rep.barComplex k G).d j i) φ

/-!
## Independence of the choice of coset section

The transfer norm on Hom-complexes does not depend on which right-coset section
`rep` of `H \ G` is used: two sections lie in the same cosets, so
`rep q = h * rep' q` with `h ∈ H`, and the `k[H]`-linearity of `f` collapses the
correction factor `h` in each coset term.  This is ingredient (i) of the
transversal-independence homotopy (blueprint `foundations:cor`, remark on
independence of coset representatives).
-/

include hrep in
-- blueprint.tex foundations:cor (remark: independence of the choice of coset representatives)
/-- **Section-independence of the transfer norm, degree level.**  For any two
right-coset sections `rep, rep'` of `H \ G`, the transfer norm `corHomNorm`
agrees on every `k[H]`-linear map `f : res P ⟶ res A`.  In each coset term
`A.ρ (rep q)⁻¹ ∘ f ∘ P.ρ (rep q)`, writing `rep q = h * rep' q` with `h ∈ H`
and using the `H`-linearity of `f` collapses the factor `h`, so the term equals
`A.ρ (rep' q)⁻¹ ∘ f ∘ P.ρ (rep' q)`; both sums range over the same index set. -/
theorem corHomNorm_section_indep (P : Rep k G)
    (f : Rep.res H.subtype P ⟶ Rep.res H.subtype A)
    (rep' : Quotient (QuotientGroup.rightRel H) → G)
    (hrep' : ∀ q, Quotient.mk _ (rep' q) = q) :
    corHomNorm A H rep hrep P f = corHomNorm A H rep' hrep' P f := by
  apply Rep.hom_ext
  ext v
  rw [Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.toLinearMap_apply, corHomNorm_hom_apply, corHomNorm_hom_apply,
    corHomNormLin_apply, corHomNormLin_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  -- The correction `h = rep q * (rep' q)⁻¹` lies in `H` (same coset).
  have hmem : rep q * (rep' q)⁻¹ ∈ H := by
    apply QuotientGroup.rightRel_apply.mp
    apply Quotient.exact
    rw [hrep q, hrep' q]
  set h : H := ⟨rep q * (rep' q)⁻¹, hmem⟩ with hh
  -- `H`-linearity of `f` on the correction factor `h`.
  have hcomm : f.hom (P.ρ (h : G) (P.ρ (rep' q) v))
      = A.ρ (h : G) (f.hom (P.ρ (rep' q) v)) := by
    have hc := Rep.hom_comm_apply f h (P.ρ (rep' q) v)
    simpa only [Rep.res_obj_ρ, MonoidHom.comp_apply, Subgroup.coe_subtype] using hc
  -- `rep q = h * rep' q`.
  have hP : P.ρ (rep q) v = P.ρ (h : G) (P.ρ (rep' q) v) := by
    have hfactor : rep q = (h : G) * rep' q := by
      change rep q = rep q * (rep' q)⁻¹ * rep' q
      group
    rw [hfactor, map_mul, Module.End.mul_apply]
  -- Group identity `(rep q)⁻¹ * h = (rep' q)⁻¹`.
  have hgrp : (rep q)⁻¹ * (h : G) = (rep' q)⁻¹ := by
    change (rep q)⁻¹ * (rep q * (rep' q)⁻¹) = (rep' q)⁻¹
    group
  rw [hP, hcomm, ← Module.End.mul_apply, ← map_mul, hgrp]

include hrep in
-- blueprint.tex foundations:cor (remark: independence of the choice of coset representatives)
/-- **Section-independence of the transfer norm on Hom-complexes.**  The chain
map `corHomNormComplex` is unchanged when the right-coset section `rep` of
`H \ G` is replaced by any other section `rep'`.  This is the complex-level
consequence of `corHomNorm_section_indep`, applied degreewise. -/
theorem corHomNormComplex_section_indep
    (rep' : Quotient (QuotientGroup.rightRel H) → G)
    (hrep' : ∀ q, Quotient.mk _ (rep' q) = q) :
    corHomNormComplex A H rep hrep = corHomNormComplex A H rep' hrep' := by
  apply HomologicalComplex.hom_ext
  intro i
  refine ModuleCat.hom_ext (LinearMap.ext fun φ => ?_)
  change corHomNorm A H rep hrep ((Rep.barComplex k G).X i) φ
      = corHomNorm A H rep' hrep' ((Rep.barComplex k G).X i) φ
  rw [corHomNorm_section_indep A H rep hrep ((Rep.barComplex k G).X i) φ rep' hrep']

end TateCohomology
