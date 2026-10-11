/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuine


/-!
# Genuine `ihom`–fixed reconciliation iso + `φ↔ψ` compatibility interface

This module supplies the two structural primitives requested by task
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-5-1-1`: the honest finite two-group
analogue of `resIhomIso`/`resFixedTrivIso`
(`FiniteNakayamaTatePontryaginNat.lean`) for the **genuine** fine class module,
together with the interface that pins the free `φ` parameter of
`finiteHeartHomDeflationGenuineMul` to the ihom-lift of the C-level identification
`ψ`.

## Why a *new* reconciliation is needed (`resFixedTrivIso` does not apply)

`resFixedTrivIso` descends the `ker π`-fixed points of an **inflated** coefficient
`Rep.res π A`, over which `ker π` acts *trivially*, so the invariants are all of
`A`.  A genuine fine class module `D` on `Γ'` has a **non-trivial** `ker π`-action;
its `ker π`-invariants are a proper subobject.  What survives is the following
identity of `Γ' ⧸ ker π`-representations: because `ker π` acts trivially on the
first `ihom`-slot `Rep.res π A` (that slot *is* inflated), a homomorphism
`f : A.V →ₗ D.V` is `ker π`-invariant for the conjugation action iff it lands in
the `ker π`-invariants `D^{ker π}`.  Hence

  `Rep.quotientToInvariants (ihom(res π A, D)) (ker π) ≅
    ihom(res e A, Rep.quotientToInvariants D (ker π))`,

the identity on underlying vectors (`f` viewed as `A.V →ₗ D^{ker π}`), where
`e : (Γ' ⧸ ker π) ≃* Γ` relabels the first slot back to `Γ`.  This is the honest
analogue of `resIhomIso` for the genuine coefficient doc'd at
`FiniteNakayamaTatePontryaginNatDeflGenuine.lean:46`.

## Main definitions

* `genuineResIhomFixedIso` — the reconciliation iso `R` above (generic over the
  ground ring `k` to dodge the `Rep ℤ` module diamond, as `resIhomIso`/
  `resFixedTrivIso` do).
* `genuinePhiOfPsi` — the `φ = φ_of_ψ` compatibility interface: given the C-level
  `ψ : Rep.res (kerQuotEquiv π hπ) C ≅ Rep.quotientToInvariants D (ker π)`, the ihom-lift
  `φ_of_ψ : Rep.res (kerQuotEquiv π hπ) (ihom(A,C)) ≅
    Rep.quotientToInvariants (ihom(res π A, D)) (ker π)`
  built as `resIhomIso ≫ (ihom -).mapIso ψ ≫ R.symm`.  This is the value of the
  free `φ` parameter of `finiteHeartHomDeflationGenuineMul` that makes the
  genuine deflation cup-projection TRUE.

Source anchors: `blueprint.tex foundations:inf-res` (Prop. 1.29),
`tn:nakayama-tate` (dual form).
-/

@[expose] public section

open CategoryTheory Rep ContinuousCohomology

namespace ClassFieldTheory

-- Route P (p15-finite-refactor-8-2): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
noncomputable local instance instFintypeOfFiniteFNTPGenRecon (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

open Representation (invariants)

section GenericRecon

variable {k : Type} [CommRing k] {H H' : Type} [Group H] [Group H']

/-- Mathlib's `Rep.ihom_obj_ρ_apply`, restated with `.ρ g` coerced at the `Rep` carrier
`((Rep.ihom A).obj B).V` (Mathlib's statement coerces at `Representation k G (A →ₗ[k] B)`,
which plain `rw` does not match against goals that carry the `Rep`-carrier coercion). -/
theorem ihom_obj_ρ_apply_coe {G : Type} [Group G] {A B : Rep k G} (g : G)
    (x : ((Rep.ihom A).obj B).V) :
    ((Rep.ihom A).obj B).ρ g x = B.ρ g ∘ₗ (x : A.V →ₗ[k] B.V) ∘ₗ A.ρ g⁻¹ := rfl

/-- Post-composition with `D^{ker π} ↪ D.V` sends a hom `A.V →ₗ D^{ker π}` to a
`ker π`-invariant hom `A.V →ₗ D.V`: because `ker π` acts *trivially* on the
inflated first slot `Rep.res π A`, the internal-hom conjugation reduces to the
`D`-action, under which the image sits in the invariants. -/
theorem genuineFixedComp_mem (π : H' →* H) (A : Rep k H) (D : Rep k H')
    (g : A.V →ₗ[k] (Rep.quotientToInvariants D π.ker).V) :
    ((invariants (D.ρ.comp π.ker.subtype)).subtype ∘ₗ g) ∈
      invariants (((Rep.ihom (Rep.res π A)).obj D).ρ.comp π.ker.subtype) := by
  intro s
  refine LinearMap.ext fun x => ?_
  have hs1 : π (s : H') = 1 := MonoidHom.mem_ker.mp s.2
  have hres : (Rep.res π A).ρ ((s : H'))⁻¹ = 1 := by
    rw [Rep.coe_res_obj_ρ', map_inv, hs1, inv_one, map_one]
  change D.ρ (s : H') (((invariants (D.ρ.comp π.ker.subtype)).subtype ∘ₗ g)
        ((Rep.res π A).ρ ((s : H'))⁻¹ x))
      = ((invariants (D.ρ.comp π.ker.subtype)).subtype ∘ₗ g) x
  rw [hres]
  simp only [Module.End.one_apply, LinearMap.comp_apply, Submodule.subtype_apply]
  simpa using (Representation.mem_invariants _ _).mp (g x).2 s

/-- The forward `k`-linear map from `ihom(res e A, D^{ker π})` (viewed as the plain
hom module `A.V →ₗ D^{ker π}`) to the `ker π`-invariant homs in `ihom(res π A, D)`,
`g ↦ (D^{ker π} ↪ D.V) ∘ₗ g` (corestricted).  This is the `R.inv` direction. -/
noncomputable def genuineFixedComp (π : H' →* H) (A : Rep k H) (D : Rep k H') :
    (A.V →ₗ[k] (Rep.quotientToInvariants D π.ker).V) →ₗ[k]
      ↑(invariants (((Rep.ihom (Rep.res π A)).obj D).ρ.comp π.ker.subtype)) :=
  (LinearMap.llcomp k A.V (Rep.quotientToInvariants D π.ker).V D.V
      (invariants (D.ρ.comp π.ker.subtype)).subtype).codRestrict
    (invariants (((Rep.ihom (Rep.res π A)).obj D).ρ.comp π.ker.subtype))
    (genuineFixedComp_mem π A D)

@[simp]
theorem genuineFixedComp_coe (π : H' →* H) (A : Rep k H) (D : Rep k H')
    (g : A.V →ₗ[k] (Rep.quotientToInvariants D π.ker).V) :
    ((genuineFixedComp π A D g : ↑((Rep.ihom (Rep.res π A)).obj D)) :
        (Rep.res π A).V →ₗ[k] D.V)
      = (invariants (D.ρ.comp π.ker.subtype)).subtype ∘ₗ g := rfl

/-- `genuineFixedComp` is bijective: post-composition with the (injective) subtype
inclusion is injective, and every `ker π`-invariant hom lands in `D^{ker π}` and so
factors through the inclusion. -/
theorem genuineFixedComp_bijective (π : H' →* H) (A : Rep k H) (D : Rep k H') :
    Function.Bijective (genuineFixedComp π A D) := by
  constructor
  · intro g g' h
    have h2 : (invariants (D.ρ.comp π.ker.subtype)).subtype ∘ₗ g
            = (invariants (D.ρ.comp π.ker.subtype)).subtype ∘ₗ g' := by
      have hc := congrArg
        (fun z : ↑(invariants (((Rep.ihom (Rep.res π A)).obj D).ρ.comp π.ker.subtype)) =>
          ((z : ↑((Rep.ihom (Rep.res π A)).obj D)) : (Rep.res π A).V →ₗ[k] D.V)) h
      rwa [genuineFixedComp_coe, genuineFixedComp_coe] at hc
    ext x
    exact DFunLike.congr_fun h2 x
  · rintro ⟨f, hf⟩
    -- The invariant hom `f` (as a plain `LinearMap` inside `codRestrict`) lands in
    -- `D^{ker π}`; `rw [ihom_obj_ρ_apply_coe]` exposes the internal-hom conjugation.
    refine ⟨LinearMap.codRestrict (invariants (D.ρ.comp π.ker.subtype)) f (fun a => ?_), ?_⟩
    · rw [Representation.mem_invariants]
      intro s
      have hfs := (Representation.mem_invariants _ _).mp hf s
      rw [MonoidHom.comp_apply] at hfs
      rw [ihom_obj_ρ_apply_coe] at hfs
      have hres : (Rep.res π A).ρ (π.ker.subtype s)⁻¹ = 1 := by
        rw [Rep.coe_res_obj_ρ', map_inv,
          show π (π.ker.subtype s) = 1 from MonoidHom.mem_ker.mp s.2, inv_one, map_one]
      rw [hres] at hfs
      simp only [Module.End.one_eq_id] at hfs
      rw [MonoidHom.comp_apply]
      have hfa := LinearMap.congr_fun hfs a
      rw [LinearMap.comp_apply] at hfa
      exact hfa
    · apply Subtype.ext
      rw [genuineFixedComp_coe]
      exact LinearMap.subtype_comp_codRestrict _ _ _

/-- Pointwise equivariance of `genuineFixedComp` on a *genuine* hom `φ`.  Stating
`φ` as an honest `LinearMap` (rather than an ambient `ihom` element) makes
`Rep.ihom_obj_ρ_apply` and pointwise application available. -/
theorem genuineFixedComp_equivariant_apply (π : H' →* H) (e : (H' ⧸ π.ker) ≃* H)
    (he : ∀ x : H', e (QuotientGroup.mk x) = π x) (A : Rep k H) (D : Rep k H')
    (g : H') (φ : A.V →ₗ[k] (Rep.quotientToInvariants D π.ker).V) :
    genuineFixedComp π A D
        (((Rep.ihom (Rep.res e.toMonoidHom A)).obj (Rep.quotientToInvariants D π.ker)).ρ
          (QuotientGroup.mk g) φ)
      = (Rep.quotientToInvariants ((Rep.ihom (Rep.res π A)).obj D) π.ker).ρ (QuotientGroup.mk g)
          (genuineFixedComp π A D φ) := by
  have hkey : (Rep.res e.toMonoidHom A).ρ (QuotientGroup.mk g)⁻¹ = (Rep.res π A).ρ g⁻¹ := by
    rw [Rep.coe_res_obj_ρ', Rep.coe_res_obj_ρ']
    congr 1
    rw [MulEquiv.coe_toMonoidHom, ← QuotientGroup.mk_inv, he]
  -- Expand the internal-hom action on the source (at the `Rep`-carrier spelling).
  have hσ : ((Rep.ihom (Rep.res e.toMonoidHom A)).obj (Rep.quotientToInvariants D π.ker)).ρ
        (QuotientGroup.mk g) φ
      = (Rep.quotientToInvariants D π.ker).ρ (QuotientGroup.mk g) ∘ₗ φ ∘ₗ
          (Rep.res π A).ρ g⁻¹ := by
    -- `φ` is a plain `LinearMap`, so the carrier element is pinned by name.
    rw [ihom_obj_ρ_apply_coe (A := Rep.res e.toMonoidHom A)
      (B := Rep.quotientToInvariants D π.ker) (x := φ), hkey]
  apply Subtype.ext
  show ((genuineFixedComp π A D
        (((Rep.ihom (Rep.res e.toMonoidHom A)).obj (Rep.quotientToInvariants D π.ker)).ρ
          (QuotientGroup.mk g) φ)
          : ↑((Rep.ihom (Rep.res π A)).obj D)) : (Rep.res π A).V →ₗ[k] D.V)
      = (((Rep.quotientToInvariants ((Rep.ihom (Rep.res π A)).obj D) π.ker).ρ (QuotientGroup.mk g)
          (genuineFixedComp π A D φ) : ↑((Rep.ihom (Rep.res π A)).obj D)) :
        (Rep.res π A).V →ₗ[k] D.V)
  rw [hσ, genuineFixedComp_coe,
    show (((Rep.quotientToInvariants ((Rep.ihom (Rep.res π A)).obj D) π.ker).ρ (QuotientGroup.mk g)
            (genuineFixedComp π A D φ) : ↑((Rep.ihom (Rep.res π A)).obj D)) :
          (Rep.res π A).V →ₗ[k] D.V)
        = ((Rep.ihom (Rep.res π A)).obj D).ρ g
            ((genuineFixedComp π A D φ : ↑((Rep.ihom (Rep.res π A)).obj D)) :
              (Rep.res π A).V →ₗ[k] D.V)
        from rfl,
    genuineFixedComp_coe]
  rw [ihom_obj_ρ_apply_coe (A := Rep.res π A) (B := D)
    (x := (invariants (D.ρ.comp π.ker.subtype)).subtype ∘ₗ φ)]
  refine LinearMap.ext fun x => ?_
  rfl

/-- `genuineFixedComp` is `H' ⧸ ker π`-equivariant: it intertwines the internal-hom
action on `ihom(res e A, D^{ker π})` with the residual `ker π`-fixed action on
`ihom(res π A, D)`, reconciling the first slots via `he`. -/
theorem genuineFixedComp_equivariant (π : H' →* H) (e : (H' ⧸ π.ker) ≃* H)
    (he : ∀ x : H', e (QuotientGroup.mk x) = π x) (A : Rep k H) (D : Rep k H')
    (q : H' ⧸ π.ker) :
    (genuineFixedComp π A D) ∘ₗ
        ((Rep.ihom (Rep.res e.toMonoidHom A)).obj (Rep.quotientToInvariants D π.ker)).ρ q
      = (Rep.quotientToInvariants ((Rep.ihom (Rep.res π A)).obj D) π.ker).ρ q ∘ₗ
          (genuineFixedComp π A D) := by
  refine QuotientGroup.induction_on q fun g => ?_
  exact LinearMap.ext fun φ => genuineFixedComp_equivariant_apply π e he A D g φ

/-- **Genuine `ihom`–fixed reconciliation iso** `R` (the honest analogue of
`resIhomIso`/`resFixedTrivIso` for a genuine coefficient `D` whose `ker π`-action
is non-trivial).  For a group hom `π : H' →* H`, a compatible group iso
`e : (H' ⧸ ker π) ≃* H` (`he : e [x] = π x`), a `k`-rep `A` on `H`, and a `k`-rep
`D` on `H'`:

  `Rep.quotientToInvariants (ihom(res π A, D)) (ker π) ≅
    ihom(res e A, Rep.quotientToInvariants D (ker π))`

as `Rep k (H' ⧸ ker π)`, the identity on underlying vectors (`f` viewed as a hom
into `D^{ker π}`; its inverse post-composes with `D^{ker π} ↪ D.V`).  Equivariance
is the pointwise identity of the two conjugation actions, reconciling the first
slots via `he` (cf. `resIhomIso`'s proof). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — genuine ihom/fixed reconciliation
noncomputable def genuineResIhomFixedIso (π : H' →* H) (e : (H' ⧸ π.ker) ≃* H)
    (he : ∀ x : H', e (QuotientGroup.mk x) = π x) (A : Rep k H) (D : Rep k H') :
    Rep.quotientToInvariants ((Rep.ihom (Rep.res π A)).obj D) π.ker
      ≅ (Rep.ihom (Rep.res e.toMonoidHom A)).obj (Rep.quotientToInvariants D π.ker) :=
  (Rep.mkIso (Representation.Equiv.mk
    (LinearEquiv.ofBijective (genuineFixedComp π A D) (genuineFixedComp_bijective π A D))
    (genuineFixedComp_equivariant π e he A D))).symm

/-- **Underlying-vector action of `genuineResIhomFixedIso` (inverse).**  The inverse
post-composes a hom `g : A → D^{ker π}` with the inclusion `D^{ker π} ↪ D`: at `b`, the
`ker π`-invariant hom `(R.inv g).1` takes the value `(g b).1`.  The API consumers use instead
of unfolding the `Rep.mkIso` construction (stated on the internal-hom carriers, like
`genuineHomFixedRepIso_inv_hom_apply_coe`). -/
lemma genuineResIhomFixedIso_inv_hom_apply_coe (π : H' →* H) (e : (H' ⧸ π.ker) ≃* H)
    (he : ∀ x : H', e (QuotientGroup.mk x) = π x) (A : Rep k H) (D : Rep k H')
    (g : ((Rep.ihom (Rep.res e.toMonoidHom A)).obj (Rep.quotientToInvariants D π.ker)).V)
    (b : A.V) :
    (show (Rep.res π A).V →ₗ[k] D.V from ((genuineResIhomFixedIso π e he A D).inv.hom g).1) b
      = ((show (Rep.res e.toMonoidHom A).V →ₗ[k] (Rep.quotientToInvariants D π.ker).V
          from g) b).1 := rfl

end GenericRecon

section PhiOfPsi

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

/-- **The `φ = φ_of_ψ` compatibility interface** (the value of the free `φ`
parameter of `finiteHeartHomDeflationGenuineMul` that makes the genuine deflation
cup-projection TRUE).  Given the C-level identification
`ψ : Rep.res (kerQuotEquiv π hπ) C ≅ Rep.quotientToInvariants D (ker π)`, the corresponding
ihom-level iso is the ihom-lift of `ψ` through the reconciliation `R`:

  `φ_of_ψ : Rep.res (kerQuotEquiv π hπ) (ihom(A,C))
              ≅ Rep.quotientToInvariants (ihom(res π A, D)) (ker π)`,

built by whiskering `ψ` into the 2nd `ihom` argument (`(Rep.ihom (res e A)).mapIso ψ`)
after reconciling `Rep.res e (ihom(A,C))` with `ihom(res e A, res e C)`
(`resIhomIso`), then descending along `R.symm`.

For an *arbitrary* `φ` the genuine deflation cup-projection LHS varies while the
RHS is fixed (so the identity would be FALSE); it holds exactly when `φ = φ_of_ψ`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — φ is the ihom-lift of ψ through R
-- `@[implicit_reducible]`: a transparent wrapper (a `≪≫` composite of three named isos), so
-- consumers see through it at instance transparency instead of unfolding a plain `def`.
@[implicit_reducible]
noncomputable def genuinePhiOfPsi (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A : Rep ℤ Γ) (D : Rep ℤ Γ') (C : Rep ℤ Γ)
    (ψ : Rep.res (kerQuotEquiv π hπ).toMonoidHom C ≅ Rep.quotientToInvariants D π.ker) :
    Rep.res (kerQuotEquiv π hπ).toMonoidHom ((Rep.ihom A).obj C)
      ≅ Rep.quotientToInvariants ((Rep.ihom (Rep.res π A)).obj D) π.ker :=
  resIhomIso (kerQuotEquiv π hπ).toMonoidHom A C ≪≫
    (Rep.ihom (Rep.res (kerQuotEquiv π hπ).toMonoidHom A)).mapIso ψ ≪≫
    (genuineResIhomFixedIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A D).symm

end PhiOfPsi

end ClassFieldTheory
