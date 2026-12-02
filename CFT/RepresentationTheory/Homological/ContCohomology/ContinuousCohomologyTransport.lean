/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflation


/-!
# Group transport of continuous cohomology along a `ContinuousMulEquiv`

A topological group isomorphism `φ : P ≃ₜ* Q` identifies the continuous cohomology of `P` with
coefficients in `B ∘ φ` with the continuous cohomology of `Q` with coefficients in `B`.  This
module is stated on Mathlib's `TopRep` / object-level `continuousCohomology` API (Mathlib #41144),
following Edison's ruling of 2026-09-30 (`tasks/sources/CONTCOHOM_TOPREP.md`, option (b)); the
group-pullback engine is Mathlib's `ContinuousCohomology.cochainsMap`, and the only local
dependency is the congruence `ContinuousCohomology.cochainsMap_congr`, staged in
`CFT/RepresentationTheory/Homological/ContCohomology/Functoriality.lean`.

## What the module states, and how it relates to `port-source`

`port-source`'s `CFT/ProfiniteCohomology/ContinuousCohomologyTransport.lean` (634 lines) is
written against the retired, *functor-level* `Action (TopModuleCat k) G` API
(`ContinuousCohomology.{I, Iobj, MultiInd.functor, invariants, homogeneousCochains}`,
`continuousCohomology k G n : Action (TopModuleCat k) G ⥤ TopModuleCat k`), which Mathlib #41144
replaced by the *object-level* `TopRep k G` API.  The correspondence is the table of
`tasks/sources/CONTCOHOM_TOPREP.md` §2.  Declaration by declaration:

* `continuousCohomologyIPull`, `continuousCohomologyInvariantsPull`,
  `continuousCohomologyFunctorPull`, `continuousCohomologyFunctorPull_comm`,
  `continuousCohomologyComplexPull` (≈300 lines, the `MultiInd`-tower induction) — **gone**: the
  tower is upstream, `ContinuousCohomology.resolutionMap`/`cochainsMap`
  (`ContCohomology/Functoriality.lean`).  No consumer outside the module (`git grep` over
  `port-source`: 0 hits).
* `continuousCohomologyHomogeneousCochainsPull φ : res φ ⋙ homogeneousCochains k P ≅
  homogeneousCochains k Q` — here object-level,
  `… φ B : homogeneousCochains (res φ B) ≅ homogeneousCochains B`, because upstream
  `homogeneousCochains` is a function on objects, not a functor.  The naturality that the
  `NatIso` carried is the separate lemma `…_naturality` below (consumers used `.app B` and
  `.hom.naturality`).
* `continuousCohomologyResNatIso φ n` — here `continuousCohomologyResNatIso φ n B`, ditto
  (`continuousCohomology n X` is an `abbrev` on objects upstream); naturality again separate.
* `continuousCohomologyTransport φ n e`, `continuousCohomologyResRoundTrip φ B` — same
  statements, `TopRep` in place of `Action (TopModuleCat k) ·`.
* `continuousCohomologyFunctorPull_hom_eq_pull`,
  `continuousCohomologyHomogeneousCochainsPull_hom_app` (the "bridge to the group-pullback
  engine") — here the `rfl` lemma `continuousCohomologyHomogeneousCochainsPull_hom`: vacuous
  upstream, since transport and the inflation engine are literally the same
  `ContinuousCohomology.cochainsMap`, so the bridge is a definitional unfolding instead of a
  60-line induction.
* `continuousCohomologyHomogeneousCochainsPull_square` — kept, real content; the
  `eqToHom (congrArg …)` coefficient identification of `port-source` is here the explicit
  identity morphism `resSquareCoeff` (same map, no `eqToHom`/`HEq` bookkeeping), and `p`, `q`
  are bundled `→ₜ*` instead of `→*` plus a `Continuous` hypothesis.

Everything is proved; nothing is deferred, and the module needs no
`set_option backward.isDefEq.respectTransparency false`.

## Main definitions

* `continuousCohomologyResRoundTrip φ B` — the coefficient round trip `res φ.symm (res φ B) ≅ B`.
* `continuousCohomologyHomogeneousCochainsPull φ B` — the transport of the homogeneous-cochain
  complex along `φ : P ≃ₜ* Q`.
* `continuousCohomologyResNatIso φ n B` — `Hⁿ_cont(P, B ∘ φ) ≅ Hⁿ_cont(Q, B)`.
* `continuousCohomologyTransport φ n e` — `Hⁿ_cont(P, A) ≅ Hⁿ_cont(Q, B)` from a compatible
  coefficient iso `e : A ≅ res φ B`.

## Main results

* `continuousCohomologyHomogeneousCochainsPull_naturality` — naturality in the coefficient.
* `continuousCohomologyHomogeneousCochainsPull_square` — group-side naturality along a commuting
  square of continuous group homomorphisms.

-- blueprint.tex sec:profinite-cohom (continuous cohomology is a group functor up to iso)
-/

@[expose] public section

open CategoryTheory TopRep

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k]
variable {P Q : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

/-- A topological group isomorphism, read as a continuous group homomorphism — the shape
`ContinuousCohomology.map` / `cochainsMap` take.  (`port-source` wrote `φ.toMulEquiv.toMonoidHom`
for the same thing; upstream wants the *continuous* monoid hom, the continuity being part of the
bundle rather than a side hypothesis.) -/
noncomputable abbrev contHom (φ : P ≃ₜ* Q) : P →ₜ* Q :=
  ContinuousMonoidHom.ofClass φ

/-- The coefficient round-trip iso `res φ.symm (res φ B) ≅ B`, with identity underlying vectors;
equivariance is `φ (φ.symm q) = q`.  This is the glue that reconciles the codomain of the
group-pullback along `φ.symm` (which re-restricts `B` along `φ.symm` after `φ`) with `B` itself.

`@[implicit_reducible]`: an iso relabel — both components are `ofHom` of `ContinuousLinearMap.id`
on the *same* carrier `B.V`, the only content being the two `Prop`-valued equivariance side
goals, so unfolding it at `.implicit` transparency reveals nothing a consumer could not see. -/
-- blueprint.tex sec:profinite-cohom (φ ∘ φ.symm = id on coefficients)
@[implicit_reducible]
noncomputable def continuousCohomologyResRoundTrip (φ : P ≃ₜ* Q) (B : TopRep.{u} k Q) :
    res ((contHom φ.symm : Q →ₜ* P) : Q →* P) (res ((contHom φ : P →ₜ* Q) : P →* Q) B) ≅ B where
  hom := ofHom ⟨ContinuousLinearMap.id k B.V, fun g => by
    ext x; simp [contHom, ContinuousMulEquiv.apply_symm_apply]⟩
  inv := ofHom ⟨ContinuousLinearMap.id k B.V, fun g => by
    ext x; simp [contHom, ContinuousMulEquiv.apply_symm_apply]⟩
  hom_inv_id := by apply TopRep.hom_ext; rfl
  inv_hom_id := by apply TopRep.hom_ext; rfl

/-- **Transport of the homogeneous-cochain complex along a `ContinuousMulEquiv`.**  A topological
group isomorphism `φ : P ≃ₜ* Q` identifies the `P`-cochains of the restricted coefficient
`B ∘ φ` with the `Q`-cochains of `B`.  Both directions are Mathlib's group-pullback
`ContinuousCohomology.cochainsMap` — along `φ.symm` one way (with the round-trip glue), along `φ`
the other — and the two inverse laws are `cochainsMap_comp` followed by `cochainsMap_congr`.

`@[implicit_reducible]`: an iso relabel of two `cochainsMap`s, so that the API lemma
`continuousCohomologyHomogeneousCochainsPull_hom` below, and the consumers that need to see the
underlying group-pullback, do not pay a transparency seam. -/
-- blueprint.tex sec:profinite-cohom (homogeneous cochains are group-natural up to iso along φ)
@[implicit_reducible]
noncomputable def continuousCohomologyHomogeneousCochainsPull (φ : P ≃ₜ* Q)
    (B : TopRep.{u} k Q) :
    homogeneousCochains (res ((contHom φ : P →ₜ* Q) : P →* Q) B) ≅ homogeneousCochains B where
  hom := ContinuousCohomology.cochainsMap (contHom φ.symm)
    (continuousCohomologyResRoundTrip φ B).hom
  inv := ContinuousCohomology.cochainsMap (contHom φ) (𝟙 _)
  hom_inv_id := by
    rw [← ContinuousCohomology.cochainsMap_comp,
      ← ContinuousCohomology.cochainsMap_id (res ((contHom φ : P →ₜ* Q) : P →* Q) B)]
    exact ContinuousCohomology.cochainsMap_congr
      (ContinuousMonoidHom.ext fun x => φ.symm_apply_apply x) (by ext; rfl)
  inv_hom_id := by
    rw [← ContinuousCohomology.cochainsMap_comp, ← ContinuousCohomology.cochainsMap_id B]
    exact ContinuousCohomology.cochainsMap_congr
      (ContinuousMonoidHom.ext fun y => φ.apply_symm_apply y) (by ext; rfl)

/-- **The transport IS the group-pullback along `φ.symm`** (the upstream replacement of
`port-source`'s `continuousCohomologyHomogeneousCochainsPull_hom_app`, which had to compare two
different encodings of `φ.symm` by an induction on the cochain tower). -/
-- blueprint.tex sec:profinite-cohom / foundations:res-sylow (transport = group-pullback)
lemma continuousCohomologyHomogeneousCochainsPull_hom (φ : P ≃ₜ* Q) (B : TopRep.{u} k Q) :
    (continuousCohomologyHomogeneousCochainsPull φ B).hom =
      ContinuousCohomology.cochainsMap (contHom φ.symm)
        (continuousCohomologyResRoundTrip φ B).hom := rfl

/-- Naturality of the cochain-level transport in the coefficient — the content that
`port-source` got for free from stating it as a natural isomorphism of functors. -/
-- blueprint.tex sec:profinite-cohom (the transport is natural in the coefficient)
lemma continuousCohomologyHomogeneousCochainsPull_naturality (φ : P ≃ₜ* Q)
    {B B' : TopRep.{u} k Q} (f : B ⟶ B') :
    ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id P)
        ((resFunctor ((contHom φ : P →ₜ* Q) : P →* Q)).map f) ≫
      (continuousCohomologyHomogeneousCochainsPull φ B').hom =
      (continuousCohomologyHomogeneousCochainsPull φ B).hom ≫
        ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id Q) f := by
  -- Merge each side into one `cochainsMap` along the composite group hom.  The two merges are
  -- taken as `have`s and rewritten backwards: rewriting with `cochainsMap_comp` itself does not
  -- fire here, because `res (id) X` and `X` are only defeq, so the motive is not type-correct
  -- at the implicit transparency level.
  have hL := ContinuousCohomology.cochainsMap_comp (ContinuousMonoidHom.id P) (contHom φ.symm)
    (X := res ((contHom φ : P →ₜ* Q) : P →* Q) B)
    ((resFunctor ((contHom φ : P →ₜ* Q) : P →* Q)).map f)
    (continuousCohomologyResRoundTrip φ B').hom
  have hR := ContinuousCohomology.cochainsMap_comp (contHom φ.symm) (ContinuousMonoidHom.id Q)
    (continuousCohomologyResRoundTrip φ B).hom f
  rw [continuousCohomologyHomogeneousCochainsPull_hom,
    continuousCohomologyHomogeneousCochainsPull_hom, ← hL, ← hR]
  exact ContinuousCohomology.cochainsMap_congr (ContinuousMonoidHom.ext fun _ => rfl)
    (by ext x; rfl)

/-- **Group transport of continuous cohomology along a `ContinuousMulEquiv`**: a topological
group isomorphism `φ : P ≃ₜ* Q` identifies the `P`-continuous cohomology of the restricted
coefficient `B ∘ φ` with the `Q`-continuous cohomology of `B`.  (`port-source` stated this as a
natural isomorphism of functors `res φ ⋙ continuousCohomology k P n ≅ continuousCohomology k Q n`;
upstream `continuousCohomology n` is an `abbrev` on objects, so the statement is object-level and
the naturality is `continuousCohomologyHomogeneousCochainsPull_naturality` passed through
`homologyMap`.) -/
-- blueprint.tex sec:profinite-cohom (continuous cohomology is a group functor up to iso)
noncomputable def continuousCohomologyResNatIso (φ : P ≃ₜ* Q) (n : ℕ) (B : TopRep.{u} k Q) :
    continuousCohomology n (res ((contHom φ : P →ₜ* Q) : P →* Q) B) ≅ continuousCohomology n B :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    (continuousCohomologyHomogeneousCochainsPull φ B)

/-- The cochain-level transport of a coefficient iso `e : A ≅ res φ B` along `φ : P ≃ₜ* Q`. -/
-- blueprint.tex sec:profinite-cohom (transport of the cochain complex along a group + coeff iso)
noncomputable def continuousCohomologyCochainsTransport (φ : P ≃ₜ* Q) {A : TopRep.{u} k P}
    {B : TopRep.{u} k Q} (e : A ≅ res ((contHom φ : P →ₜ* Q) : P →* Q) B) :
    homogeneousCochains A ≅ homogeneousCochains B where
  hom := ContinuousCohomology.cochainsMap (contHom φ.symm)
    ((resFunctor ((contHom φ.symm : Q →ₜ* P) : Q →* P)).map e.hom ≫
      (continuousCohomologyResRoundTrip φ B).hom)
  inv := ContinuousCohomology.cochainsMap (contHom φ) e.inv
  hom_inv_id := by
    rw [← ContinuousCohomology.cochainsMap_comp, ← ContinuousCohomology.cochainsMap_id A]
    refine ContinuousCohomology.cochainsMap_congr
      (ContinuousMonoidHom.ext fun x => φ.symm_apply_apply x) ?_
    ext x
    have h := congrArg (fun f : A ⟶ A => TopRep.Hom.hom f x) e.hom_inv_id
    exact h
  inv_hom_id := by
    rw [← ContinuousCohomology.cochainsMap_comp, ← ContinuousCohomology.cochainsMap_id B]
    refine ContinuousCohomology.cochainsMap_congr
      (ContinuousMonoidHom.ext fun y => φ.apply_symm_apply y) ?_
    ext x
    have h := congrArg
      (fun f : res ((contHom φ : P →ₜ* Q) : P →* Q) B ⟶ res ((contHom φ : P →ₜ* Q) : P →* Q) B =>
        TopRep.Hom.hom f x) e.inv_hom_id
    exact h

/-- **Object-level continuous-cohomology transport along `φ : P ≃ₜ* Q`.**  Given a compatible
coefficient isomorphism `e : A ≅ res φ B` — the "equivariant module iso `A ≅ B ∘ φ`" of the
deliverable — there is an induced isomorphism `Hⁿ_cont(P, A) ≅ Hⁿ_cont(Q, B)`.

`@[implicit_reducible]`: a transparent wrapper — the `mapIso` of the homology functor at the known
`continuousCohomologyCochainsTransport φ e`. -/
-- blueprint.tex sec:profinite-cohom (transport of Hⁿ_cont along a group + coefficient iso)
@[implicit_reducible]
noncomputable def continuousCohomologyTransport (φ : P ≃ₜ* Q) (n : ℕ) {A : TopRep.{u} k P}
    {B : TopRep.{u} k Q} (e : A ≅ res ((contHom φ : P →ₜ* Q) : P →* Q) B) :
    continuousCohomology n A ≅ continuousCohomology n B :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (continuousCohomologyCochainsTransport φ e)

/-- **The cochain-level transport factors through the group transport**: it is the coefficient
map `e.hom` (a `cochainsMap` along the identity) followed by
`continuousCohomologyHomogeneousCochainsPull φ B`. -/
-- blueprint.tex sec:profinite-cohom (transport = coefficient map, then group transport)
lemma continuousCohomologyCochainsTransport_hom (φ : P ≃ₜ* Q) {A : TopRep.{u} k P}
    {B : TopRep.{u} k Q} (e : A ≅ res ((contHom φ : P →ₜ* Q) : P →* Q) B) :
    (continuousCohomologyCochainsTransport φ e).hom =
      ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id P) e.hom ≫
        (continuousCohomologyHomogeneousCochainsPull φ B).hom := by
  have h := ContinuousCohomology.cochainsMap_comp (ContinuousMonoidHom.id P) (contHom φ.symm)
    (X := A) e.hom (continuousCohomologyResRoundTrip φ B).hom
  rw [continuousCohomologyHomogeneousCochainsPull_hom, ← h, continuousCohomologyCochainsTransport]
  exact ContinuousCohomology.cochainsMap_congr (ContinuousMonoidHom.ext fun _ => rfl)
    (by ext x; rfl)

/-- **The transport factors as `port-source` defined it**: `mapIso e ≪≫ ResNatIso.app B`, i.e.
the coefficient map `e.hom` on continuous cohomology followed by
`continuousCohomologyResNatIso φ n B`.  Consumers that unfolded `continuousCohomologyTransport`
expecting that factorisation rewrite with this lemma instead. -/
-- blueprint.tex sec:profinite-cohom (transport = coefficient map, then group transport)
lemma continuousCohomologyTransport_hom (φ : P ≃ₜ* Q) (n : ℕ) {A : TopRep.{u} k P}
    {B : TopRep.{u} k Q} (e : A ≅ res ((contHom φ : P →ₜ* Q) : P →* Q) B) :
    (continuousCohomologyTransport φ n e).hom =
      ContinuousCohomology.map (ContinuousMonoidHom.id P) e.hom n ≫
        (continuousCohomologyResNatIso φ n B).hom := by
  rw [continuousCohomologyTransport, continuousCohomologyResNatIso, Functor.mapIso_hom,
    Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map,
    HomologicalComplex.homologyFunctor_map, continuousCohomologyCochainsTransport_hom,
    HomologicalComplex.homologyMap_comp]

/-!
## Group-side naturality of the transport along a commuting square

The transport is natural in the coefficient
(`continuousCohomologyHomogeneousCochainsPull_naturality`).  The lemma below supplies the missing
*group-side* naturality: transport isos intertwine the two group-pullbacks along a commuting
square of continuous group homomorphisms.  It is stated at the cochain level; a one-line
`homologyMap` corollary gives the continuous-cohomology version.
-/

section GroupSquare

variable {PU QU PV QV : Type u}
  [Group PU] [TopologicalSpace PU] [IsTopologicalGroup PU]
  [Group QU] [TopologicalSpace QU] [IsTopologicalGroup QU]
  [Group PV] [TopologicalSpace PV] [IsTopologicalGroup PV]
  [Group QV] [TopologicalSpace QV] [IsTopologicalGroup QV]

/-- The coefficient identification `B ∘ φU ∘ p = B ∘ q ∘ φV` supplied by a commuting square of
continuous group homomorphisms: the identity on vectors, equivariant by the square.  (This
replaces the `eqToHom (congrArg …)` of `port-source`, which forced an `HEq`/`conj_eqToHom_iff_heq`
step in the proof of the square.)

`@[implicit_reducible]`: a transparent wrapper — `ofHom` of `ContinuousLinearMap.id` on the
carrier of `B`, the only content being the `Prop`-valued equivariance side goal, so the square
below does not pay a transparency seam for it. -/
-- blueprint.tex foundations:res-sylow (the coefficient sides of the group square agree)
@[implicit_reducible]
noncomputable def resSquareCoeff (φU : PU ≃ₜ* QU) (φV : PV ≃ₜ* QV)
    (p : PV →ₜ* PU) (q : QV →ₜ* QU)
    (hsq : (contHom φU).comp p = q.comp (contHom φV)) (B : TopRep.{u} k QU) :
    res ((p : PV →* PU)) (res ((contHom φU : PU →ₜ* QU) : PU →* QU) B) ⟶
      res ((contHom φV : PV →ₜ* QV) : PV →* QV) (res ((q : QV →* QU)) B) :=
  ofHom ⟨ContinuousLinearMap.id k B.V, fun g => by
    ext x
    simpa using congrArg (fun ψ => B.ρ (ψ g) x) hsq⟩

/-- **Group-side naturality of the continuous-cohomology transport along a commuting square of
continuous group homomorphisms.**  Given topological group isomorphisms `φU : PU ≃ₜ* QU`,
`φV : PV ≃ₜ* QV` and continuous group homs `p : PV →ₜ* PU`, `q : QV →ₜ* QU` with
`φU ∘ p = q ∘ φV`, the two group-pullbacks (along `p` on the `P`-side, along `q` on the `Q`-side)
are intertwined by the transport isos.

Upstream both the transports and the pullbacks are `ContinuousCohomology.cochainsMap`, so the
proof is: merge each side into a single `cochainsMap` (`cochainsMap_comp`), then compare the two
composite group homs (`φU.symm ∘ q = p ∘ φV.symm`, the square transported to the inverses) and
the two coefficient maps, which are both the identity (`cochainsMap_congr`).  `port-source` spent
≈60 lines here because its two sides were built from different encodings of the same map. -/
-- blueprint.tex foundations:res-sylow (group-side naturality of continuous-cohomology transport)
lemma continuousCohomologyHomogeneousCochainsPull_square (φU : PU ≃ₜ* QU) (φV : PV ≃ₜ* QV)
    (p : PV →ₜ* PU) (q : QV →ₜ* QU)
    (hsq : (contHom φU).comp p = q.comp (contHom φV)) (B : TopRep.{u} k QU) :
    (continuousCohomologyHomogeneousCochainsPull φU B).hom ≫
        ContinuousCohomology.cochainsMap q (𝟙 (res ((q : QV →* QU)) B)) =
      ContinuousCohomology.cochainsMap p (resSquareCoeff φU φV p q hsq B) ≫
        (continuousCohomologyHomogeneousCochainsPull φV (res ((q : QV →* QU)) B)).hom := by
  have hinv : (contHom φU.symm).comp q = p.comp (contHom φV.symm) :=
    ContinuousMonoidHom.ext fun y => by
      have h := DFunLike.congr_fun hsq (φV.symm y)
      simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply] at h ⊢
      have h2 : φU (p (φV.symm y)) = q y := h.trans (congrArg q (φV.apply_symm_apply y))
      rw [← h2]
      exact φU.symm_apply_apply _
  rw [continuousCohomologyHomogeneousCochainsPull_hom,
    continuousCohomologyHomogeneousCochainsPull_hom,
    ← ContinuousCohomology.cochainsMap_comp, ← ContinuousCohomology.cochainsMap_comp]
  refine ContinuousCohomology.cochainsMap_congr hinv ?_
  ext x
  rfl

end GroupSquare

end ContinuousCohomology
