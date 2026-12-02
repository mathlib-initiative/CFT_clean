/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift

public import CFT.RepresentationTheory.Homological.TateCohomology.Corestriction

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.RestrictedStandardComplex

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridgeCoind

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroUnitBridge

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Homological.Resolution
public import Mathlib.RepresentationTheory.Rep.Res
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import CFT.RepresentationTheory.Homological.ContCohomology.TateCohomologyZero


/-!
# Foundations: restriction and corestriction over the complete standard resolution

This module is the landing site for the two `build` nodes that put the
change-of-group maps onto the full Tate range (`n ∈ ℤ`), both of which rest on
the *complete standard resolution* `X_•(G, ℤ)` of `foundations:tate-def`
(Mathlib's `tateComplex`):

* `foundations:restr-complete` — restriction of a complete resolution is
  complete. For finite `G`, `H ⊆ G`, the complete standard `ℤ[G]`-resolution
  `X_•(G, ℤ)` restricted along `ℤ[H] ↪ ℤ[G]` is again a complete
  `ℤ[H]`-resolution of `ℤ` (degreewise finitely generated `ℤ[H]`-free, `ℤ`-split
  contracting homotopy, norm-seam `∂₀`); hence it computes `Ĥ•(H, -)`.
  -- blueprint.tex foundations:restr-complete (Lemma 1.19)

* `foundations:tate-cor-res` — the Tate restriction `res^G_H : Ĥⁿ(G,A) → Ĥⁿ(H,A)`
  and corestriction `cor^H_G : Ĥⁿ(H,A) → Ĥⁿ(G,A)` for all `n ∈ ℤ`, satisfying
  `cor ∘ res = [G:H]` (all `n`), `res ∘ cor = N_{G/H}` for normal `H`, agreement
  with the ordinary `res, cor` of `foundations:res` / `foundations:cor` for
  `n ≥ 1`, and commutation with the Tate connecting map `δ`.
  -- blueprint.tex foundations:tate-cor-res (Prop. 1.20)

## The restricted Hom-complex `Hom_H(X_•(G), A)` (this file, `foundations-10-1-1`)

The definitional crux of both nodes is the *`H`-restricted Hom-complex*
`Hom_H(X_•(G), A)` — the `H`-equivariant cochains on the complete standard
`G`-resolution `X_•(G, ℤ)`, i.e. `Hom_H(Res^G_H X_•(G), Res^G_H A)`.  Mathlib
exposes `tateComplex M : CochainComplex (ModuleCat R) ℤ` only as
`Hom_G(X_•(G), M)`; neither the resolution `X_•(G)` nor any `H`-restricted
Hom-complex is an exposed object.

We realise `Hom_H(X_•(G), A)` **faithfully** — with exactly the differentials of
`X_•(G)` and `H`-equivariant maps — using the restriction/coinduction adjunction
`Res^G_H ⊣ Coind^{↥H}_G` of `Mathlib.RepresentationTheory.Coinduced`
(`Rep.resCoindAdjunction`, `Rep.resCoindHomEquiv`).  For every `ℤ[G]`-module
`X_n` there is a natural isomorphism of abelian groups (the standard adjunction
between restriction of scalars along `ℤ[H] ↪ ℤ[G]` and coinduction
`Coind = Hom_{ℤ[H]}(ℤ[G], -)`)
`Hom_H(Res^G_H X_n, Res^G_H A) ≅ Hom_G(X_n, Coind^{↥H}_G (Res^G_H A))`,
natural — hence a chain isomorphism — in `X_n`.  Therefore

  `Hom_H(X_•(G), A) ≅ Hom_G(X_•(G), Coind (Res A)) = tateComplex (Coind (Res A))`,

and we *define* the restricted Hom-complex as the right-hand `tateComplex`.  This
is the same complex the blueprint uses in the Shapiro argument
(`Hom_G(X_n, Ind^H_G A) ≅ Hom_H(Res X_n, A)`), consuming Mathlib's
`Rep.coind` and `Rep.resCoindAdjunction` rather than re-deriving them; see
`blueprint.tex foundations:shapiro` (Prop. 1.18) and
`foundations:restr-complete` (Lemma 1.19).

The chain-level operators of `foundations:tate-cor-res` are then:

* **restriction** `res : Hom_G(X_•, A) → Hom_H(X_•, A)` (a `G`-equivariant
  cochain is `H`-equivariant): the `tateComplex`-image of the adjunction unit
  `η_A : A → Coind (Res A)`, matching restriction under the displayed
  isomorphism.
* **corestriction** `cor = N_{G/H} : Hom_H(X_•, A) → Hom_G(X_•, A)` via right
  coset representatives, `(cor x)(g_0,…,g_n) = Σ_{c ∈ H\G} c̄⁻¹ · x(c̄ g_0,…)`:
  the `tateComplex`-image of the finite-index trace map `Coind (Res A) → A`.
  This trace map is genuinely `build` (Mathlib provides `Rep.coind` and the
  adjunction unit, but no finite-index trace/norm `Coind → id`); it is filed as
  `foundations-10-1-1-1` and consumed here once available.

## Downstream decomposition

* `foundations-10-1-1` (this file) — the restricted Hom-complex and the
  chain-level `res` / `cor` operators.
* `foundations-10-1-2` — completeness of `Res^G_H X_•` (degreewise f.g.
  `ℤ[H]`-free, `ℤ`-split contracting homotopy, `ℤ[H]`-linear norm seam `∂₀`).
* `foundations-10-1-3` — resolution-independence: `Res^G_H X_•` is
  chain-homotopy-equivalent to `X_•(H, ℤ)` and computes `Ĥ•(H, -)`; `H = 1`
  recovers `Ĥⁿ(1, A) = 0`.
* `foundations-10-2` — the Tate `res` / `cor` on `Ĥⁿ` for all `n ∈ ℤ` and the
  four properties (`cor∘res=[G:H]`, `res∘cor=N_{G/H}`, `n≥1` agreement,
  `δ`-commuting), built from the operators here.
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

attribute [local instance] Fintype.ofFinite in
/-- The **`H`-restricted Hom-complex** `Hom_H(X_•(G), A)` of the complete
standard resolution `X_•(G, ℤ)` (`foundations:tate-def`): the `H`-equivariant
cochains on `X_•(G)` with coefficients in `A` restricted to `H`.

It is realised faithfully — with exactly the differentials of `X_•(G)` — via the
restriction/coinduction adjunction `Res^G_H ⊣ Coind^{↥H}_G`: for every degree,
`Hom_H(Res X_n, Res A) ≅ Hom_G(X_n, Coind (Res A))` naturally in `X_n`, so the
restricted complex is `Hom_G(X_•(G), Coind (Res A)) = tateComplex (Coind (Res A))`.

This is the definitional crux from which `foundations:restr-complete` and the
chain-level `res` / `cor` of `foundations:tate-cor-res` are built. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
noncomputable def restrictedTateComplex (A : Rep k G) (H : Subgroup G) :
    CochainComplex (ModuleCat k) ℤ :=
  tateComplex (Rep.coind H.subtype (Rep.res H.subtype A))

-- Transparent wrapper: `tateComplex` applied to the known coinduced representation.
attribute [implicit_reducible] restrictedTateComplex

attribute [local instance] Fintype.ofFinite in
/-- The chain-level **restriction** `res^G_H : Hom_G(X_•(G), A) → Hom_H(X_•(G), A)`:
a `G`-equivariant cochain on `X_•(G)` is in particular `H`-equivariant.

Under the adjunction isomorphism realising `restrictedTateComplex`, this is the
`tateComplex`-image of the unit `η_A : A → Coind^{↥H}_G (Res^G_H A)` of the
adjunction `Res^G_H ⊣ Coind^{↥H}_G`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — chain-level restriction
noncomputable def restrictedRes (A : Rep k G) (H : Subgroup G) :
    tateComplex A ⟶ restrictedTateComplex A H :=
  tateComplex.map ((Rep.resCoindAdjunction k H.subtype).unit.app A)

-- PORT (PORT_STANDARD.md §3 rule 3, tasks/port-profinitecohomology-l02-4): transparent
-- wrapper — `tateComplex.map` of the `Res ⊣ Coind` unit.
attribute [implicit_reducible] restrictedRes

attribute [local instance] Fintype.ofFinite in
/-- On Tate cohomology, the chain-level restriction is the Tate-cohomology functor applied to
the `Res ⊣ Coind` unit: `H^n(restrictedRes A H) = Ĥⁿ(η_A)`.  API lemma for `restrictedRes`
(its definition read through Mathlib's `tateCohomologyFunctor`), mirror of
`homologyMap_restrictedCor`, so that consumers rewrite instead of restating the goal. -/
lemma homologyMap_restrictedRes (A : Rep k G) (H : Subgroup G) (n : ℤ) :
    HomologicalComplex.homologyMap (restrictedRes A H) n
      = (_root_.tateCohomologyFunctor n).map ((Rep.resCoindAdjunction k H.subtype).unit.app A) :=
  rfl

/-- The finite-index **trace** (norm) map `Coind^{↥H}_G (Res^G_H A) → A`,
dual to the adjunction unit.  On the underlying `H`-equivariant functions it is
the sum over a set of right coset representatives `c̄ ∈ H\G`,
`f ↦ Σ_{c ∈ H\G} c̄⁻¹ · f(c̄)`, which is independent of the chosen
representatives and `G`-equivariant.  For finite `G` this realises the standard
isomorphism `Coind ≅ Ind` composed with the induced-module trace.

Mathlib provides `Rep.coind` and the adjunction unit but no such finite-index
trace `Coind → id`; it is constructed here as a genuine `build` piece.

We realise the coset sum with a *fixed* transversal — one canonical
representative `q.out` per right coset `q ∈ H\G` (`Quotient.out` of the right
coset space `Quotient (QuotientGroup.rightRel H)`). This makes the underlying
linear map manifestly `k`-linear (a finite sum of linear maps in `f`), so no
separate well-definedness obligation is needed for the *definition*.
Independence of the chosen representatives is then exactly what powers the
`G`-equivariance proof below (the coset-permutation reindexing). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — coset-sum trace map N_{G/H}
noncomputable def coindResTrace (A : Rep k G) (H : Subgroup G) :
    Rep.coind H.subtype (Rep.res H.subtype A) ⟶ A := by
  classical
  -- The right coset space `H\G` is finite since `G` is.
  letI : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
  set σ := (Rep.res H.subtype A).ρ with hσ
  -- The coset-sum linear map `f ↦ Σ_{c ∈ H\G} c̄⁻¹ · f(c̄)` over the fixed
  -- transversal `{ q.out }`.
  refine Rep.homEquiv.symm
    (LinearMap.intertwiningMap_of_isIntertwiningMap
      (Representation.coind H.subtype σ) A.ρ
      (∑ q : Quotient (QuotientGroup.rightRel H),
        A.ρ (q.out)⁻¹ ∘ₗ LinearMap.proj (R := k) q.out ∘ₗ (σ.coindV H.subtype).subtype)
      ?_)
  -- `G`-equivariance: `T (g • f) = A.ρ g (T f)`.
  intro g v
  -- Value of the coset-sum map, unfolded.
  have hval : ∀ (w : σ.coindV H.subtype),
      (∑ q : Quotient (QuotientGroup.rightRel H),
        A.ρ (q.out)⁻¹ ∘ₗ LinearMap.proj (R := k) q.out ∘ₗ (σ.coindV H.subtype).subtype) w
        = ∑ q : Quotient (QuotientGroup.rightRel H), A.ρ (q.out)⁻¹ (w.val q.out) := by
    intro w
    simp [LinearMap.sum_apply]
  rw [hval, hval, map_sum]
  -- The `G`-action on `coind` is right translation: `(g • v)(x) = v(x * g)`.
  have hact : ∀ q : Quotient (QuotientGroup.rightRel H),
      (((Representation.coind H.subtype σ) g) v).val q.out = v.val (q.out * g) := fun _ => rfl
  -- The coset permutation `⟦x⟧ ↦ ⟦x * g⟧` on `H\G`.
  let e : Quotient (QuotientGroup.rightRel H) ≃ Quotient (QuotientGroup.rightRel H) :=
    { toFun := fun q => Quotient.liftOn q (fun x => Quotient.mk _ (x * g)) (by
        intro a b hab
        refine Quotient.sound ?_
        exact QuotientGroup.rightRel_apply.mpr
          (by simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp hab))
      invFun := fun q => Quotient.liftOn q (fun x => Quotient.mk _ (x * g⁻¹)) (by
        intro a b hab
        refine Quotient.sound ?_
        exact QuotientGroup.rightRel_apply.mpr
          (by simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp hab))
      left_inv := by
        rintro q; induction q using Quotient.inductionOn with | _ a =>
        simp [mul_assoc]
      right_inv := by
        rintro q; induction q using Quotient.inductionOn with | _ a =>
        simp [mul_assoc] }
  have he : ∀ q : Quotient (QuotientGroup.rightRel H),
      e q = Quotient.mk _ (q.out * g) := by
    intro q
    conv_lhs => rw [← q.out_eq]
    rfl
  -- Reindex the right-hand sum along `e`.
  rw [← Equiv.sum_comp e
    (fun p : Quotient (QuotientGroup.rightRel H) => A.ρ g (A.ρ (p.out)⁻¹ (v.val p.out)))]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [hact q]
  -- Relate `q.out * g` to the chosen representative of its coset `e q`.
  have hmk : Quotient.mk (QuotientGroup.rightRel H) ((e q).out)
      = Quotient.mk _ (q.out * g) := by
    rw [(e q).out_eq, he]
  have hrel : ((q.out * g) * ((e q).out)⁻¹) ∈ H :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact hmk)
  set hh : H := ⟨(q.out * g) * ((e q).out)⁻¹, hrel⟩ with hhh
  have hfac : (hh : G) * (e q).out = q.out * g := by
    simp [hhh, mul_assoc]
  -- Use `H`-equivariance of `v` to move the twist onto `A`.
  have hmemv : v.val ((hh : G) * (e q).out) = A.ρ (hh : G) (v.val (e q).out) := by
    -- v4.37.0-rc1: `Representation.mem_coindV` now takes `φ`/`σ`/`f` implicitly (it is `Iff.rfl`);
    -- the carrier is inferred from `v.property`.
    have := Representation.mem_coindV.1 v.property hh (e q).out
    simpa [hσ, Rep.coe_res_obj_ρ'] using this
  rw [hfac] at hmemv
  -- Both sides are `A.ρ (g * (e q).out⁻¹) (v.1 (e q).out)`.
  rw [hmemv, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
  congr 2
  have hcoe : (hh : G) = q.out * g * ((e q).out)⁻¹ := rfl
  rw [hcoe]
  group

/-- **The underlying linear map of `coindResTrace` is the coset sum** — the API lemma at the
definition's intended unfolding point (`rfl`), so that consumers never have to unfold the
`by classical … refine`-built trace themselves (PORT_STANDARD.md §3 rule 2 / rule 3,
tasks/port-profinitecohomology-l01-6-1).  The sum is stated *unapplied*, which is exactly the
form that is definitional; consumers get the value on an element by `LinearMap.sum_apply`. -/
lemma coindResTrace_hom_toLinearMap (A : Rep k G) (H : Subgroup G) :
    letI : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
    (coindResTrace A H).hom.toLinearMap
      = ∑ q : Quotient (QuotientGroup.rightRel H),
          A.ρ (q.out)⁻¹ ∘ₗ LinearMap.proj (R := k) q.out ∘ₗ
            (((Rep.res H.subtype A).ρ).coindV H.subtype).subtype :=
  rfl

/-- The value of the coset-sum trace `coindResTrace` on an element of the coinduced module:
`f ↦ Σ_{c ∈ H\G} c̄⁻¹ · f(c̄)`, stated for the `IntertwiningMap` coercion
`(coindResTrace A H).hom v` that consumers meet.  Companion to `coindResTrace_hom_toLinearMap`;
together they are the API that replaces unfolding the definition. -/
lemma coindResTrace_hom_apply (A : Rep k G) (H : Subgroup G)
    (v : (((Rep.res H.subtype A).ρ).coindV H.subtype)) :
    letI : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
    (coindResTrace A H).hom v
      = ∑ q : Quotient (QuotientGroup.rightRel H), A.ρ (q.out)⁻¹ (v.val q.out) := by
  show (coindResTrace A H).hom v = _
  rw [← Representation.IntertwiningMap.toLinearMap_apply, coindResTrace_hom_toLinearMap,
    LinearMap.sum_apply]
  simp

attribute [local instance] Fintype.ofFinite in
/-- The chain-level **corestriction** `cor^H_G = N_{G/H} : Hom_H(X_•(G), A) →
Hom_G(X_•(G), A)` of `foundations:tate-cor-res`.  On cochains it is the
right-coset sum `(cor x)(g_0,…,g_n) = Σ_{c ∈ H\G} c̄⁻¹ · x(c̄ g_0,…,c̄ g_n)`.

Under the adjunction isomorphism realising `restrictedTateComplex`, this is the
`tateComplex`-image of the finite-index trace map `coindResTrace`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — chain-level corestriction
noncomputable def restrictedCor (A : Rep k G) (H : Subgroup G) :
    restrictedTateComplex A H ⟶ tateComplex A :=
  tateComplex.map (coindResTrace A H)

-- PORT (PORT_STANDARD.md §3 rule 3 / §5, tasks/port-profinitecohomology-l01-6-1): transparent
-- wrapper — the functor image `tateComplex.map` of one known map.
attribute [implicit_reducible] restrictedCor

attribute [local instance] Fintype.ofFinite in
/-- On Tate cohomology, the chain-level corestriction is the Tate-cohomology functor applied to
the coset-sum trace: `H^n(restrictedCor A H) = Ĥⁿ(coindResTrace A H)`.  API lemma for
`restrictedCor` (its definition read through Mathlib's `tateCohomologyFunctor`), so that consumers
rewrite instead of restating the goal. -/
lemma homologyMap_restrictedCor (A : Rep k G) (H : Subgroup G) (n : ℤ) :
    HomologicalComplex.homologyMap (restrictedCor A H) n
      = (_root_.tateCohomologyFunctor n).map (coindResTrace A H) :=
  rfl

/-- **Module-naturality of the coset-sum trace `coindResTrace`**
(`foundations:tate-cor-res`, Prop. 1.20).  The finite-index trace
`coindResTrace : Coind(Res A) ⟶ A` is a natural transformation `Coind ∘ Res ⟹ id`:
for every `ψ : A ⟶ B`,
`Coind(Res ψ) ≫ coindResTrace B = coindResTrace A ≫ ψ`.  On the coset-sum
formula `f ↦ Σ_{c ∈ H\G} c̄⁻¹ · f(c̄)` this is `G`-equivariance of `ψ`
(`Rep.hom_comm_apply`) applied termwise, since `Coind(Res ψ)` postcomposes by `ψ`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — naturality of the trace in A
lemma coindResTrace_naturality {A B : Rep k G} (ψ : A ⟶ B) (H : Subgroup G) :
    (Rep.coindFunctor k H.subtype).map ((Rep.resFunctor H.subtype).map ψ)
        ≫ coindResTrace B H
      = coindResTrace A H ≫ ψ := by
  classical
  let : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun w => ?_))
  simp only [Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply]
  rw [coindResTrace_hom_apply B, coindResTrace_hom_apply A, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Rep.coindFunctor_map, Rep.hom_ofHom, Representation.coe_coindMap_apply_apply]
  exact (Rep.hom_comm_apply ψ (q.out)⁻¹ (w.val q.out)).symm

/-! ## Completeness of the restricted standard resolution `Res^G_H X_.(G)`

(`foundations-10-1-2`).  The blueprint's complete standard resolution
`X_.(G, Z)` has positive part the *standard resolution* `X_n = Z[G^{n+1}]`
(Mathlib `Rep.standardComplex`) and dual negative part, glued along the
`G`-norm seam.  Lemma 1.19 asserts that restriction of scalars along
`Z[H] -> Z[G]` preserves the three ingredients of completeness in the sense of
`foundations:tate-def`.  Mathlib exposes the *positive part* as the honest
chain-complex object `Rep.standardComplex k G : ChainComplex (Rep k G) N`; its
restriction along `H.subtype` is the object we prove the ingredients for.
-/

omit [Finite G] in
/-- **Ingredient 2 -- acyclic with a `Z`-split contracting homotopy.**  As a
complex of `k`-modules (forgetting the group action), `Res^G_H X_.(G)` is
homotopy equivalent to `k` concentrated in degree `0`; the contracting homotopy
is `k`-linear (equivalently `Z`-linear over `Z`) and hence *scalar-independent*,
so it survives restriction of scalars unchanged.  This is exactly Mathlib's
`Rep.standardComplex.forget2ToModuleCatHomotopyEquiv` transported across the
identification `forget2 . Res = forget2` (restriction does not change the
underlying `k`-module complex or its differentials). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -- Z-split contracting homotopy
theorem restrictedStandardComplex_zsplit_acyclic (H : Subgroup G) :
    Nonempty (HomotopyEquiv
      (((forget₂ (Rep k H) (ModuleCat k)).mapHomologicalComplex _).obj
        (restrictedStandardComplex H))
      ((ChainComplex.single₀ (ModuleCat k)).obj
        ((forget₂ (Rep k H) (ModuleCat k)).obj (Rep.trivial k H k)))) :=
  -- The underlying `k`-module complex of `Res^G_H X_.(G)` is *definitionally* the
  -- underlying `k`-module complex of `X_.(G)` itself: `forget₂ (Rep k H) _` after
  -- `resFunctor H.subtype` returns the same `k`-modules and differentials as
  -- `forget₂ (Rep k G) _` (restriction of scalars leaves the underlying `k`-module
  -- and maps unchanged), and `(forget₂ _).obj (Rep.trivial k H k) = k`.  Hence the
  -- scalar-independent contracting homotopy of Mathlib's
  -- `standardComplex.forget₂ToModuleCatHomotopyEquiv k G` transports verbatim.
  -- `Fintype G` is not used for this ingredient.
  ⟨Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv k G⟩

attribute [local instance] Fintype.ofFinite in
/-- **Ingredient 3 -- the norm seam.**  In the complete resolution the
positive part is glued to its dual negative part by the seam differential
`d0 = mu . eps`, the `G`-norm `N_G`.  In Mathlib's `tateComplex` this seam is
`Rep.tateNorm`, and for the restricted Hom-complex
`restrictedTateComplex A H = tateComplex (Coind (Res A))` (from
`foundations-10-1-1`) the seam is literally the Tate norm of the coinduced
module.  The norm map is defined by `k`-basis formulas (`a |-> eps(a) . N`) that
do not refer to the ring of scalars, so it stays `Z[H]`-linear -- here it is
already a morphism in `ModuleCat k`.  This identification is definitional
(`tateComplex_d_neg_one`). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -- norm seam = N_G, Z[H]-linear
theorem restrictedTateComplex_seam (A : Rep k G) (H : Subgroup G) :
    (restrictedTateComplex A H).d (-1) 0 =
      Rep.tateNorm (Rep.coind H.subtype (Rep.res H.subtype A)) :=
  tateComplex_d_neg_one _

/-! ## Resolution-independence conclusion (`foundations-10-1-3`)

With the restricted Hom-complex (`foundations-10-1-1`) and the three
completeness ingredients (`foundations-10-1-2`) in hand, Lemma 1.19 concludes
by *resolution-independence* of Tate cohomology: since `Res^G_H X_.(G)` is a
complete `Z[H]`-resolution of `Z`, it is chain-homotopy-equivalent (over
`Z[H]`) to the complete standard resolution `X_.(H, Z)` of `foundations:tate-def`
(Mathlib's `tateComplex` for `H`).  Hence the two Hom-complexes have isomorphic
cohomology and both compute `Th n H A`.  The `H = 1` case recovers the vanishing
`Th n 1 A = 0` (the F1 fact). -/

attribute [local instance] Fintype.ofFinite in
/-- **Tate cohomology Shapiro / resolution-independence core**
(`foundations:restr-complete`, Lemma 1.19, abstract core).  For finite `G`, a
subgroup `H ⊆ G` (with `↥H` finite), an `H`-module `B` and `n : ℤ`, the Tate
cohomology over `G` of the coinduced module `coind H.subtype B` is isomorphic to
the Tate cohomology over `H` of `B`, in every degree `n ∈ ℤ`:
`Ĥⁿ(G, Coind^{↥H}_G B) ≅ Ĥⁿ(H, B)`.

This is the abstract engine behind `restrictedTateComplexHomologyIso`: recall
`restrictedTateComplex A H = tateComplex (coind H.subtype (Rep.res H.subtype A))`
and `_root_.tateCohomology X n = (tateComplex X).homology n`, so the
resolution-independence bridge is exactly this isomorphism instantiated at
`B := Rep.res H.subtype A`.

Two routes (see task `foundations-10-1-3-1-1`): (i) resolution-independence —
`Res^G_H X_•(G)` and `X_•(H)` are both complete `ℤ[H]`-resolutions of `ℤ`
(completeness ingredients from `foundations-10-1-2`), hence `ℤ[H]`-linearly
chain-homotopy-equivalent, so the two Hom-complexes have isomorphic homology;
(ii) direct Tate-Shapiro — glue Mathlib's `groupCohomology.coindIso` (positive
degrees) to its group-homology dual across the norm seam.  The proof is a
substantial greenfield build, deferred to its grandchildren. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -- Tate-Shapiro core
noncomputable def tateCohomologyCoindIso {H : Subgroup G} [Finite ↥H]
    (B : Rep k ↥H) (n : ℤ) :
    _root_.tateCohomology (Rep.coind H.subtype B) n ≅ _root_.tateCohomology B n :=
  -- `Ĥⁿ(G, Coind B) = (tateComplex (Coind B)).homology n`, transported through the
  -- coinduced Tate/restricted-Hom bridge to the `Hom_H(-, B)`-complex over the
  -- *restricted* complete standard resolution `P := Res^G_H X_•(G)`, then across
  -- the abstract complete-resolution homology-transport iso to the same complex
  -- over the *standard* complete resolution `Q := X_•(↥H)`, and finally back
  -- through the standard Tate bridge to `Ĥⁿ(H, B) = (tateComplex B).homology n`.
  by
    -- Use `letI` (not `haveI`) so the supplied `Classical.decEq` instances are
    -- delta/zeta-transparent: `tateCohomologyCoindIso_hom_factors` pins the *same*
    -- `Classical.decEq` instances via `letI`, so unfolding this def and comparing
    -- against the lemma's RHS records byte-identical (reducible) instance terms and
    -- the factorisation closes by a cheap `rfl` (foundations-10-1-3-1-1-3-3-1);
    -- an opaque `haveI` fvar would force the kernel to whnf-reconcile it.
    -- Pin only `DecidableEq G := Classical.decEq G`; `DecidableEq ↥H` is left to
    -- instance resolution (derived from `DecidableEq G`) so it agrees with the
    -- `↥H`-instance used by `tateCohomologyCoindIso_naturality_aux` downstream.
    letI : DecidableEq G := Classical.decEq G
    -- Build the iso directly from `HomologicalComplex.homologyMapIso` (whose `.hom`
    -- is *definitionally* `homologyMap _.hom n`, target `_.homology n`) rather than
    -- `(homologyFunctor _).mapIso` (target `(homologyFunctor _).obj _`).  This makes
    -- the coinduced/standard factors, the `homologyIsoOp` seam, and the downstream
    -- δ-facts (`tateComplexCoindHomIso_comp_δ`) all speak of `_.homology n` in the
    -- *same* shape, so the factorisation lemma `hiso` below closes by a cheap `rfl`
    -- (foundations-10-1-3-1-1-3-3-1) instead of an unguided cross-shape whnf blow-up.
    exact
      HomologicalComplex.homologyMapIso (tateComplexCoindHomIso B) n ≪≫
        CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
            (completeStandardResolutionRestricted (k := k) H)
            (completeStandardResolution k ↥H) n ≪≫
        (HomologicalComplex.homologyMapIso (tateComplexStandardHomIso B) n).symm

-- PORT (PORT_STANDARD.md §3 rule 3 / §5, tasks/port-profinitecohomology-l01-6-1): transparent
-- wrapper — the body is a `≪≫`-composite of three already-named isomorphisms
-- (`homologyMapIso (tateComplexCoindHomIso B)`, `CompleteResolution.homologyIsoOp`,
-- `(homologyMapIso (tateComplexStandardHomIso B)).symm`) under a delta-transparent `letI`
-- pinning `Classical.decEq G`; no case split, no proof obligation is hidden in it.  Tagging it
-- lets the degree-`0` consumers read off the factorisation at `.implicit` transparency instead
-- of declaring a seam each.
attribute [implicit_reducible] tateCohomologyCoindIso

attribute [local instance] Fintype.ofFinite in
/-- **Three-factor form of the Tate-Shapiro / resolution-independence bridge**
(`foundations:restr-complete`, Lemma 1.19).  `tateCohomologyCoindIso` is, by
construction, `homologyMap` of the coinduced Tate/restricted-Hom bridge, then the
complete-resolution homology transport `CompleteResolution.homologyIsoOp`, then
`homologyMap` of the inverse standard Tate bridge.  Because the def is assembled
from `HomologicalComplex.homologyMapIso` (whose `.hom` is *definitionally*
`homologyMap _.hom n`, with target `_.homology n`), every factor and the
`homologyIsoOp` seam speak of `_.homology n` in a single `ComplexShape`, so this
factorisation closes by a cheap `rfl` — no unguided `up ℤ` vs `(down ℤ).symm`
cross-shape whnf comparison.  This is the handle the δ-square assembly in
`tateCohomologyCoindIso_naturality_δ` unfolds `tateCohomologyCoindIso` through
(coinduced factor at the shape of `tateComplexCoindHomIso_comp_δ`, standard
factor at `up ℤ`). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — three-factor form of the bridge
theorem tateCohomologyCoindIso_hom_factors {H : Subgroup G} [Finite ↥H]
    (B : Rep k ↥H) (m : ℤ) :
    letI : DecidableEq G := Classical.decEq G
    (tateCohomologyCoindIso B m).hom =
      HomologicalComplex.homologyMap (tateComplexCoindHomIso B).hom m ≫
        (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
            (completeStandardResolutionRestricted (k := k) H)
            (completeStandardResolution k ↥H) m).hom ≫
        HomologicalComplex.homologyMap (tateComplexStandardHomIso B).inv m :=
  -- The def `tateCohomologyCoindIso` supplies its `DecidableEq G` via `Classical.decEq`
  -- internally; stating this factor lemma with the *same* `Classical.decEq` instance (pinned
  -- by the `letI` above, rather than an arbitrary instance binder) makes the two sides record
  -- byte-identical instance terms, so the factorisation is a genuine `rfl`
  -- (foundations-10-1-3-1-1-3-3-1).  (`simp only [Iso.trans_hom, …]` after unfolding no
  -- longer fires at standard transparency: its motive crosses the `up ℤ`/`(down ℤ).symm`
  -- shape identification of Mathlib's `Functor.mapHomologicalComplex`.)
  rfl

attribute [local instance] Fintype.ofFinite in
/-- **Naturality of the Tate-Shapiro / resolution-independence bridge**
(`foundations:restr-complete`, Lemma 1.19; `foundations:shapiro`, Prop. 1.13).
The isomorphism `tateCohomologyCoindIso` is natural in the coefficient
`H`-module: for a morphism `f : B ⟶ C` of `H`-modules, the coinduced map on
`Ĥⁿ(G, Coind^{↥H}_G (-))` intertwines, across the bridge, with the direct map on
`Ĥⁿ(H, -)`.

This is the naturality square that makes the finite-`G` Tate-Shapiro isomorphism
`tateSh` (`foundations-11-3-1`, `CFT/Foundations/Shapiro.lean`) natural in its
coefficient module, and underlies the res/cor correspondences of
`foundations-11-3-2` / `foundations-11-3-3`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:shapiro (Prop. 1.13)
theorem tateCohomologyCoindIso_naturality {H : Subgroup G} [Finite ↥H]
    {B C : Rep k ↥H} (f : B ⟶ C) (n : ℤ) :
    (_root_.tateCohomologyFunctor n).map ((Rep.coindFunctor k H.subtype).map f) ≫
        (tateCohomologyCoindIso C n).hom =
      (tateCohomologyCoindIso B n).hom ≫ (_root_.tateCohomologyFunctor n).map f :=
  -- Rewrite each `(tateCohomologyCoindIso _ n).hom` to the explicit three-factor
  -- middle composite via `tateCohomologyCoindIso_hom_factors`, which makes both
  -- middle composites *syntactically* the ones in the assembled, seam-free bridge
  -- lemma `tateCohomologyCoindIso_naturality_aux` (foundations-11-3-1-1-5), so the
  -- square closes by `exact` with no `whnf` blow-up on the `ComplexShape.up ℤ` vs
  -- `(ComplexShape.down ℤ).symm` seam.
  by
    -- Match the `Classical.decEq` instances that `tateCohomologyCoindIso` (and hence
    -- `tateCohomologyCoindIso_hom_factors`) uses, via delta-transparent `letI`.
    let : DecidableEq G := Classical.decEq G
    rw [tateCohomologyCoindIso_hom_factors, tateCohomologyCoindIso_hom_factors]
    exact tateCohomologyCoindIso_naturality_aux f n

attribute [local instance] Fintype.ofFinite in
/-- **Resolution-independence** (`foundations:restr-complete`, Lemma 1.19,
conclusion).  The cohomology of the `H`-restricted Hom-complex
`Hom_H(X_.(G), A) = restrictedTateComplex A H` (`foundations-10-1-1`) is
isomorphic to the Tate cohomology `Th n H (Res^G_H A)` computed over the
complete standard resolution `X_.(H, Z)`, degreewise for every `n in Z`.

This is the bridge that makes the change-of-group maps of
`foundations:tate-cor-res` (`foundations-10-2`) well-defined on Tate cohomology:
both `X_.(G)` restricted to `H` and `X_.(H)` are complete `Z[H]`-resolutions of
`Z`, hence chain-homotopy-equivalent, so their Hom-complexes compute the same
cohomology.  Uses the completeness ingredients
`restrictedStandardComplex_free`, `restrictedStandardComplex_zsplit_acyclic`,
`restrictedTateComplex_seam` of `foundations-10-1-2`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -- resolution-independence conclusion
noncomputable def restrictedTateComplexHomologyIso
    (A : Rep k G) (H : Subgroup G) [Finite ↥H] (n : ℤ) :
    (restrictedTateComplex A H).homology n ≅
      _root_.tateCohomology (Rep.res H.subtype A) n :=
  -- `restrictedTateComplex A H = tateComplex (coind H.subtype (Rep.res H.subtype A))`
  -- and `_root_.tateCohomology X n = (tateComplex X).homology n` (both `rfl`), so the
  -- goal is the Tate-Shapiro core `tateCohomologyCoindIso` at `B := Rep.res H.subtype A`.
  tateCohomologyCoindIso (Rep.res H.subtype A) n

-- PORT (PORT_STANDARD.md §3 rule 3 / §5, tasks/port-profinitecohomology-l01-6-1): transparent
-- wrapper — a plain alias for `tateCohomologyCoindIso (Rep.res H.subtype A) n`.
attribute [implicit_reducible] restrictedTateComplexHomologyIso

attribute [local instance] Fintype.ofFinite in
/-- **Tate cohomology of a subsingleton (trivial) group vanishes.**  For a finite
group `H` with `Subsingleton H` (i.e. `|H| = 1`) and any `H`-module `M`,
`Ĥⁿ(H, M) = 0` for every `n : ℤ`.

Proof by cases on `n`, all reduced to the degree-`(0, -1)` computations of
`foundations:tate-def`:
* `n ≥ 1`: `Ĥⁿ ≅ Hⁿ` (`tateCohomologyIsoGroupCohomology`) and ordinary group
  cohomology of a trivial group vanishes in positive degree
  (`isZero_groupCohomology_succ_of_subsingleton`);
* `n ≤ -2`: `Ĥⁿ ≅ H₋ₙ₋₁` (`tateCohomologyIsoGroupHomology`) and group homology of
  a trivial group vanishes in positive degree
  (`isZero_groupHomology_succ_of_subsingleton`);
* `n = 0`: `Ĥ⁰ ≅ Aᴴ / N_H A = coker(N_H : H₀ → H⁰)` and the norm
  `N_H = ∑_{g∈H} ρ g = ρ 1 = id` is an isomorphism (`|H| = 1`), so its cokernel
  is zero;
* `n = -1`: `Ĥ⁻¹ ≅ ker(N_H : H₀ → H⁰)`, zero since `N_H` is an isomorphism.

The crux is that the algebraic norm `Representation.norm M.ρ` is the identity for
a subsingleton group, which makes `normCoinvariantsToInvariants M` — hence
`tateH0Norm M` — an isomorphism. -/
-- blueprint.tex foundations:tate-def (Def. 1.11); foundations:restr-complete (Lemma 1.19)
theorem tateCohomology_isZero_of_subsingleton {H : Type u} [Group H] [Finite H]
    [Subsingleton H] (M : Rep k H) (n : ℤ) :
    Limits.IsZero (_root_.tateCohomology M n) := by
  classical
  have : Unique H := ⟨⟨1⟩, fun a => Subsingleton.elim a 1⟩
  -- For a subsingleton group the algebraic norm `∑_{g} ρ g` is `ρ 1 = id`.
  have hnorm : Representation.norm M.ρ = LinearMap.id := by
    ext x
    rw [Representation.norm, LinearMap.sum_apply, Finset.univ_unique, Finset.sum_singleton,
      Subsingleton.elim (default : H) 1, map_one]
    rfl
  -- Hence the norm map `A_H → Aᴴ` is an isomorphism.
  have hIso : IsIso (normCoinvariantsToInvariants M) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · intro a b hab
      induction a using Representation.Coinvariants.induction_on with | h x =>
      induction b using Representation.Coinvariants.induction_on with | h y =>
      have hxy : Representation.norm M.ρ x = Representation.norm M.ρ y :=
        congrArg Subtype.val hab
      rw [hnorm] at hxy
      simp only [LinearMap.id_coe, id_eq] at hxy
      rw [hxy]
    · intro y
      refine ⟨Representation.Coinvariants.mk M.ρ (y : M), Subtype.ext ?_⟩
      have h1 : (normCoinvariantsToInvariants M
          (Representation.Coinvariants.mk M.ρ (y : M))).val = M.ρ.norm (y : M) := rfl
      rw [h1, hnorm]; rfl
  have := hIso
  -- Therefore the norm on `H₀ → H⁰` is an isomorphism too.
  have hIso2 : IsIso (tateH0Norm M) := by
    rw [tateH0Norm]; infer_instance
  -- Case split on the degree `n`.
  rcases lt_or_ge n 0 with hn | hn
  · by_cases hn1 : n = -1
    · -- n = -1 : `Ĥ⁻¹ ≅ ker(tateH0Norm)`, zero since `tateH0Norm` is iso (mono).
      subst hn1
      exact (Limits.isZero_kernel_of_mono (tateH0Norm M)).of_iso
        (tateCohomologyNegOneIso M)
    · -- n ≤ -2 : `Ĥⁿ ≅ H₋ₙ₋₁`, which vanishes.
      obtain ⟨p, hp1, hpn⟩ : ∃ p : ℕ, p ≠ 0 ∧ n = -((p : ℤ) + 1) :=
        ⟨(-n - 1).toNat, by omega, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q : ℕ, p = q + 1 := ⟨p - 1, by omega⟩
      have : NeZero p := ⟨hp1⟩
      have iso := tateCohomologyIsoGroupHomology M n p hpn
      rw [hq] at iso
      exact (isZero_groupHomology_succ_of_subsingleton (A := M) q).of_iso iso
  · rcases eq_or_lt_of_le hn with rfl | hn'
    · -- n = 0 : `Ĥ⁰ ≅ coker(tateH0Norm)`, zero since `tateH0Norm` is iso (epi).
      exact (Limits.isZero_cokernel_of_epi (tateH0Norm M)).of_iso
        (tateCohomologyIsoNormQuotient M)
    · -- n ≥ 1 : `Ĥⁿ ≅ Hⁿ`, which vanishes.
      obtain ⟨p, hp⟩ : ∃ p : ℕ, n.toNat = p + 1 := ⟨n.toNat - 1, by omega⟩
      have hm : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hn')
      have : NeZero n.toNat := ⟨by omega⟩
      have iso := tateCohomologyIsoGroupCohomology M n.toNat
      rw [hm, hp] at iso
      exact (isZero_groupCohomology_succ_of_subsingleton (A := M) p).of_iso iso

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -- H = 1 case: Ĥⁿ(1,A) = 0
-- [Finite refactor] Bump `Fintype.ofFinite` above the global `Fintype ↥⊥`
-- instance FOR THIS DECL so the statement's `Fintype ↥⊥` matches the
-- `Fintype.ofFinite ↥⊥` carried by `tateCohomology_isZero_of_subsingleton`;
-- otherwise the two DATA instances are not defeq and unification `whnf`-blows
-- up. The `ofFinite ↥⊥` needs `Finite ↥⊥`, so the former `omit [Finite G]` is
-- dropped (no downstream consumers of this theorem).
section
attribute [local instance 10000] Fintype.ofFinite in
/-- **The `H = 1` case** (`foundations:restr-complete`, Lemma 1.19: the F1 fact):
for the trivial subgroup `⊥ ⊆ G`, `Ĥⁿ(⊥, Res A) = 0` for every `n : ℤ`.  A direct
instance of `tateCohomology_isZero_of_subsingleton`, since `↥(⊥ : Subgroup G)` is
`Unique` (hence `Subsingleton`); over the trivial group the complete standard
resolution is `ℤ`-free acyclic. -/
theorem tateCohomology_trivialSubgroup_isZero (A : Rep k G) (n : ℤ) :
    Limits.IsZero (_root_.tateCohomology (Rep.res (⊥ : Subgroup G).subtype A) n) :=
  tateCohomology_isZero_of_subsingleton _ n
end

/-! ## The Tate `res` / `cor` on `Ĥⁿ` for all `n ∈ ℤ` (`foundations-10-2`)

With the chain-level operators (`restrictedRes`, `restrictedCor` of
`foundations-10-1-1`) and the resolution-independence bridge
(`restrictedTateComplexHomologyIso` of `foundations-10-1-3`) in place, the Tate
restriction and corestriction are obtained by passing to homology and
transporting along the bridge. -/

attribute [local instance] Fintype.ofFinite in
/-- **Tate restriction** `res^G_H : Ĥⁿ(G, A) → Ĥⁿ(H, A)` for all `n ∈ ℤ`
(`foundations:tate-cor-res`, Prop. 1.20).

It is the homology map of the chain-level restriction inclusion
`restrictedRes A H : Hom_G(X_•(G), A) → Hom_H(X_•(G), A)` (`foundations-10-1-1`),
followed by the resolution-independence isomorphism
`restrictedTateComplexHomologyIso` (`foundations-10-1-3`) identifying the
cohomology of the restricted Hom-complex with the Tate cohomology of `H`.

(`tateCohomology A n` is by definition `(tateComplex A).homology n`, and
`restrictedTateComplex A H` is a `tateComplex`, so `HomologicalComplex.homologyMap`
applies.) -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — Tate res^G_H on Ĥⁿ, all n
noncomputable def tateRes (A : Rep k G) (H : Subgroup G) [Finite ↥H] (n : ℤ) :
    _root_.tateCohomology A n ⟶ _root_.tateCohomology (Rep.res H.subtype A) n :=
  HomologicalComplex.homologyMap (restrictedRes A H) n ≫
    (restrictedTateComplexHomologyIso A H n).hom

-- PORT (PORT_STANDARD.md §3 rule 3, tasks/port-profinitecohomology-l02-4): transparent
-- wrapper — a composite of `homologyMap (restrictedRes A H) n` and a known iso.
attribute [implicit_reducible] tateRes

attribute [local instance] Fintype.ofFinite in
/-- **Naturality of the Tate restriction `tateRes` in the coefficient module**
(`foundations:tate-cor-res`, Prop. 1.20).  For a morphism `f : A ⟶ B` of
`G`-modules and any degree `n ∈ ℤ`, the square

    Ĥⁿ(G, A) --tateRes--> Ĥⁿ(H, A)
        | map f                | map (res f)
    Ĥⁿ(G, B) --tateRes--> Ĥⁿ(H, B)

commutes.  Unfolding `tateRes` (`restrictedRes = tateComplex.map η` for the
adjunction unit `η` of `Rep.resCoindAdjunction`, followed by the
resolution-independence bridge `restrictedTateComplexHomologyIso =
tateCohomologyCoindIso (Rep.res …)`), this is naturality of the adjunction unit
`η` together with naturality of the Tate–Shapiro bridge
`tateCohomologyCoindIso_naturality`.  This is the `k`- and universe-general
counterpart of `ClassFieldTheory.tateRes_naturality` (which is fixed to
`k = ℤ`, `G : Type`); the proof is identical because every ingredient in
`Foundations` is already stated for a general `CommRing k`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — naturality of res^G_H in coefficients
theorem tateRes_naturality (H : Subgroup G) [Finite ↥H] {A B : Rep k G} (f : A ⟶ B)
    (n : ℤ) :
    tateRes A H n ≫ (_root_.tateCohomologyFunctor n).map ((Rep.resFunctor H.subtype).map f) =
      (_root_.tateCohomologyFunctor n).map f ≫ tateRes B H n := by
  -- `tateRes X H n = (tateCohomologyFunctor n).map η_X ≫ bridge`, where the bridge is
  -- `tateCohomologyCoindIso (Rep.res H.subtype X)` (both hold by definition).
  have hres : ∀ X : Rep k G,
      tateRes X H n =
        (_root_.tateCohomologyFunctor n).map ((Rep.resCoindAdjunction k H.subtype).unit.app X) ≫
          (tateCohomologyCoindIso (Rep.res H.subtype X) n).hom := fun X => rfl
  -- Naturality of the Tate–Shapiro bridge at `f' = (resFunctor H.subtype).map f`.
  have hbridge :
      (tateCohomologyCoindIso (Rep.res H.subtype A) n).hom ≫
          (_root_.tateCohomologyFunctor n).map ((Rep.resFunctor H.subtype).map f) =
        (_root_.tateCohomologyFunctor n).map
            ((Rep.coindFunctor k H.subtype).map ((Rep.resFunctor H.subtype).map f)) ≫
          (tateCohomologyCoindIso (Rep.res H.subtype B) n).hom :=
    (tateCohomologyCoindIso_naturality ((Rep.resFunctor H.subtype).map f) n).symm
  -- Naturality of the adjunction unit `η : 𝟭 ⟹ coind ∘ res`.
  have hunit :
      (Rep.resCoindAdjunction k H.subtype).unit.app A ≫
          (Rep.coindFunctor k H.subtype).map ((Rep.resFunctor H.subtype).map f) =
        f ≫ (Rep.resCoindAdjunction k H.subtype).unit.app B :=
    ((Rep.resCoindAdjunction k H.subtype).unit.naturality f).symm
  rw [hres A, hres B]
  set uA := (Rep.resCoindAdjunction k H.subtype).unit.app A with huA
  set uB := (Rep.resCoindAdjunction k H.subtype).unit.app B with huB
  set bA := (tateCohomologyCoindIso (Rep.res H.subtype A) n).hom with hbA
  set bB := (tateCohomologyCoindIso (Rep.res H.subtype B) n).hom with hbB
  set rf := (Rep.resFunctor H.subtype).map f with hrf
  set crf := (Rep.coindFunctor k H.subtype).map rf with hcrf
  calc ((_root_.tateCohomologyFunctor n).map uA ≫ bA) ≫ (_root_.tateCohomologyFunctor n).map rf
      = (_root_.tateCohomologyFunctor n).map uA ≫ bA ≫ (_root_.tateCohomologyFunctor n).map rf :=
        Category.assoc _ _ _
    _ = (_root_.tateCohomologyFunctor n).map uA ≫ (_root_.tateCohomologyFunctor n).map crf ≫ bB :=
        congrArg (fun x => (_root_.tateCohomologyFunctor n).map uA ≫ x) hbridge
    _ = ((_root_.tateCohomologyFunctor n).map uA ≫ (_root_.tateCohomologyFunctor n).map crf) ≫ bB :=
        (Category.assoc _ _ _).symm
    _ = (_root_.tateCohomologyFunctor n).map (uA ≫ crf) ≫ bB :=
        congrArg (fun x => x ≫ bB) (Functor.map_comp _ _ _).symm
    _ = (_root_.tateCohomologyFunctor n).map (f ≫ uB) ≫ bB :=
        congrArg (fun m => (_root_.tateCohomologyFunctor n).map m ≫ bB) hunit
    _ = ((_root_.tateCohomologyFunctor n).map f ≫ (_root_.tateCohomologyFunctor n).map uB) ≫ bB :=
        congrArg (fun x => x ≫ bB) (Functor.map_comp _ _ _)
    _ = (_root_.tateCohomologyFunctor n).map f ≫ (_root_.tateCohomologyFunctor n).map uB ≫ bB :=
        Category.assoc _ _ _

attribute [local instance] Fintype.ofFinite in
/-- **Tate corestriction** `cor^H_G : Ĥⁿ(H, A) → Ĥⁿ(G, A)` for all `n ∈ ℤ`
(`foundations:tate-cor-res`, Prop. 1.20).

It is the resolution-independence isomorphism `restrictedTateComplexHomologyIso`
(`foundations-10-1-3`) read backwards, followed by the homology map of the
chain-level coset-sum operator `restrictedCor A H = N_{G/H}`
(`foundations-10-1-1`). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — Tate cor^H_G on Ĥⁿ, all n
noncomputable def tateCor (A : Rep k G) (H : Subgroup G) [Finite ↥H] (n : ℤ) :
    _root_.tateCohomology (Rep.res H.subtype A) n ⟶ _root_.tateCohomology A n :=
  (restrictedTateComplexHomologyIso A H n).inv ≫
    HomologicalComplex.homologyMap (restrictedCor A H) n

-- PORT (PORT_STANDARD.md §3 rule 3 / §5, tasks/port-profinitecohomology-l01-6-1): transparent
-- wrapper — the composite of one named iso's inverse with `homologyMap` of one named chain map.
attribute [implicit_reducible] tateCor

/-- **Negative-degree homology Shapiro iso** for coinduction
(`foundations:tate-cor-res`, Prop. 1.20).  For a subgroup `H` with `Fintype ↥H`,
an `H`-module `B`, and `m = -(n+1)` with `n ≥ 1`, this identifies group homology
`Hₙ(H, B)` with `Hₙ(G, Coind^{↥H}_G B)` by threading through the Tate↔homology
duality iso `tateCohomologyIsoGroupHomology` (Tate.lean) on both sides of the
Tate-Shapiro bridge `tateCohomologyCoindIso`
(`tateCohomology (Coind B) m ≅ tateCohomology B m`).  This is the negative-degree
homology-side model underlying the corestriction `tateCor` at Tate degree
`-(n+1)`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — neg-degree homology Shapiro iso
noncomputable def shapiroHomologyIsoNeg {H : Subgroup G} [Finite ↥H]
    (B : Rep k ↥H) (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    groupHomology B n ≅ groupHomology (Rep.coind H.subtype B) n :=
  (tateCohomologyIsoGroupHomology B m n hmn).symm
    ≪≫ (tateCohomologyCoindIso B m).symm
    ≪≫ tateCohomologyIsoGroupHomology (Rep.coind H.subtype B) m n hmn

-- PORT (PORT_STANDARD.md §3 rule 3 / §5, task port-profinitecohomology-l01-6-1-1): transparent
-- wrapper — a `≪≫`-composite of three named isos.
attribute [implicit_reducible] shapiroHomologyIsoNeg

attribute [local instance] Fintype.ofFinite in
/-- **Shapiro-side naturality of the negative-degree homology Shapiro iso**
(`foundations:tate-cor-res`, Prop. 1.20; `foundations:restr-complete`, Lemma
1.19).  The iso `shapiroHomologyIsoNeg` is natural in the coefficient
`↥H`-module: for a morphism `f : B ⟶ C` of `↥H`-modules, the homology map of `f`
over `H` intertwines, across `shapiroHomologyIsoNeg`, with the homology map (over
`G`) of the coinduced coefficient morphism `Coind^{↥H}_G f`.

This is the "Shapiro side" naturality ingredient of
`tateCorHomologyNeg_comp_deflationHomology_neg`
(`profinite-cohom-18-5-2-1-1-4-2-1-1`): it lets the finite homology deflation be
commuted across the Shapiro iso through the coinduction of the layer coefficient
map.  It is proved by conjugating the Tate-level Shapiro naturality
`tateCohomologyCoindIso_naturality` by the homology-duality NatIso
`TateCohomology.isoGroupHomology` on both ends (over `↥H` for `f`, over `G` for
`Coind f`). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — Shapiro-side naturality (neg homology)
theorem shapiroHomologyIsoNeg_naturality {H : Subgroup G} [Finite ↥H]
    {B C : Rep k ↥H} (f : B ⟶ C) (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    groupHomology.map (MonoidHom.id ↥H) f n ≫ (shapiroHomologyIsoNeg C m n hmn).hom
      = (shapiroHomologyIsoNeg B m n hmn).hom
        ≫ groupHomology.map (MonoidHom.id G) ((Rep.coindFunctor k H.subtype).map f) n := by
  -- (I) coefficient naturality of `Ĥⁱ ≅ Hₙ` over `↥H`, in `inv` (homology → Tate) form.
  have hI : groupHomology.map (MonoidHom.id ↥H) f n
        ≫ (tateCohomologyIsoGroupHomology C m n hmn).inv
      = (tateCohomologyIsoGroupHomology B m n hmn).inv
        ≫ (_root_.tateCohomologyFunctor m).map f := by
    have h := (TateCohomology.isoGroupHomology (R := k) (G := ↥H) m n hmn).inv.naturality f
    simp only [groupHomology.functor_map] at h
    exact h
  -- (II) coefficient naturality of the Tate-Shapiro bridge, rearranged into `inv` form.
  -- (`Rep.coindMap` normalises the coinduced-object forms so the `rw`s below match.)
  have hII : (_root_.tateCohomologyFunctor m).map f
        ≫ (tateCohomologyCoindIso C m).inv
      = (tateCohomologyCoindIso B m).inv
        ≫ (_root_.tateCohomologyFunctor m).map (Rep.coindMap H.subtype f) := by
    have hnat := tateCohomologyCoindIso_naturality f m
    simp only [Rep.coindFunctor_map] at hnat
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact hnat.symm
  -- (III) coefficient naturality of `Ĥⁱ ≅ Hₙ` over `G` at the coinduced map.
  have hIII : (_root_.tateCohomologyFunctor m).map (Rep.coindMap H.subtype f)
        ≫ (tateCohomologyIsoGroupHomology (Rep.coind H.subtype C) m n hmn).hom
      = (tateCohomologyIsoGroupHomology (Rep.coind H.subtype B) m n hmn).hom
        ≫ groupHomology.map (MonoidHom.id G) (Rep.coindMap H.subtype f) n := by
    have h := (TateCohomology.isoGroupHomology (R := k) (G := G) m n hmn).hom.naturality
      (Rep.coindMap H.subtype f)
    simp only [groupHomology.functor_map] at h
    exact h
  simp only [shapiroHomologyIsoNeg, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Rep.coindFunctor_map]
  rw [reassoc_of% hI, reassoc_of% hII, hIII]

/-- **Homology-level corestriction** at negative Tate degree
(`foundations:tate-cor-res`, Prop. 1.20).  For `m = -(n+1)`, `n ≥ 1`, this is the
"coinduction trace on the homology complex": the negative-degree homology Shapiro
iso `shapiroHomologyIsoNeg` (for `Res^G_H A`) followed by `groupHomology`
functoriality of the finite-index coset-sum trace
`coindResTrace A H : Coind^{↥H}_G (Res^G_H A) ⟶ A`.  This is the homology-side
model of `tateCor A H m` at Tate degree `-(n+1)`, the exact analogue of how
`restrictedCor` is built on the Tate complex via `coindResTrace`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — neg-degree homology corestriction
noncomputable def tateCorHomologyNeg (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    groupHomology (Rep.res H.subtype A) n ⟶ groupHomology A n :=
  (shapiroHomologyIsoNeg (Rep.res H.subtype A) m n hmn).hom ≫
    groupHomology.map (MonoidHom.id G) (coindResTrace A H) n

-- PORT (PORT_STANDARD.md §3 rule 3 / §5, task port-profinitecohomology-l01-6-1-1): transparent
-- wrapper — one named iso followed by `groupHomology.map` of one named morphism.
attribute [implicit_reducible] tateCorHomologyNeg

attribute [local instance] Fintype.ofFinite in
/-- **Bridge: finite Tate corestriction at negative degree is a `groupHomology`
map** (`foundations:tate-cor-res`, Prop. 1.20).  Conjugating `tateCor A H m` at
Tate degree `m = -(n+1)` (`n ≥ 1`) by the Tate↔homology duality isos
`tateCohomologyIsoGroupHomology` on both sides yields exactly the homology-level
corestriction operator `tateCorHomologyNeg`.  This exposes `tateCor` in the
negative range as a pure group-homology morphism, the negative-degree analogue of
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology` (TateGroupIso.lean).

Proof (mirrors that model lemma): unfold `tateCor` through
`restrictedTateComplexHomologyIso = tateCohomologyCoindIso (Res A)` and
`restrictedCor = tateComplex.map (coindResTrace A H)`; obtain the key naturality
square for the coefficient trace `coindResTrace A H` from the Tate↔homology
comparison `NatIso` `TateCohomology.isoGroupHomology`
(`homologyMap (tateComplex.map –) m ≫ iso = iso ≫ groupHomology.map (id) – n`);
and fold the surviving isos into `shapiroHomologyIsoNeg` / `tateCorHomologyNeg`,
peeling the two common leading factors off with `congrArg`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — neg-degree bridge for `tateCor`
theorem tateCohomologyIsoGroupHomology_inv_comp_tateCor_comp_hom
    (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    (tateCohomologyIsoGroupHomology (Rep.res H.subtype A) m n hmn).inv ≫
        tateCor A H m ≫ (tateCohomologyIsoGroupHomology A m n hmn).hom
      = tateCorHomologyNeg A H m n hmn := by
  -- Naturality of the Tate↔homology comparison `NatIso` at the coefficient trace
  -- `coindResTrace A H : Coind (Res A) ⟶ A` (a same-group coefficient map).  Its
  -- Tate side is `homologyMap (tateComplex.map –) m` and its homology side is
  -- `groupHomology.map (id) – n`; each equated to the naturality-square terms by
  -- `rfl` (functor/iso projections), which is far cheaper than reproving the
  -- underlying `homologyMap_map_of_eq_neg_succ` identity by hand.
  have key :
      HomologicalComplex.homologyMap (tateComplex.map (coindResTrace A H)) m
          ≫ (tateCohomologyIsoGroupHomology A m n hmn).hom
        = (tateCohomologyIsoGroupHomology
              (Rep.coind H.subtype (Rep.res H.subtype A)) m n hmn).hom
          ≫ groupHomology.map (MonoidHom.id G) (coindResTrace A H) n := by
    have h := (TateCohomology.isoGroupHomology (R := k) (G := G) m n hmn).hom.naturality
      (coindResTrace A H)
    simp only [groupHomology.functor_map] at h
    exact h
  -- Unfold `tateCor`/`restrictedCor` (and the `restrictedTateComplex(HomologyIso)`
  -- definitional identifications with `tateComplex (Coind (Res A))` /
  -- `tateCohomologyCoindIso (Res A)`) together with the RHS operators, so both
  -- sides share the same middle object and `rw [key]` closes the goal.
  simp only [tateCor, restrictedCor, restrictedTateComplex,
    restrictedTateComplexHomologyIso, tateCorHomologyNeg, shapiroHomologyIsoNeg,
    Iso.trans_hom, Iso.symm_hom, Category.assoc]
  -- Peel the two common leading factors and finish with `key`; `exact` matches
  -- through proof irrelevance of the `HasHomology` instances.
  exact congrArg
    (fun t => (tateCohomologyIsoGroupHomology (Rep.res H.subtype A) m n hmn).inv
      ≫ (tateCohomologyCoindIso (Rep.res H.subtype A) m).inv ≫ t) key

/-- **Degree-`0` coset-sum on invariants** `N_{G/H} : (Res^G_H A)^H → A^G`
(`foundations:tate-cor-res`, Prop. 1.20 — degree-`0` shadow of `restrictedCor`
/ `coindResTrace`).  On an `H`-invariant `x` it is the right-coset sum
`x ↦ Σ_{c ∈ H\G} c̄⁻¹ · x` over the fixed transversal `{q.out}` of the right
coset space `H\G`.  The value is independent of the chosen representatives and
lands in `A^G` (the invariance uses precisely the `H`-invariance of `x`, via the
coset-permutation reindexing `⟦x⟧ ↦ ⟦x g⁻¹⟧`), so it defines a `k`-linear map
into `A.ρ.invariants`.  This is the invariants-level map through which
`tateCor A H 0` factors (`tateZeroπ_comp_tateCor_zero`). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-0 coset-sum N_{G/H} on invariants
noncomputable def corInvariants (A : Rep k G) (H : Subgroup G) [Finite ↥H] :
    (Rep.res H.subtype A).ρ.invariants →ₗ[k] A.ρ.invariants := by
  classical
  letI : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
  refine LinearMap.codRestrict A.ρ.invariants
    ((∑ q : Quotient (QuotientGroup.rightRel H), A.ρ (q.out)⁻¹) ∘ₗ
      (Rep.res H.subtype A).ρ.invariants.subtype)
    (fun x => (Representation.mem_invariants _ _).2 (fun g => ?_))
  -- `xv := ↑x`, and `x` is `H`-invariant.
  set xv : A.V := (x : A.V) with hxv
  have hxinv : ∀ h : ↥H, A.ρ (h : G) xv = xv := by
    intro h
    have := (Representation.mem_invariants _ _).1 x.property h
    simpa [hxv, Rep.coe_res_obj_ρ'] using this
  -- unfold the value of the coset-sum on `x`.
  have hval : ((∑ q : Quotient (QuotientGroup.rightRel H), A.ρ (q.out)⁻¹) ∘ₗ
      (Rep.res H.subtype A).ρ.invariants.subtype) x
        = ∑ q : Quotient (QuotientGroup.rightRel H), A.ρ (q.out)⁻¹ xv := by
    simp [hxv]
  rw [hval, map_sum]
  -- coset permutation `e : ⟦x⟧ ↦ ⟦x * g⁻¹⟧` on `H\G`.
  let e : Quotient (QuotientGroup.rightRel H) ≃ Quotient (QuotientGroup.rightRel H) :=
    { toFun := fun q => Quotient.liftOn q (fun x => Quotient.mk _ (x * g⁻¹)) (by
        intro a b hab
        refine Quotient.sound ?_
        exact QuotientGroup.rightRel_apply.mpr
          (by simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp hab))
      invFun := fun q => Quotient.liftOn q (fun x => Quotient.mk _ (x * g)) (by
        intro a b hab
        refine Quotient.sound ?_
        exact QuotientGroup.rightRel_apply.mpr
          (by simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp hab))
      left_inv := by
        rintro q; induction q using Quotient.inductionOn with | _ a =>
        simp [mul_assoc]
      right_inv := by
        rintro q; induction q using Quotient.inductionOn with | _ a =>
        simp [mul_assoc] }
  have he : ∀ q : Quotient (QuotientGroup.rightRel H),
      e q = Quotient.mk _ (q.out * g⁻¹) := by
    intro q
    conv_lhs => rw [← q.out_eq]
    rfl
  -- reindex the target sum `Σ_p A.ρ p.out⁻¹ xv` along `e`.
  rw [← Equiv.sum_comp e
    (fun p : Quotient (QuotientGroup.rightRel H) => A.ρ (p.out)⁻¹ xv)]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  -- relate `q.out * g⁻¹` to the chosen representative of `e q`.
  have hmk : Quotient.mk (QuotientGroup.rightRel H) ((e q).out)
      = Quotient.mk _ (q.out * g⁻¹) := by
    rw [(e q).out_eq, he]
  have hrel : ((q.out * g⁻¹) * ((e q).out)⁻¹) ∈ H :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact hmk)
  set hh : ↥H := ⟨(q.out * g⁻¹) * ((e q).out)⁻¹, hrel⟩ with hhh
  have hfac : (hh : G) * (e q).out = q.out * g⁻¹ := by
    simp [hhh, mul_assoc]
  -- rewrite the source term `A.ρ g (A.ρ q.out⁻¹ xv)` as `A.ρ (q.out g⁻¹)⁻¹ xv`.
  have hg : A.ρ g (A.ρ (q.out)⁻¹ xv) = A.ρ ((q.out * g⁻¹)⁻¹) xv := by
    rw [← mul_apply_eq_comp, ← map_mul]
    congr 2
    group
  rw [hg, ← hfac, mul_inv_rev, map_mul, mul_apply_eq_comp]
  -- `↑hh ∈ H` invariance kills the twist.
  have hinv : A.ρ ((hh : G)⁻¹) xv = xv := by
    have := hxinv hh⁻¹
    rwa [Subgroup.coe_inv] at this
  rw [hinv]

/-- **The underlying value of `corInvariants` is the coset sum** — the API lemma at the
definition's intended unfolding point (`rfl`), so that consumers of the degree-`0`
corestriction never have to unfold the `by classical … refine LinearMap.codRestrict`-built
map themselves (PORT_STANDARD.md §3 rule 2 / rule 3, tasks/port-profinitecohomology-l01-6-1).
The sum is stated *unapplied* (that is the definitional form); its value on an element follows
by `LinearMap.sum_apply`. -/
lemma corInvariants_coe_apply (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    (x : (Rep.res H.subtype A).ρ.invariants) :
    letI : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
    ((corInvariants A H x : A.V))
      = (∑ q : Quotient (QuotientGroup.rightRel H), A.ρ (q.out)⁻¹) (x : A.V) :=
  rfl

/-- The value of `corInvariants` on an invariant element, as an explicit coset sum.
Companion to `corInvariants_coe_apply`. -/
lemma corInvariants_coe_apply' (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    (x : (Rep.res H.subtype A).ρ.invariants) :
    letI : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
    ((corInvariants A H x : A.V))
      = ∑ q : Quotient (QuotientGroup.rightRel H), A.ρ (q.out)⁻¹ (x : A.V) := by
  show ((corInvariants A H x : A.V)) = _
  rw [corInvariants_coe_apply, LinearMap.sum_apply]

/- **Degree-`0` presentation of the Tate corestriction** on invariants
(`foundations:tate-cor-res`, Prop. 1.20; Tate/corestriction analogue of
`Deflation.lean`'s `tateZeroπ_comp_deflationTateZero`).

On `Ĥ⁰(H, A↓H) = (A↓H)^H / N_H` the corestriction `tateCor A H 0` is induced by
the coset-sum `N_{G/H} = corInvariants A H` into `A^G / N_G`, i.e. the square

  `tateZeroπ (A↓H) ≫ tateCor A H 0 = corInvariants ≫ tateZeroπ A`

commutes, where `tateZeroπ` / `tateCohomologyZeroIso` are the degree-`0`
invariants presentation of `ContinuousCohomology` (note
`(tateCohomologyFunctor 0).obj` is defeq to `_root_.tateCohomology · 0`).  This is
the invariants-level handle the finite Tate-cor/deflation crux
(`profinite-cohom-18-5-2-1-1-2`) needs at `i = 0`.

RELOCATED (profinite-cohom-18-5-2-1-1-2-1-1): the *proof* of
`TateCohomology.tateZeroπ_comp_tateCor_zero` needs the degree-`0` bridge
compatibility `restrictedTateZeroπ_comp_restrictedTateComplexHomologyIso` and the
degree-`0` coefficient naturality `tateZeroπ_comp_tateCohomologyFunctor_map`, both
of which live in `CFT/ProfiniteCohomology/` modules that *import*
`TateChangeOfGroup`.  Stating the theorem here would therefore create an import
cycle, so the (fully qualified, non-`sorry`) theorem is assembled in
`CFT/ProfiniteCohomology/TateCohomologyZeroCoind.lean` right after
`restrictedTateZeroπ`.  Its name remains `TateCohomology.tateZeroπ_comp_tateCor_zero`. -/

/-- **Chain-free `cor ∘ res = [G:H]`** on a single representation.  The composite of
the adjunction unit `η_A : A → Coind(Res A)` with the finite-index trace map
`coindResTrace` is multiplication by the index `[G:H]`: `η_A` sends `a` to the
function `g ↦ g · a`, and the coset sum contributes `q̄⁻¹ · (q̄ · a) = a` once per
right coset `q ∈ H\G`, of which there are `[G:H]`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — trace ∘ unit = [G:H] on A
lemma coindResTrace_comp_unit (A : Rep k G) (H : Subgroup G) :
    (show A ⟶ Rep.coind H.subtype (Rep.res H.subtype A) from
      (Rep.resCoindAdjunction k H.subtype).unit.app A) ≫ coindResTrace A H
      = H.index • 𝟙 A := by
  classical
  let : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
  -- The index equals the number of right cosets `H\G`.
  have hidx : H.index = Nat.card (Quotient (QuotientGroup.rightRel H)) :=
    (Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)).symm
  -- Name the unit with codomain literally `Rep.coind …` so the middle object of the
  -- composition matches `coindResTrace`'s domain syntactically.
  set u : A ⟶ Rep.coind H.subtype (Rep.res H.subtype A) :=
    (Rep.resCoindAdjunction k H.subtype).unit.app A with hu
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun c => ?_))
  -- Left side: apply the composite to `c`.
  rw [Rep.hom_comp_toLinearMap]
  simp only [LinearMap.coe_comp, Function.comp_apply]
  -- Unfold `unit.app A` and evaluate the trace on `η_A c`.
  have hunit : ∀ i : G, ((u.hom c).val i) = A.ρ i c := by
    intro i
    rw [hu, ← Adjunction.homEquiv_id]
    simp only [Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  -- The trace on a coinduced element is the coset sum (API lemma `coindResTrace_hom_apply`).
  simp only [Representation.IntertwiningMap.toLinearMap_apply]
  rw [coindResTrace_hom_apply]
  -- Each coset term simplifies to `c`.
  have hterm : ∀ q : Quotient (QuotientGroup.rightRel H),
      A.ρ (q.out)⁻¹ ((u.hom c).val q.out) = c := by
    intro q
    rw [hunit q.out, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [Finset.sum_congr rfl (fun q _ => hterm q), Finset.sum_const, Finset.card_univ,
    Rep.nsmul_hom, hidx, Nat.card_eq_fintype_card]
  simp only [Rep.hom_id, Representation.IntertwiningMap.coe_nsmul, Pi.smul_apply,
    Representation.IntertwiningMap.id_apply]

attribute [local instance] Fintype.ofFinite in
/-- **`cor ∘ res = [G:H]`** on `Ĥⁿ(G, A)` for all `n ∈ ℤ`
(`foundations:tate-cor-res`, Prop. 1.20).  Composing the chain-level restriction
inclusion with the coset-sum operator `N_{G/H}` recovers multiplication by the
index `[G:H]` (there are `[G:H]` right cosets, each contributing the identity on
a `G`-equivariant cochain). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — cor∘res = [G:H], all n
theorem tateCor_comp_tateRes (A : Rep k G) (H : Subgroup G) [Finite ↥H] (n : ℤ) :
    tateRes A H n ≫ tateCor A H n = H.index • 𝟙 (_root_.tateCohomology A n) := by
  -- On the chain level, `restrictedRes ≫ restrictedCor = tateComplex.map (η_A ≫ trace)`.
  have key : restrictedRes A H ≫ restrictedCor A H = H.index • 𝟙 (tateComplex A) := by
    -- Name the unit with domain literally `A` (rather than `𝛙.obj A`) so the nsmul
    -- morphism types line up.
    set u : A ⟶ Rep.coind H.subtype (Rep.res H.subtype A) :=
      (Rep.resCoindAdjunction k H.subtype).unit.app A with hu
    have hcong : restrictedRes A H ≫ restrictedCor A H
        = (tateComplexFunctor k G).map (u ≫ coindResTrace A H) :=
      ((tateComplexFunctor k G).map_comp _ _).symm
    have hu2 : u ≫ coindResTrace A H = H.index • 𝟙 A := by
      rw [hu]; exact coindResTrace_comp_unit A H
    rw [hcong, hu2, Functor.map_nsmul]
    congr 1
    exact (tateComplexFunctor k G).map_id A
  -- Passing to homology (an additive functor) sends this to `[G:H] • 𝟙`.
  have hcomb : HomologicalComplex.homologyMap (restrictedRes A H) n ≫
        HomologicalComplex.homologyMap (restrictedCor A H) n
      = H.index • 𝟙 ((tateComplex A).homology n) := by
    rw [← HomologicalComplex.homologyMap_comp, key]
    have e1 : HomologicalComplex.homologyMap (H.index • 𝟙 (tateComplex A)) n
        = (HomologicalComplex.homologyFunctor (ModuleCat k) _ n).map
            (H.index • 𝟙 (tateComplex A)) := rfl
    rw [e1, Functor.map_nsmul]
    congr 1
    exact HomologicalComplex.homologyMap_id (tateComplex A) n
  -- Cancel the resolution-independence iso, then apply `hcomb` (term-mode: the statement's
  -- `tateCohomology A n` is Mathlib's `(tateCohomologyFunctor n).obj A`, which `rw`'s motive
  -- check does not identify with `(tateComplex A).homology n`).
  unfold tateRes tateCor
  exact (Category.assoc _ _ _).trans <|
    (congrArg (HomologicalComplex.homologyMap (restrictedRes A H) n ≫ ·)
        (Iso.hom_inv_id_assoc _ _)).trans hcomb

omit [Finite G] in
/-- **The adjunction unit realizes ordinary restriction under Shapiro**
(`foundations:res`, Def. 1.14; `foundations:shapiro`, Prop. 1.13).  For `A` a
`G`-module and `n : ℕ`, the ordinary restriction `res^G_H = groupCohomology.map
H.subtype (𝟙)` factors as the coefficient-functorial map on `Hⁿ(G, -)` induced by
the unit `η_A : A → Coind^{↥H}_G(Res^G_H A)` of the `Res ⊣ Coind` adjunction
(`Rep.resCoindAdjunction`), followed by Mathlib's ordinary group-cohomology
Shapiro isomorphism `groupCohomology.coindIso (Res^G_H A) n`:

  `(groupCohomology.functor k G n).map η_A ≫ (groupCohomology.coindIso (Res A) n).hom`
  ` = TateCohomology.res A H n`.

This is the res-side chain-level realization lemma, dual to
`coindResTrace_realizes_cor` (which realizes ordinary `cor` via the finite-index
trace/counit).  It is the classical statement `res^G_H = sh ∘ η_*`
(cf. `Shapiro.lean`'s `res_eq_sh_comp`, where `sh = groupCohomology.coindIso`);
since the `shPhi`/`cochainsMap` machinery realizing it lives *downstream* of this
file, the substantive cochain-level identity is deferred to
`foundations-10-2-5-1-2`. -/
-- blueprint.tex foundations:res (Def. 1.14); foundations:shapiro (Prop. 1.13) — unit realizes res
theorem unit_realizes_res (A : Rep k G) (H : Subgroup G) [Finite ↥H] (n : ℕ) :
    (groupCohomology.functor k G n).map ((Rep.resCoindAdjunction k H.subtype).unit.app A)
        ≫ (groupCohomology.coindIso (Rep.res H.subtype A) n).hom
      = TateCohomology.res A H n :=
  TateCohomology.coindIso_unit_realizes_res A H n

/-- The **`H`-restriction of a short exact sequence** of `G`-modules, obtained by
applying the restriction functor `Rep.resFunctor H.subtype` term by term.  It is
again short exact because restriction is exact: Mathlib's `Rep.shortExact_res`, used as
`(Rep.shortExact_res H.subtype).2 hS`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20): the restricted sequence
noncomputable abbrev restrictedShortComplex (S : ShortComplex (Rep k G))
    (H : Subgroup G) : ShortComplex (Rep k H) :=
  S.map (Rep.resFunctor H.subtype)


/-- `homologyFunctor.map` is definitionally `homologyMap`; stated abstractly so the
rewrite is cheap (no reduction of the underlying homology objects). -/
private theorem homologyFunctor_map_eq' {c : ComplexShape ℤ}
    {X Y : HomologicalComplex (ModuleCat k) c} (f : X ⟶ Y) (i : ℤ) :
    (HomologicalComplex.homologyFunctor (ModuleCat k) c i).map f =
      HomologicalComplex.homologyMap f i := rfl

attribute [local instance] Fintype.ofFinite in
/-- **δ-naturality of the Tate-Shapiro / resolution-independence bridge**
(`foundations:restr-complete`, Lemma 1.19; δ-clause of `foundations:tate-les`,
`foundations:tate-cor-res` Prop. 1.20; `foundations:shapiro`, Prop. 1.13).

This is the **single source of truth** for the fact that the resolution-
independence isomorphism `tateCohomologyCoindIso` commutes with the Tate
connecting map `δ`.  For a short exact sequence `T : 0 → A → B → C → 0` of
`H`-modules together with its coinduced short exact sequence over `G`
(`hcoind : (T.map Coind^{↥H}_G).ShortExact`; short exact because `Coind` is exact
at finite index — the caller supplies the exactness witness, exactly as
`Shapiro.sh_comm_δ` does), the bridge `tateCohomologyCoindIso` intertwines the
Tate connecting map `δ` over `G` of the coinduced sequence with the Tate
connecting map `δ` over `H` of `T`:

  `δ_G (Coind T) ≫ iso(A) = iso(C) ≫ δ_H (T)`.

Both the resolution-independence δ-square
`restrictedTateComplexHomologyIso_comp_tateδ` (below) and the finite-`G`
Tate-Shapiro δ-square `Shapiro.tateSh_comp_tateδ` are thin corollaries of this
lemma (instantiated at `T := restrictedShortComplex S H`), so the δ-fact is
proved once here rather than in two places.

It is established from the concrete construction of `tateCohomologyCoindIso`
(`foundations-10-1-3-1-1-2-3`): the iso is `homologyMap` of the two Hom-complex
bridges composed with the complete-resolution homotopy-equivalence transport
`CompleteResolution.homologyIsoOp`, and δ-naturality follows from the standard
homology connecting-map naturality applied to each chain-level factor
(components delivered by `foundations-10-1-3-1-1-3-1` / `-2`; assembled in
`foundations-10-1-3-1-1-3-3`). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19);
-- foundations:tate-cor-res (Prop. 1.20); foundations:shapiro (Prop. 1.13)
-- — the bridge commutes with δ (single source of truth)
theorem tateCohomologyCoindIso_naturality_δ {H : Subgroup G} [Finite ↥H]
    {T : ShortComplex (Rep k ↥H)} (hT : T.ShortExact)
    (hcoind : (T.map (Rep.coindFunctor k H.subtype)).ShortExact) (n : ℤ) :
    TateCohomology.δ hcoind n ≫ (tateCohomologyCoindIso T.X₁ (n + 1)).hom =
      (tateCohomologyCoindIso T.X₃ n).hom ≫ TateCohomology.δ hT n := by
  -- blueprint.tex foundations:restr-complete (Lemma 1.19) — δ-square assembly
  -- `letI` (delta-transparent) so this `Classical.decEq G` instance matches the one
  -- `tateCohomologyCoindIso_hom_factors` pins via `letI` (`DecidableEq ↥H` derived).
  let : DecidableEq G := Classical.decEq G
  -- Restate the two `TateCohomology.δ`s as the underlying Tate homology connecting maps.
  dsimp only [TateCohomology.δ, tateCohomology, tateCohomologyFunctor, Functor.comp_obj,
    HomologicalComplex.homologyFunctor]
  -- Expand `tateCohomologyCoindIso` into its three homology-map factors.
  have hiso : ∀ (B : Rep k ↥H) (m : ℤ),
      (tateCohomologyCoindIso B m).hom =
        HomologicalComplex.homologyMap (tateComplexCoindHomIso B).hom m ≫
          (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
              (completeStandardResolutionRestricted (k := k) H)
              (completeStandardResolution k ↥H) m).hom ≫
          HomologicalComplex.homologyMap (tateComplexStandardHomIso B).inv m := by
    intro B m
    exact tateCohomologyCoindIso_hom_factors B m
  -- Component δ-compatibility facts, one per factor.
  -- factor 1 (coinduced Tate/restricted-Hom bridge):
  have F1 := tateComplexCoindHomIso_comp_δ hT hcoind n
  -- factor 2 (complete-resolution homotopy transport in the coefficient direction):
  have F2 :
      (completeStandardHomShortComplexRestricted_shortExact hT).δ n (n + 1) rfl ≫
          (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj T.X₁)
              (completeStandardResolutionRestricted (k := k) H)
              (completeStandardResolution k ↥H) (n + 1)).hom =
        (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj T.X₃)
              (completeStandardResolutionRestricted (k := k) H)
              (completeStandardResolution k ↥H) n).hom ≫
          (completeStandardHomShortComplex_shortExact hT).δ n (n + 1) rfl :=
    CompleteResolution.homologyIsoOp_comp_δ
      (ShortComplex.mk ((linearYoneda k (Rep k ↥H)).map T.f)
        ((linearYoneda k (Rep k ↥H)).map T.g)
        (by rw [← Functor.map_comp, T.zero, Functor.map_zero]))
      (completeStandardResolutionRestricted (k := k) H)
      (completeStandardResolution k ↥H)
      (completeStandardHomShortComplexRestricted_shortExact hT)
      (completeStandardHomShortComplex_shortExact hT) n
  -- factor 3 (standard Tate/complete-standard Hom bridge):
  have F3 := tateComplexStandardHomIso_comp_δ hT n
  -- Inverse cancellations for the standard bridge homology maps.
  have hs3A :
      HomologicalComplex.homologyMap (tateComplexStandardHomIso T.X₁).hom (n + 1) ≫
        HomologicalComplex.homologyMap (tateComplexStandardHomIso T.X₁).inv (n + 1) = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
      HomologicalComplex.homologyMap_id]
  have hs3C :
      HomologicalComplex.homologyMap (tateComplexStandardHomIso T.X₃).inv n ≫
        HomologicalComplex.homologyMap (tateComplexStandardHomIso T.X₃).hom n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id,
      HomologicalComplex.homologyMap_id]
  -- Expand both bridge isos, then abbreviate every homology map / connecting map so the
  -- term-mode assembly below never re-typechecks the ill-shaped homology objects
  -- (`up ℤ` vs `(down ℤ).symm`), which defeats `rw`/`simp` motive elaboration.
  rw [hiso T.X₁ (n + 1), hiso T.X₃ n]
  set dG := (TateCohomology.map_tateComplexFunctor_shortExact hcoind).δ n (n + 1) rfl with hdG
  set dP := (completeStandardHomShortComplexRestricted_shortExact hT).δ n (n + 1) rfl with hdP
  set dQ := (completeStandardHomShortComplex_shortExact hT).δ n (n + 1) rfl with hdQ
  set dH := (TateCohomology.map_tateComplexFunctor_shortExact hT).δ n (n + 1) rfl with hdH
  set sfC := HomologicalComplex.homologyMap (tateComplexStandardHomIso T.X₃).hom n with hsfC
  set sfA := HomologicalComplex.homologyMap (tateComplexStandardHomIso T.X₁).hom (n + 1) with hsfA
  set siC := HomologicalComplex.homologyMap (tateComplexStandardHomIso T.X₃).inv n with hsiC
  set siA := HomologicalComplex.homologyMap (tateComplexStandardHomIso T.X₁).inv (n + 1) with hsiA
  set c1C := HomologicalComplex.homologyMap (tateComplexCoindHomIso T.X₃).hom n with hc1C
  set c1A := HomologicalComplex.homologyMap (tateComplexCoindHomIso T.X₁).hom (n + 1) with hc1A
  set opA := (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj T.X₁)
      (completeStandardResolutionRestricted (k := k) H)
      (completeStandardResolution k ↥H) (n + 1)).hom with hopA
  set opC := (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj T.X₃)
      (completeStandardResolutionRestricted (k := k) H)
      (completeStandardResolution k ↥H) n).hom with hopC
  -- Transport the standard connecting map through the (invertible) standard bridge:
  -- `dQ ≫ siA = siC ≫ dH`, the inverse form of factor 3 (`F3 : sfC ≫ dQ = dH ≫ sfA`).
  -- All steps are term-mode (`congrArg` + `Category.*`), avoiding `rw` motive
  -- typechecking, which chokes on the `up ℤ` vs `(down ℤ).symm` shape defeq.
  -- `calc`'s `Trans` resolution runs at reducible transparency and cannot bridge the
  -- `up ℤ` / `(down ℤ).symm` shape defeq on the intermediate morphism types, so every
  -- step is chained explicitly through `Eq.trans`, whose unification uses default
  -- transparency.
  have hmain : siC ≫ dH ≫ sfA = dQ :=
    (congrArg (siC ≫ ·) F3.symm).trans <|
      (Category.assoc siC sfC dQ).symm.trans <|
        (congrArg (· ≫ dQ) hs3C).trans (Category.id_comp dQ)
  have key : dQ ≫ siA = siC ≫ dH :=
    (congrArg (· ≫ siA) hmain.symm).trans <|
      ((Category.assoc siC (dH ≫ sfA) siA).trans
          (congrArg (siC ≫ ·) (Category.assoc dH sfA siA))).trans <|
        (congrArg (fun t => siC ≫ dH ≫ t) hs3A).trans
          (congrArg (siC ≫ ·) (Category.comp_id dH))
  -- Assemble the δ-square from the three factors (explicit `Eq.trans` chain).
  exact
    (Category.assoc dG c1A (opA ≫ siA)).symm.trans <|
      (congrArg (· ≫ opA ≫ siA) F1.symm).trans <|
        ((Category.assoc c1C dP (opA ≫ siA)).trans
            (congrArg (c1C ≫ ·) (Category.assoc dP opA siA).symm)).trans <|
          (congrArg (fun t => c1C ≫ t ≫ siA) F2).trans <|
            (congrArg (c1C ≫ ·)
                ((Category.assoc opC dQ siA).trans (congrArg (opC ≫ ·) key))).trans
              ((congrArg (c1C ≫ ·) (Category.assoc opC siC dH)).symm.trans
                (Category.assoc c1C (opC ≫ siC) dH).symm)

attribute [local instance] Fintype.ofFinite in
/-- **δ-naturality of the resolution-independence isomorphism**
(`foundations:restr-complete`, Lemma 1.19; δ-clause of `foundations:tate-les`,
`foundations:tate-cor-res` Prop. 1.20).  The resolution-independence isomorphism
`restrictedTateComplexHomologyIso` is a morphism of Tate long exact sequences:
for a short exact sequence `S : 0 → A → B → C → 0` of `G`-modules it intertwines
the Tate connecting map `δ` over `G` of the coinduced-restricted sequence
(`hcoind`, short exact by exactness of `Coind^{↥H}_G ∘ Res^G_H`) with the Tate
connecting map `δ` over `H` of the restricted sequence
(Mathlib's `Rep.shortExact_res`).

Thin corollary of the single-source-of-truth lemma
`tateCohomologyCoindIso_naturality_δ`, instantiated at
`T := restrictedShortComplex S H`: recall
`restrictedTateComplexHomologyIso A H n = tateCohomologyCoindIso (Res A) n` and
`(restrictedShortComplex S H).Xᵢ = Res S.Xᵢ` definitionally, so this is exactly
the core δ-square at `T := restrictedShortComplex S H`.  The coinduced-restricted
exactness witness `hcoind` is passed in by the caller (e.g. `Shapiro.coindRes_shortExact`),
avoiding a redundant named short-exactness declaration.

This is the δ-compatibility API required to prove the δ-commuting clauses
`tateRes_comp_tateδ` (`foundations-10-2-6-1`) and `tateδ_comp_tateCor`
(`foundations-10-2-6-2`). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19);
-- foundations:tate-cor-res (Prop. 1.20) — iso commutes with δ
theorem restrictedTateComplexHomologyIso_comp_tateδ {S : ShortComplex (Rep k G)}
    (hS : S.ShortExact) (H : Subgroup G) [Finite ↥H]
    (hcoind : ((restrictedShortComplex S H).map (Rep.coindFunctor k H.subtype)).ShortExact)
    (n : ℤ) :
    TateCohomology.δ hcoind n ≫
        (restrictedTateComplexHomologyIso S.X₁ H (n + 1)).hom =
      (restrictedTateComplexHomologyIso S.X₃ H n).hom ≫
        TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hS) n :=
  tateCohomologyCoindIso_naturality_δ ((Rep.shortExact_res H.subtype).2 hS) hcoind n

attribute [local instance] Fintype.ofFinite in
/-- **Tate `res` commutes with the connecting map `δ`** (`foundations:tate-cor-res`,
Prop. 1.20; δ-clause of `foundations:tate-les`).  For a short exact sequence
`S : 0 → A → B → C → 0` of `G`-modules, restriction to `H` forms a morphism of the
Tate long exact sequences, so `res^G_H` commutes with `δ`: it is naturality of the
Tate connecting map (`TateCohomology.δ_naturality`) for the restriction map of
Hom-complexes `restrictedRes`, transported along the resolution-independence iso
`restrictedTateComplexHomologyIso`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — res commutes with δ
theorem tateRes_comp_tateδ {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (H : Subgroup G) [Finite ↥H] (n : ℤ) :
    tateRes S.X₃ H n ≫ TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hS) n =
      TateCohomology.δ hS n ≫ tateRes S.X₁ H (n + 1) := by
  -- The coinduced-restricted short exact sequence over `G` (short exact because
  -- `Coind^{↥H}_G` is exact at finite index).
  have hcoind : ((restrictedShortComplex S H).map (Rep.coindFunctor k H.subtype)).ShortExact :=
    ((Rep.shortExact_res H.subtype).2 hS).map_of_exact (Rep.coindFunctor k H.subtype)
  -- The morphism of short exact sequences over `G` given componentwise by the
  -- adjunction unit `η : A ⟶ Coind^{↥H}_G (Res^G_H A)` of `Res ⊣ Coind`; its
  -- `tateComplex`-image is exactly `restrictedRes` (see `tateRes_eq_tateSh_comp`).
  let F : S ⟶ (restrictedShortComplex S H).map (Rep.coindFunctor k H.subtype) :=
    { τ₁ := (Rep.resCoindAdjunction k H.subtype).unit.app S.X₁
      τ₂ := (Rep.resCoindAdjunction k H.subtype).unit.app S.X₂
      τ₃ := (Rep.resCoindAdjunction k H.subtype).unit.app S.X₃
      comm₁₂ := ((Rep.resCoindAdjunction k H.subtype).unit.naturality S.f).symm
      comm₂₃ := ((Rep.resCoindAdjunction k H.subtype).unit.naturality S.g).symm }
  -- Square (1): naturality of `TateCohomology.δ` over `G` for the SES morphism `F`.
  -- `homologyMap (restrictedRes X H) m = (tateCohomologyFunctor m).map (η_X)`
  -- (the API lemma `homologyMap_restrictedRes`).
  have hsquare1 :
      HomologicalComplex.homologyMap (restrictedRes S.X₃ H) n ≫ TateCohomology.δ hcoind n =
        TateCohomology.δ hS n ≫ HomologicalComplex.homologyMap (restrictedRes S.X₁ H) (n + 1) := by
    rw [homologyMap_restrictedRes, homologyMap_restrictedRes]
    exact (TateCohomology.δ_naturality hS hcoind F n).symm
  -- Square (2): the resolution-independence iso commutes with `δ`
  -- (`restrictedTateComplexHomologyIso_comp_tateδ`).  Unfold `tateRes` and splice the two
  -- squares by a term-mode `Eq.trans` chain (the statement's `tateCohomology` is Mathlib's
  -- `(tateCohomologyFunctor n).obj`, which `rw`'s motive check does not identify with
  -- `homology (tateComplex –)`).
  simp only [tateRes]
  exact (Category.assoc _ _ _).trans <|
    (congrArg (HomologicalComplex.homologyMap (restrictedRes S.X₃ H) n ≫ ·)
        (restrictedTateComplexHomologyIso_comp_tateδ hS H hcoind n).symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ (restrictedTateComplexHomologyIso S.X₁ H (n + 1)).hom) hsquare1).trans
          (Category.assoc _ _ _)

attribute [local instance] Fintype.ofFinite in
/-- **Tate `cor` commutes with the connecting map `δ`** (`foundations:tate-cor-res`,
Prop. 1.20; δ-clause of `foundations:tate-les`).  Dual to `tateRes_comp_tateδ`:
naturality of the Tate connecting map (`TateCohomology.δ_naturality`) for the coset-sum
corestriction chain map `restrictedCor`, transported along the
resolution-independence iso `restrictedTateComplexHomologyIso`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — cor commutes with δ
theorem tateδ_comp_tateCor {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (H : Subgroup G) [Finite ↥H] (n : ℤ) :
    TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hS) n ≫ tateCor S.X₁ H (n + 1) =
      tateCor S.X₃ H n ≫ TateCohomology.δ hS n := by
  -- The coinduced-restricted short exact sequence over `G` (short exact because
  -- `Coind^{↥H}_G` is exact at finite index).
  have hcoind : ((restrictedShortComplex S H).map (Rep.coindFunctor k H.subtype)).ShortExact :=
    ((Rep.shortExact_res H.subtype).2 hS).map_of_exact (Rep.coindFunctor k H.subtype)
  -- The morphism of short exact sequences over `G` given componentwise by the
  -- finite-index coset-sum trace `coindResTrace : Coind^{↥H}_G (Res^G_H A) ⟶ A`
  -- (dual to the adjunction unit used for `tateRes`); its `tateComplex`-image is
  -- exactly `restrictedCor` (`restrictedCor = tateComplex.map (coindResTrace)`).
  let Gcor : (restrictedShortComplex S H).map (Rep.coindFunctor k H.subtype) ⟶ S :=
    { τ₁ := coindResTrace S.X₁ H
      τ₂ := coindResTrace S.X₂ H
      τ₃ := coindResTrace S.X₃ H
      comm₁₂ := (coindResTrace_naturality S.f H).symm
      comm₂₃ := (coindResTrace_naturality S.g H).symm }
  -- Square (1): naturality of `TateCohomology.δ` over `G` for the SES morphism `Gcor`.
  -- `homologyMap (restrictedCor X H) m = (tateCohomologyFunctor m).map (coindResTrace X H)`
  -- (the API lemma `homologyMap_restrictedCor`).
  have hsquare1 :
      TateCohomology.δ hcoind n ≫ HomologicalComplex.homologyMap (restrictedCor S.X₁ H) (n + 1) =
        HomologicalComplex.homologyMap (restrictedCor S.X₃ H) n ≫ TateCohomology.δ hS n := by
    rw [homologyMap_restrictedCor, homologyMap_restrictedCor]
    exact TateCohomology.δ_naturality hcoind hS Gcor n
  -- Square (a'): the resolution-independence iso commutes with `δ`, in `inv` form.
  -- Term-mode (defeq-tolerant, unlike `rw`'s motive check on the `up ℤ`/`down ℤ`
  -- homology shapes).  `ha : dG ≫ iA.hom = iC.hom ≫ dHc`.
  have ha := restrictedTateComplexHomologyIso_comp_tateδ hS H hcoind n
  have hsub : ((restrictedTateComplexHomologyIso S.X₃ H n).inv ≫ TateCohomology.δ hcoind n)
        ≫ (restrictedTateComplexHomologyIso S.X₁ H (n + 1)).hom
      = TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hS) n :=
    (Category.assoc _ _ _).trans <|
      (congrArg ((restrictedTateComplexHomologyIso S.X₃ H n).inv ≫ ·) ha).trans <|
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hS) n)
              (restrictedTateComplexHomologyIso S.X₃ H n).inv_hom_id).trans
            (Category.id_comp _)
  have hsquarea : TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hS) n
        ≫ (restrictedTateComplexHomologyIso S.X₁ H (n + 1)).inv
      = (restrictedTateComplexHomologyIso S.X₃ H n).inv ≫ TateCohomology.δ hcoind n :=
    (Iso.comp_inv_eq (restrictedTateComplexHomologyIso S.X₁ H (n + 1))).mpr hsub.symm
  -- Unfold `tateCor` and splice the two squares.  Term-mode `Eq.trans` chain
  -- (defeq-tolerant, unlike `rw`'s motive check on the `up ℤ`/`down ℤ` homology shapes).
  simp only [tateCor]
  set dHc := TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hS) n with hdHc
  set dG := TateCohomology.δ hcoind n with hdG
  set dS := TateCohomology.δ hS n with hdS
  set iA := (restrictedTateComplexHomologyIso S.X₁ H (n + 1)).inv with hiA
  set iC := (restrictedTateComplexHomologyIso S.X₃ H n).inv with hiC
  set cA := HomologicalComplex.homologyMap (restrictedCor S.X₁ H) (n + 1) with hcA
  set cC := HomologicalComplex.homologyMap (restrictedCor S.X₃ H) n with hcC
  -- Goal: `dHc ≫ iA ≫ cA = (iC ≫ cC) ≫ dS`.
  exact
    (Category.assoc dHc iA cA).symm.trans <|
      (congrArg (· ≫ cA) hsquarea).trans <|
        (Category.assoc iC dG cA).trans <|
          (congrArg (iC ≫ ·) hsquare1).trans (Category.assoc iC cC dS).symm


/-! ## Subgroup-of-subgroup change of coefficients (`foundations-10-2-7`)

Downstream tasks (`tate-nakayama-6-1`, `isClassModule_restrict`) need to identify
the Tate cohomology of a subgroup `K ⊆ ↥H` (computed on `Rep.res H.subtype C`)
with the Tate cohomology of its image `K.map H.subtype ⊆ G`.  This is an instance
of the group-relabeling change-of-group iso `tateCohomologyIsoOfCompatiblePair`
(`foundations-10-2-3-1-2`) applied to the injective equivalence
`Subgroup.equivMapOfInjective K H.subtype H.subtype_injective : ↥K ≃* ↥(K.map H.subtype)`,
whose defining property `(K.map H.subtype).subtype ∘ e = H.subtype ∘ K.subtype`
makes the two restricted coefficient modules literally equal. -/

attribute [local instance] Fintype.ofFinite in
/-- **Subgroup-of-subgroup Tate cohomology identification** (K ⊆ ↥H ⊆ G).
For `C : Rep k G`, a subgroup `H : Subgroup G`, a subgroup `K : Subgroup ↥H`, and
any `n : ℤ`, the Tate cohomology of `K` computed on the restricted module
`Rep.res H.subtype C` is isomorphic to the Tate cohomology of the image subgroup
`K.map H.subtype ⊆ G` computed on `C`:
`Ĥⁿ(K, Res^{↥H}_K Res^G_H C) ≅ Ĥⁿ(K.map H.subtype, Res^G_{K.map H.subtype} C)`.

This is `tateCohomologyIsoOfCompatiblePair` (`foundations-10-2-3-1-2`) at the
injective equivalence `e := Subgroup.equivMapOfInjective K H.subtype
H.subtype_injective : ↥K ≃* ↥(K.map H.subtype)`.  The compatible coefficient iso
`φ : Rep.res e.toMonoidHom B ≅ A` is an `eqToIso`: both modules are `Rep.res _ C`
for composite group homs, and functoriality of `Rep.res` in the group map
together with `(K.map H.subtype).subtype ∘ e = H.subtype ∘ K.subtype` (the
defining identity of `equivMapOfInjective`) makes those homs equal.  Holds for
all `n ∈ ℤ` and for arbitrary (not necessarily normal) subgroups. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20); foundations:change-of-group
noncomputable def tateCohomologySubgroupOfSubgroupIso (C : Rep k G) (H : Subgroup G)
    (K : Subgroup ↥H) [Finite ↥H] [Finite ↥K] [Finite ↥(K.map H.subtype)] (n : ℤ) :
    _root_.tateCohomology (Rep.res K.subtype (Rep.res H.subtype C)) n ≅
      _root_.tateCohomology (Rep.res (K.map H.subtype).subtype C) n :=
  -- `e : ↥K ≃* ↥(K.map H.subtype)`, `↑(e h) = H.subtype h` for `h : ↥K`.
  let e : ↥K ≃* ↥(K.map H.subtype) :=
    Subgroup.equivMapOfInjective K H.subtype H.subtype_injective
  -- The two composite group homs `↥K →* G` agree, so the restricted modules are equal.
  let φ : Rep.res e.toMonoidHom (Rep.res (K.map H.subtype).subtype C)
      ≅ Rep.res K.subtype (Rep.res H.subtype C) :=
    eqToIso (by
      have hcomp : (K.map H.subtype).subtype.comp e.toMonoidHom
          = H.subtype.comp K.subtype := by
        ext h
        exact Subgroup.coe_equivMapOfInjective_apply K H.subtype H.subtype_injective h
      rw [show Rep.res e.toMonoidHom (Rep.res (K.map H.subtype).subtype C)
            = Rep.res ((K.map H.subtype).subtype.comp e.toMonoidHom) C from rfl,
        show Rep.res K.subtype (Rep.res H.subtype C)
            = Rep.res (H.subtype.comp K.subtype) C from rfl,
        hcomp])
  (tateCohomologyIsoOfCompatiblePair e φ n).symm

/-! ## The `G/H`-norm operator `N_{G/H}` on `Ĥⁿ(H,A)` (normal `H`) (`foundations-10-2-3`)

For a NORMAL subgroup `H ◁ G`, conjugation by `σ ∈ G` induces an endomorphism
`tateConj` of `Ĥⁿ(H, Res^G_H A)`.  It is the compatible-pair Tate isomorphism
(`tateCohomologyIsoOfCompatiblePair`, `foundations-10-2-3-1-2`) for the group
automorphism `↥H ≃* ↥H`, `τ ↦ σ⁻¹τσ` (`(MulAut.conjNormal σ).symm`, which is an
automorphism of `↥H` precisely because `H` is normal, `σHσ⁻¹ = H`) together with
the coefficient automorphism `a ↦ σ·a` on `A`.  This is the Tate-range analogue
of `TateCohomology.conj` (`foundations:conj`, Prop. 1.18), specialised to the
normal case so that source and target coefficient modules coincide.

The conjugation endomorphism depends only on the coset `σH` (inner conjugations
act trivially on cohomology); the finite sum over `σH ∈ G/H` of these
endomorphisms is the **`G/H`-norm** `tateNormGH`, which is the value of
`res^G_H ∘ cor^H_G` on the Tate range (`foundations:tate-cor-res`, Prop. 1.20). -/

section NormGH

variable (A : Rep k G) (H : Subgroup G)

/-- The coefficient automorphism `a ↦ σ·a` on `A`, as a `k`-linear equivalence
of `A.V` with inverse `a ↦ σ⁻¹·a`. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
noncomputable def rhoLinearEquiv (σ : G) : A.V ≃ₗ[k] A.V :=
  LinearEquiv.ofLinearMap (A.ρ σ) (A.ρ σ⁻¹)
    (by ext v; simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
        ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self])
    (by ext v; simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
        ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self])

-- PORT (PORT_STANDARD.md §3 rule 3 / §5, task port-profinitecohomology-l01-6-1-1): transparent
-- wrapper — `LinearEquiv.ofLinearMap` of the two known maps `A.ρ σ`, `A.ρ σ⁻¹` (the fields
-- beyond them are proofs).
attribute [implicit_reducible] rhoLinearEquiv

omit [Finite G] in
@[simp] lemma rhoLinearEquiv_apply (σ : G) (v : A.V) :
    rhoLinearEquiv A σ v = A.ρ σ v := rfl

/-- **Conjugation compatible-coefficient isomorphism** for a normal subgroup
`H ◁ G` and `σ ∈ G`: the coefficient automorphism `a ↦ σ·a` intertwines the
`↥H`-representation `Rep.res H.subtype A` pulled back along conjugation
`τ ↦ σ⁻¹τσ` (`(MulAut.conjNormal σ).symm`) with `Rep.res H.subtype A` itself.

Equivariance is `ρ(σ)·ρ(σ⁻¹τσ) = ρ(τσ) = ρ(τ)·ρ(σ)` for `τ ∈ H`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
noncomputable def conjNormalCoeff [H.Normal] (σ : G) :
    Rep.res (MulAut.conjNormal σ).symm.toMonoidHom (Rep.res H.subtype A) ≅
      Rep.res H.subtype A :=
  Rep.mkIso <| Representation.Equiv.mk (rhoLinearEquiv A σ) <| by
    intro τ
    ext v
    simp only [LinearMap.coe_comp,
      Function.comp_apply, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      Subgroup.coe_subtype]
    rw [LinearEquiv.coe_toLinearMap, rhoLinearEquiv_apply, rhoLinearEquiv_apply,
      show ((MulAut.conjNormal σ).symm τ : G) = σ⁻¹ * (τ : G) * σ from
        MulAut.conjNormal_symm_apply σ τ,
      ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    congr 2
    group

-- PORT (PORT_STANDARD.md §3 rule 3 / §5, task port-profinitecohomology-l01-6-1-1): transparent
-- wrapper — `Rep.mkIso` of `Representation.Equiv.mk` of the named equivalence `rhoLinearEquiv A σ`
-- (the remaining field is the equivariance proof).
attribute [implicit_reducible] conjNormalCoeff

attribute [local instance] Fintype.ofFinite in
/-- **Conjugation endomorphism `σ_* : Ĥⁿ(H, Res A) ≅ Ĥⁿ(H, Res A)`** for a
normal subgroup `H ◁ G` and `σ ∈ G`, on the full Tate range `n ∈ ℤ`.

The compatible-pair Tate isomorphism (`tateCohomologyIsoOfCompatiblePair`) for
the conjugation group automorphism `(MulAut.conjNormal σ).symm : ↥H ≃* ↥H` and
the coefficient automorphism `conjNormalCoeff`.  Because `H` is normal this is an
endomorphism of `Ĥⁿ(H, Res^G_H A)`.  Tate-range analogue of
`TateCohomology.conj` (`foundations:conj`). -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
noncomputable def tateConj [Finite ↥H] [H.Normal] (σ : G) (n : ℤ) :
    _root_.tateCohomology (Rep.res H.subtype A) n ≅
      _root_.tateCohomology (Rep.res H.subtype A) n :=
  tateCohomologyIsoOfCompatiblePair (MulAut.conjNormal σ).symm (conjNormalCoeff A H σ) n

-- PORT (PORT_STANDARD.md §3 rule 3 / §5, task port-profinitecohomology-l01-6-1-1): transparent
-- wrapper — `tateCohomologyIsoOfCompatiblePair` at named arguments (an iso relabel).
attribute [implicit_reducible] tateConj

omit [Finite G] in
/-- Definitional bridge: the conjugation Tate iso `tateConj` is `homologyMap` of
the compatible-pair Tate *chain* iso.  It lets the δ-naturality squares be
assembled in cheap `homologyMap` language and converted to `tateConj` by a
syntactic `simp` rewrite, rather than by a deep `whnf` defeq that unfolds
`homologyFunctor.mapIso` at the composed Tate objects (ELABORATION.md 1). -/
-- blueprint.tex foundations:conj (Prop. 1.18) — tateConj as homologyMap of the chain iso
private lemma tateConj_hom_eq_homologyMap [Finite ↥H] [H.Normal] (σ : G) (m : ℤ) :
    (tateConj A H σ m).hom =
      HomologicalComplex.homologyMap
        (tateComplexIsoOfCompatiblePair (MulAut.conjNormal σ).symm
          (conjNormalCoeff A H σ)).hom m :=
  rfl

/-- **General conjugation compatible-coefficient isomorphism** for an *arbitrary*
subgroup `H ⊆ G` and `σ ∈ G`, the Tate-range analogue (and iso strengthening) of
the ordinary `TateCohomology.conjCoeff`.  The coefficient automorphism `a ↦ σ·a`
(`rhoLinearEquiv A σ`) intertwines the `↥(σHσ⁻¹)`-representation `Res H A` pulled
back along `conjHom H σ : σHσ⁻¹ →* H` (`τ' ↦ σ⁻¹τ'σ`) with `Res_(σHσ⁻¹) A`.

Equivariance is `ρ(σ)·ρ(σ⁻¹τ'σ) = ρ(τ'σ) = ρ(τ')·ρ(σ)` for `τ' ∈ σHσ⁻¹`, the
iso form of the `conjCoeff` equivariance. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — general (non-normal) Tate case
noncomputable def conjCoeffIso (σ : G) :
    Rep.res (conjHom H σ) (Rep.res H.subtype A) ≅
      Rep.res (conjSubgroup H σ).subtype A :=
  Rep.mkIso <| Representation.Equiv.mk (rhoLinearEquiv A σ) <| by
    intro τ'
    ext v
    simp only [LinearMap.coe_comp,
      Function.comp_apply, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      Subgroup.coe_subtype]
    rw [LinearEquiv.coe_toLinearMap, rhoLinearEquiv_apply, rhoLinearEquiv_apply,
      show (((MulAut.conj σ).subgroupMap H).symm τ' : G) = σ⁻¹ * (τ' : G) * σ from by
        simp [MulEquiv.subgroupMap_symm_apply, MulAut.conj_symm_apply],
      ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    congr 2
    group

/- The conjugate subgroup `σHσ⁻¹ = conjSubgroup H σ` is finite whenever `H` is
(they are isomorphic via `(MulAut.conj σ).subgroupMap H`), so `Ĥⁿ(σHσ⁻¹, -)` is
defined without assuming `DecidableEq G`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — finiteness of σHσ⁻¹
-- [Finite refactor] The former `fintypeConjSubgroup` instance manufactured a
-- SECOND `Fintype ↥(conjSubgroup H σ)` (via `Fintype.ofEquiv`), reintroducing
-- exactly the data-diamond the campaign-wide `attribute [local instance]
-- Fintype.ofFinite` is meant to kill. Under the ambient `[Finite G]`, the
-- conjugate subgroup is automatically `Finite` and `Fintype.ofFinite` supplies
-- its `Fintype` uniformly, so no bespoke instance is needed.

attribute [local instance] Fintype.ofFinite in
/-- **General (non-normal) conjugation isomorphism**
`σ_* : Ĥⁿ(H, Res A) ≅ Ĥⁿ(σHσ⁻¹, Res A)` for an *arbitrary* subgroup `H ⊆ G` and
`σ ∈ G`, on the full Tate range `n ∈ ℤ`.  This is the Tate-range analogue of the
ordinary `TateCohomology.conj` (`foundations:conj`, Prop. 1.18); unlike
`tateConj` (which requires `H` normal so that source and target coincide), this
lands in the conjugate subgroup `conjSubgroup H σ = σHσ⁻¹`.

It is the compatible-pair Tate isomorphism for the group isomorphism
`((MulAut.conj σ).subgroupMap H).symm : ↥(σHσ⁻¹) ≃* ↥H` (whose `toMonoidHom` is
`conjHom H σ`) and the coefficient isomorphism `conjCoeffIso`.  For normal `H`
this agrees with `tateConj` up to the identification `conjSubgroup H σ = H`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — general (non-normal) Tate case
noncomputable def tateConjGeneral [Finite ↥H] (σ : G) (n : ℤ) :
    _root_.tateCohomology (Rep.res H.subtype A) n ≅
      _root_.tateCohomology (Rep.res (conjSubgroup H σ).subtype A) n :=
  tateCohomologyIsoOfCompatiblePair ((MulAut.conj σ).subgroupMap H).symm
    (conjCoeffIso A H σ) n

omit [Finite G] in
/-- **Naturality of the conjugation coefficient morphism `conjNormalCoeff` in the
module.**  A `G`-morphism `ψ : A ⟶ A'` commutes with the conjugation coefficient
automorphisms (whose underlying map is `ρ σ`), because `ψ` is `G`-equivariant
(`hom_comm_apply ψ σ`).  This is the `Rep`-level naturality that exhibits
conjugation as a morphism of the restricted coefficient modules — the Tate-range
analogue of `TateCohomology.conjCoeff_naturality` (`ChangeCompat.lean`). -/
-- blueprint.tex foundations:conj (Prop. 1.18) — naturality of conjNormalCoeff in A
lemma conjNormalCoeff_naturality [H.Normal] (σ : G) {A A' : Rep k G} (ψ : A ⟶ A') :
    (Rep.resFunctor (MulAut.conjNormal σ).symm.toMonoidHom).map
          ((Rep.resFunctor H.subtype).map ψ)
        ≫ (conjNormalCoeff A' H σ).hom
      = (conjNormalCoeff A H σ).hom ≫ (Rep.resFunctor H.subtype).map ψ := by
  ext x
  exact (hom_comm_apply ψ σ x).symm

omit [Finite G] in
attribute [local instance] Fintype.ofFinite in
/-- **Module-naturality of the compatible-pair Tate CHAIN iso for conjugation**
(`foundations:conj`, Prop. 1.18).  For a NORMAL subgroup `H ◁ G`, `σ : G` and a
`G`-morphism `ψ : A ⟶ A'`, the conjugation compatible-pair Tate chain iso
`Θ_M = tateComplexIsoOfCompatiblePair (MulAut.conjNormal σ).symm (conjNormalCoeff M H σ)`
is natural in the coefficient module: the square with vertical maps
`tateComplex.map (Res ψ)` and horizontal maps `Θ_A`, `Θ_{A'}` commutes at the
chain level.

This exhibits conjugation as a morphism of Tate complexes and is the ingredient
the assembly task needs to turn `Θ` into a morphism of short exact sequences of
Tate complexes.  It combines `relabelTate_naturality` (module-naturality of the
group-relabeling half, `TateGroupIso.lean`) with `conjNormalCoeff_naturality`
(equivariance of the coefficient half) via functoriality of `tateComplex.map`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
theorem tateComplexIsoOfCompatiblePair_conjNormalCoeff_naturality
    [Finite ↑↑H] [H.Normal] (σ : G) {A A' : Rep k G} (ψ : A ⟶ A') :
    (tateComplexIsoOfCompatiblePair (MulAut.conjNormal σ).symm (conjNormalCoeff A H σ)).hom
        ≫ tateComplex.map ((Rep.resFunctor H.subtype).map ψ)
      = tateComplex.map ((Rep.resFunctor H.subtype).map ψ)
        ≫ (tateComplexIsoOfCompatiblePair (MulAut.conjNormal σ).symm
            (conjNormalCoeff A' H σ)).hom :=
  -- The chain-level compatible-pair naturality square at the coefficient square
  -- `conjNormalCoeff_naturality`.
  (tateComplexIsoOfCompatiblePair_naturality (MulAut.conjNormal σ).symm
    (conjNormalCoeff A H σ) (conjNormalCoeff A' H σ) _ _ (conjNormalCoeff_naturality H σ ψ)).symm

omit [Finite G] in
/-- **Positive-degree anchor for inner-conjugation triviality on Tate cohomology**
(`foundations:conj`, Prop. 1.18): for a normal `H ◁ G`, `η ∈ H`, and every
`n ≥ 1`, the conjugation endomorphism `tateConj A H η` is the identity on
`Ĥⁿ(H, Res^G_H A)`.

Proof: in the ordinary range `n ≥ 1` the compatible-pair Tate map agrees, under
the comparison isomorphism `Ĥⁿ ≅ Hⁿ` (`tateCohomologyIsoGroupCohomology`), with
the ordinary functoriality map `groupCohomology.map (conjNormal η).symm.toMonoidHom
(conjNormalCoeff A H η).hom n` (`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`).
The conjugation automorphism `(conjNormal η).symm : ↥H ≃* ↥H` is `conjHom H η`
precomposed with the inclusion `↥H ↪ ↥(conjSubgroup H η)` (both send `τ ↦ η⁻¹τη`),
so that ordinary map is the ordinary conjugation endomorphism `conjEndo A H η n`,
which is the identity by the already-proven `conjEndo_eq_id_of_mem`.  This is the
`n ≥ 1` base of `tateConj_mem_eq_refl` (`foundations-10-2-3-2-1-3` extends it to
all `n : ℤ` by dimension shifting). -/
-- blueprint.tex foundations:conj (Prop. 1.18) — n ≥ 1 anchor
lemma tateConj_mem_eq_refl_pos [Finite ↥H] [H.Normal] (η : G) (hη : η ∈ H)
    (n : ℕ) [NeZero n] :
    tateConj A H η (n : ℤ) = Iso.refl _ := by
  -- Bridge: `(conjNormal η).symm.toMonoidHom = conjHom H η ∘ (↥H ↪ ↥(conjSubgroup H η))`.
  have hf : (MulAut.conjNormal η).symm.toMonoidHom
      = (conjHom H η).comp (Subgroup.inclusion (conjSubgroup_eq_self H η).ge) := by
    ext τ
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conjNormal_symm_apply,
      conjHom, MulEquiv.subgroupMap_symm_apply, MulAut.conj_symm_apply, Subgroup.coe_inclusion]
  -- The ordinary functoriality map is the ordinary conjugation endomorphism `= 𝟙`.
  have hHeq : H = conjSubgroup H η := (conjSubgroup_eq_self H η).symm
  have e0 : Rep.res (Subgroup.inclusion (conjSubgroup_eq_self H η).ge)
        (Rep.res (conjSubgroup H η).subtype A) = Rep.res H.subtype A := rfl
  have hmap : groupCohomology.map (MulAut.conjNormal η).symm.toMonoidHom
      (conjNormalCoeff A H η).hom n = 𝟙 _ := by
    have hunder : ((conjNormalCoeff A H η).hom).hom.toLinearMap
        = ((Rep.resFunctor (Subgroup.inclusion (conjSubgroup_eq_self H η).ge)).map
              (conjCoeff A H η) ≫ (eqToHom e0)).hom.toLinearMap := by
      ext v
      change ((conjNormalCoeff A H η).hom).hom v
          = (Hom.hom (eqToHom e0)) (((conjCoeff A H η)).hom v)
      rw [hom_eqToHom_incl_apply hHeq A]
      simp only [conjNormalCoeff, conjCoeff, Rep.mkIso, Representation.Equiv.mk,
        LinearMap.intertwiningMap_of_isIntertwiningMap]
      rfl
    rw [groupCohomology.map_congr hf (φ := (conjNormalCoeff A H η).hom) (ψ := _) hunder n,
      groupCohomology.map_comp, map_inclusion_eqToHom hHeq A n]
    exact conjEndo_eq_id_of_mem A H η hη n
  -- Transport across the Tate ≅ ordinary comparison in degree `n ≥ 1`.
  have hcmp := tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
    (MulAut.conjNormal η).symm (conjNormalCoeff A H η) n
  rw [hmap, Category.comp_id] at hcmp
  apply Iso.ext
  simp only [Iso.refl_hom]
  rw [tateConj]
  rw [← cancel_mono (tateCohomologyIsoGroupCohomology (Rep.res H.subtype A) n).hom,
    Category.id_comp]
  exact hcmp

omit [Finite G] in
attribute [local instance] Fintype.ofFinite in
/-- Compatibility of `tateConj` with the transport `eqToHom` induced by an
equality of coefficient modules and of degrees.  Both sides are the conjugation
endomorphism transported along the identification of the two Tate groups, so the
square commutes; proved by substituting the equalities, after which every
`eqToHom` collapses to the identity.  This is the bookkeeping used to thread
`tateConj` through the degree/module corrections `eqToIso` inside the iterated
Tate dimension shifts. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:dim-shift
lemma tateConj_eqToHom_naturality [Finite ↥H] [H.Normal] (η : G)
    {B B' : Rep.{u} k G} (hB : B = B') {m m' : ℤ} (hm : m = m')
    (e : _root_.tateCohomology (Rep.res H.subtype B) m
        = _root_.tateCohomology (Rep.res H.subtype B') m') :
    (tateConj B H η m).hom ≫ (eqToIso e).hom
      = (eqToIso e).hom ≫ (tateConj B' H η m').hom := by
  subst hB; subst hm
  simp

attribute [local instance] Fintype.ofFinite in
-- Elaboration note: the δ-square is assembled in the *iterated*-map form
-- `((shiftUpShortComplex A).map resFunctor).map tateComplexFunctor` (matching
-- `map_tateComplexFunctor_shortExact hSE`) and the `tateConj ↔ homologyMap`
-- conversion is done syntactically via `tateConj_hom_eq_homologyMap`; this
-- retires the former `maxHeartbeats 4000000` override (now ≈24k heartbeats,
-- builds at the default 200000).  See ELABORATION.md 1/12.
/-- **δ-naturality of `tateConj` under the one-step positive Tate dimension
shift** (`foundations:conj`, Prop. 1.18; `foundations:dim-shift`).

For a NORMAL subgroup `H ◁ G`, `σ : G` and every `n : ℤ`, the conjugation
endomorphism `tateConj` commutes with the one-step Tate dimension-shift
isomorphism `tateShiftUpStepIso` (the connecting iso `Ĥⁿ(H, Res A) ≅
Ĥⁿ⁻¹(H, Res A₁)` of the defining SES `0 → A → Ind_G A → A₁ → 0`, with
`A₁ = shiftUp A`).  The coefficient module changes `A ⇝ shiftUp A`, so the
conjugation compatible pair `conjNormalCoeff` must be shown compatible with the
shift short exact sequence.

This is the Tate-range analogue of the ordinary-range single-step naturality
`TateCohomology.conj_shiftUp_δ_naturality` (`ChangeCompat.lean`): the commuting
square `δ ∘ σ_* = σ_* ∘ δ` that lets triviality of inner conjugations propagate
across degrees. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:dim-shift
theorem tateConj_tateShiftUpStep_naturality [Finite ↥H] [H.Normal] (σ : G) (n : ℤ) :
    (tateConj A H σ n).hom ≫ (tateShiftUpStepIso A H n).hom
      = (tateShiftUpStepIso A H n).hom ≫ (tateConj (shiftUp A) H σ (n - 1)).hom := by
  -- The shift SES `0 → A → Ind_G A → A₁ → 0` restricted to `H`.
  have hSE : ((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).ShortExact :=
    shiftUpShortComplex_res_shortExact A H
  -- The one-step positive shift iso is the inverse of `TateCohomology.δ hSE (n-1)` (degree
  -- corrected), so we reconstruct the `IsIso` witness exactly as in
  -- `tateShiftUpStepIso` (`DimensionShift.lean`).
  have hz1 : CategoryTheory.Limits.IsZero (tateCohomology (Rep.res H.subtype (ind A)) (n - 1)) :=
    isZero_tateCohomology_ind A H (n - 1)
  have hz2 :
      CategoryTheory.Limits.IsZero (tateCohomology (Rep.res H.subtype (ind A)) (n - 1 + 1)) :=
    isZero_tateCohomology_ind A H (n - 1 + 1)
  have hmono : Mono (TateCohomology.δ hSE (n - 1)) :=
    (TateCohomology.exact₃ hSE (n - 1)).mono_g (hz1.eq_of_src _ _)
  have hepi : Epi (TateCohomology.δ hSE (n - 1)) :=
    (TateCohomology.exact₁ hSE (n - 1)).epi_f (hz2.eq_of_tgt _ _)
  have hdiso : IsIso (TateCohomology.δ hSE (n - 1)) := isIso_of_mono_of_epi _
  -- Package the connecting map as an explicit iso whose endpoints are spelled as
  -- `Rep.res`-typed Tate groups (definitionally the SES's `X₃`/`X₁`) so that the
  -- later `rw`s composing it with `tateConj` are type-correct on the nose.  The
  -- `IsIso` witness `hdiso` is passed explicitly to avoid re-synthesising it at
  -- the ascribed endpoints.
  let d : _root_.tateCohomology (Rep.res H.subtype (shiftUp A)) (n - 1)
        ≅ _root_.tateCohomology (Rep.res H.subtype A) (n - 1 + 1) :=
    @asIso _ _ _ _ (TateCohomology.δ hSE (n - 1)) hdiso
  -- Conjugation as a morphism of the SES of Tate complexes: the components are
  -- the compatible-pair Tate chain isos `Θ_•`, naturality is
  -- `tateComplexIsoOfCompatiblePair_conjNormalCoeff_naturality`
  -- (`foundations-10-2-3-2-1-2-1`).  Phrased directly in the *iterated*-map form
  -- `(S.map resFunctor).map tateComplexFunctor` (matching
  -- `map_tateComplexFunctor_shortExact hSE`), rather than via `mapNatTrans` over
  -- the composite functor `resFunctor ⋙ tateComplexFunctor`; this avoids the
  -- `.map (F ⋙ G)` vs `(.map F).map G` short-complex functor defeq that otherwise
  -- forces a multi-million-heartbeat `whnf` when `δ_naturality` builds its snake
  -- input (ELABORATION.md 1/12; mirrors `ChangeCompat.conj_shiftUp_δ_naturality`).
  let φ : (((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).map
              (tateComplexFunctor k ↥H))
        ⟶ (((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).map
              (tateComplexFunctor k ↥H)) :=
    { τ₁ := (tateComplexIsoOfCompatiblePair (MulAut.conjNormal σ).symm
                (conjNormalCoeff (shiftUpShortComplex A).X₁ H σ)).hom
      τ₂ := (tateComplexIsoOfCompatiblePair (MulAut.conjNormal σ).symm
                (conjNormalCoeff (shiftUpShortComplex A).X₂ H σ)).hom
      τ₃ := (tateComplexIsoOfCompatiblePair (MulAut.conjNormal σ).symm
                (conjNormalCoeff (shiftUpShortComplex A).X₃ H σ)).hom
      comm₁₂ :=
        tateComplexIsoOfCompatiblePair_conjNormalCoeff_naturality (H := H) σ
          (shiftUpShortComplex A).f
      comm₂₃ :=
        tateComplexIsoOfCompatiblePair_conjNormalCoeff_naturality (H := H) σ
          (shiftUpShortComplex A).g }
  -- Snake-lemma naturality of the connecting map for this morphism of SES.
  have hδ := HomologicalComplex.HomologySequence.δ_naturality φ
    (TateCohomology.map_tateComplexFunctor_shortExact hSE)
    (TateCohomology.map_tateComplexFunctor_shortExact hSE) (n - 1) (n - 1 + 1) rfl
  -- Read the homology maps as `tateConj` and `δ` as `d.hom` (all definitional).
  have key : d.hom ≫ (tateConj A H σ (n - 1 + 1)).hom
      = (tateConj (shiftUp A) H σ (n - 1)).hom ≫ d.hom := by
    simp only [tateConj_hom_eq_homologyMap]
    exact hδ
  -- Invert `d` to move `tateConj` past the connecting iso.
  have key2 : (tateConj A H σ (n - 1 + 1)).hom ≫ d.inv
      = d.inv ≫ (tateConj (shiftUp A) H σ (n - 1)).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, ← key, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  -- Degree-correction identity between `n` and `(n-1)+1`.
  have hpf : tateCohomology (Rep.res H.subtype A) n
      = tateCohomology (Rep.res H.subtype A) (n - 1 + 1) := by
    rw [show n - 1 + 1 = n from by omega]
  -- Present `tateShiftUpStepIso` as `eqToHom ≫ d.inv` (its API lemma).
  have hstep : (tateShiftUpStepIso A H n).hom
      = (eqToIso hpf).hom ≫ d.inv := tateShiftUpStepIso_hom_eq A H n hSE hpf hdiso
  have hcomm := tateConj_eqToHom_naturality H σ (show (A : Rep.{u} k G) = A from rfl)
    (show n = n - 1 + 1 from by omega) hpf
  rw [hstep, ← Category.assoc, hcomm, Category.assoc, key2, Category.assoc]

attribute [local instance] Fintype.ofFinite in
-- Elaboration note: as for the up-shift, the iterated-map δ-square plus the
-- syntactic `tateConj_hom_eq_homologyMap` conversion retire the former
-- `maxHeartbeats 4000000` override (now ≈25k heartbeats, default budget).
/-- **δ-naturality of `tateConj` under the one-step negative Tate dimension
shift** (`foundations:conj`, Prop. 1.18; `foundations:dim-shift`).

For a NORMAL subgroup `H ◁ G`, `σ : G` and every `n : ℤ`, the conjugation
endomorphism `tateConj` commutes with the one-step down-shift isomorphism
`tateShiftDownStepIso` (the connecting iso `Ĥⁿ(H, Res A) ≅ Ĥⁿ⁺¹(H, Res A₋₁)` of
the defining SES `0 → A₋₁ → Ind_G A → A → 0`, with `A₋₁ = shiftDown A`).  The
coefficient module changes `A ⇝ shiftDown A`.  Down-shift companion of
`tateConj_tateShiftUpStep_naturality`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:dim-shift
theorem tateConj_tateShiftDownStep_naturality [Finite ↥H] [H.Normal] (σ : G) (n : ℤ) :
    (tateConj A H σ n).hom ≫ (tateShiftDownStepIso A H n).hom
      = (tateShiftDownStepIso A H n).hom ≫ (tateConj (shiftDown A) H σ (n + 1)).hom := by
  -- The shift SES `0 → A₋₁ → Ind_G A → A → 0` restricted to `H`.  Here the
  -- one-step negative shift iso *is* `TateCohomology.δ hSE n` (no inversion needed).
  have hSE : ((shiftDownShortComplex A).map (Rep.resFunctor H.subtype)).ShortExact :=
    (Rep.shortExact_res H.subtype).2 (shiftDownShortComplex_shortExact A)
  -- Conjugation as a morphism of the SES of Tate complexes (iterated-map form, as
  -- for the up-shift): components are the compatible-pair Tate chain isos `Θ_•`,
  -- phrased over `(S.map resFunctor).map tateComplexFunctor` to match
  -- `map_tateComplexFunctor_shortExact hSE` and dodge the composite-functor `whnf`.
  let φ : (((shiftDownShortComplex A).map (Rep.resFunctor H.subtype)).map
              (tateComplexFunctor k ↥H))
        ⟶ (((shiftDownShortComplex A).map (Rep.resFunctor H.subtype)).map
              (tateComplexFunctor k ↥H)) :=
    { τ₁ := (tateComplexIsoOfCompatiblePair (MulAut.conjNormal σ).symm
                (conjNormalCoeff (shiftDownShortComplex A).X₁ H σ)).hom
      τ₂ := (tateComplexIsoOfCompatiblePair (MulAut.conjNormal σ).symm
                (conjNormalCoeff (shiftDownShortComplex A).X₂ H σ)).hom
      τ₃ := (tateComplexIsoOfCompatiblePair (MulAut.conjNormal σ).symm
                (conjNormalCoeff (shiftDownShortComplex A).X₃ H σ)).hom
      comm₁₂ :=
        tateComplexIsoOfCompatiblePair_conjNormalCoeff_naturality (H := H) σ
          (shiftDownShortComplex A).f
      comm₂₃ :=
        tateComplexIsoOfCompatiblePair_conjNormalCoeff_naturality (H := H) σ
          (shiftDownShortComplex A).g }
  have hδ := HomologicalComplex.HomologySequence.δ_naturality φ
    (TateCohomology.map_tateComplexFunctor_shortExact hSE)
    (TateCohomology.map_tateComplexFunctor_shortExact hSE) n (n + 1) rfl
  have key : TateCohomology.δ hSE n ≫ (tateConj (shiftDown A) H σ (n + 1)).hom
      = (tateConj A H σ n).hom ≫ TateCohomology.δ hSE n := by
    simp only [tateConj_hom_eq_homologyMap]
    exact hδ
  rw [tateShiftDownStepIso_hom_eq A H n hSE]
  exact key.symm

/-- **δ-naturality of `tateConj` under the iterated negative Tate dimension
shift** (`foundations:conj`, Prop. 1.18; `foundations:dim-shift`).

For a NORMAL `H ◁ G`, `η : G`, `n : ℤ` and `p : ℕ`, the conjugation endomorphism
`tateConj` commutes with the iterated two-sided down-shift isomorphism
`tateShiftDownIso A H n p : Ĥⁿ(H, Res A) ≅ Ĥⁿ⁺ᵖ(H, Res A₋ₚ)`.  Obtained by
induction on `p` from the one-step naturality `tateConj_tateShiftDownStep_naturality`
and the transport bookkeeping `tateConj_eqToHom_naturality`.  Tate-range analogue
of the ordinary iterated square `conj_shiftUpIter_δ_naturality`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:dim-shift
lemma tateConj_tateShiftDownIso_naturality [Finite ↥H] [H.Normal] (η : G) (n : ℤ) :
    ∀ (p : ℕ),
      (tateConj A H η n).hom ≫ (tateShiftDownIso A H n p).hom
        = (tateShiftDownIso A H n p).hom
            ≫ (tateConj (shiftDownIter A p) H η (n + p)).hom
  | 0 => by
      simp only [tateShiftDownIso]
      exact tateConj_eqToHom_naturality H η rfl (by simp) _
  | (p + 1) => by
      simp only [tateShiftDownIso, Iso.trans_hom, Category.assoc]
      slice_lhs 1 2 => rw [tateConj_tateShiftDownIso_naturality η n p]
      slice_lhs 2 3 => rw [tateConj_tateShiftDownStep_naturality (shiftDownIter A p) H η (n + p)]
      slice_lhs 3 4 => rw [tateConj_eqToHom_naturality H η
        (by rw [shiftDownIter_succ])
        (show (n + (p : ℤ)) + 1 = n + ((p + 1 : ℕ) : ℤ) by push_cast; ring) _]

/-- **Inner conjugations act trivially on Tate cohomology** (`foundations:conj`,
Prop. 1.18): for `η ∈ H` the conjugation endomorphism `tateConj A H η` is the
identity on `Ĥⁿ(H, Res^G_H A)` for every `n : ℤ`.  This is the Tate-range
analogue of the ordinary statement that `H` acts trivially on `Hⁿ(H, A)`
(`foundations-7-1-2`); the blueprint proves it by dimension shifting the
degree-0 (norm-quotient) statement across the whole range.  It is the core
content underlying the coset-independence of `tateConj`.

Proof: for arbitrary `n : ℤ` pick `p : ℕ` large enough that `n + p ≥ 1`; on the
shifted module `A₋ₚ = shiftDownIter A p` the positive-degree anchor
`tateConj_mem_eq_refl_pos` gives triviality in degree `n + p ≥ 1`.  The iterated
down-shift naturality `tateConj_tateShiftDownIso_naturality` transports this back
to degree `n` on `A`, cancelling against the isomorphism `tateShiftDownIso`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:dim-shift
lemma tateConj_mem_eq_refl [Finite ↥H] [H.Normal] (η : G) (hη : η ∈ H) (n : ℤ) :
    tateConj A H η n = Iso.refl _ := by
  set p : ℕ := (1 - n).toNat with hpdef
  have hge : 1 ≤ n + (p : ℤ) := by
    have := Int.self_le_toNat (1 - n)
    omega
  set m : ℕ := (n + (p : ℤ)).toNat with hmdef
  have hmcast : (m : ℤ) = n + (p : ℤ) := Int.toNat_of_nonneg (by omega)
  have : NeZero m := ⟨by omega⟩
  have anchor := tateConj_mem_eq_refl_pos (A := (shiftDownIter A p : Rep.{u} k G)) H η hη m
  rw [hmcast] at anchor
  have nat := tateConj_tateShiftDownIso_naturality A H η n p
  rw [anchor] at nat
  simp only [Iso.refl_hom, Category.comp_id] at nat
  apply Iso.ext
  simp only [Iso.refl_hom]
  rw [← cancel_mono (tateShiftDownIso A H n p).hom, Category.id_comp]
  exact nat

/-- **Coset-independence of conjugation** (`foundations:conj`, Prop. 1.18): the
conjugation endomorphism `tateConj` depends only on the coset `σH ∈ G/H`, i.e.
for `σ ∈ G` and `η ∈ H` we have `tateConj (σ * η) = tateConj σ`.  Equivalently,
inner conjugations (`σ ∈ H`) act trivially on `Ĥⁿ(H, Res A)`.  This is the
fact that makes the coset sum `tateNormGH` well defined; it follows from the
multiplicativity of `tateConj` (`tateCohomologyIsoOfCompatiblePair_trans`)
together with `tateConj_mem_eq_refl`. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
lemma tateConj_mul_mem [Finite ↥H] [H.Normal] (σ : G) (η : G) (hη : η ∈ H) (n : ℤ) :
    tateConj A H (σ * η) n = tateConj A H σ n := by
  -- The group automorphism `e_{ση} = (conjNormal (σ*η)).symm` factors as
  -- `e_σ.trans e_η` because `conjNormal` is a monoid hom (`conjNormal (σ*η) =
  -- conjNormal σ * conjNormal η`), and taking `.symm` reverses the composition.
  have hg : (MulAut.conjNormal (H := H) (σ * η)).symm
      = (MulAut.conjNormal (H := H) σ).symm.trans (MulAut.conjNormal (H := H) η).symm := by
    ext τ
    simp only [MulEquiv.coe_trans, Function.comp_apply, MulAut.conjNormal_symm_apply]
    group
  -- Multiplicativity of the compatible-pair Tate isomorphism.
  have htrans := tateCohomologyIsoOfCompatiblePair_trans
    (A := Rep.res H.subtype A) (B := Rep.res H.subtype A) (C := Rep.res H.subtype A)
    (MulAut.conjNormal σ).symm (MulAut.conjNormal η).symm
    (conjNormalCoeff A H σ) (conjNormalCoeff A H η) n
  calc
    tateConj A H (σ * η) n
        = tateCohomologyIsoOfCompatiblePair
            ((MulAut.conjNormal σ).symm.trans (MulAut.conjNormal η).symm)
            ((Iso.refl _ :
                Rep.res ((MulAut.conjNormal σ).symm.trans
                    (MulAut.conjNormal η).symm).toMonoidHom (Rep.res H.subtype A) ≅
                  Rep.res (MulAut.conjNormal σ).symm.toMonoidHom
                    (Rep.res (MulAut.conjNormal η).symm.toMonoidHom (Rep.res H.subtype A)))
              ≪≫ (Rep.resFunctor (MulAut.conjNormal σ).symm.toMonoidHom).mapIso
                    (conjNormalCoeff A H η)
              ≪≫ conjNormalCoeff A H σ) n := by
          refine tateCohomologyIsoOfCompatiblePair_congr_group
            (conjNormalCoeff A H (σ * η)) _ n hg ?_
          -- Underlying-map identity `ρ(ση) = ρ(σ) ∘ ρ(η)`.
          simp only [conjNormalCoeff, Iso.trans_hom, Iso.refl_hom,
            Category.id_comp,
            Rep.mkIso_hom_hom_toLinearMap, Equiv.toLinearMap_mk']
          ext v
          simp only [
            Representation.IntertwiningMap.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
            rhoLinearEquiv_apply, map_mul, mul_apply_eq_comp]
          rfl
    _ = tateCohomologyIsoOfCompatiblePair (MulAut.conjNormal η).symm
              (conjNormalCoeff A H η) n
            ≪≫ tateCohomologyIsoOfCompatiblePair (MulAut.conjNormal σ).symm
              (conjNormalCoeff A H σ) n := htrans
    _ = tateConj A H η n ≪≫ tateConj A H σ n := rfl
    _ = tateConj A H σ n := by
          rw [tateConj_mem_eq_refl A H η hη n]; exact Iso.refl_trans _

variable [Finite ↥H] [Finite (G ⧸ H)]

attribute [local instance] Fintype.ofFinite in
/-- **The `G/H`-norm operator `N_{G/H}` on `Ĥⁿ(H, Res^G_H A)`** for a normal
subgroup `H ◁ G` (`foundations:tate-cor-res`, Prop. 1.20).

The finite sum over `σH ∈ G/H` of the conjugation endomorphisms `tateConj`,
evaluated at canonical coset representatives `Quotient.out`.  By coset-
independence (`tateConj_mul_mem`) each summand depends only on the coset, so this
is the sum over `G/H` of the conjugation automorphisms as stated in the
blueprint.  This is the value of `res^G_H ∘ cor^H_G` on the Tate range. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — res∘cor = N_{G/H}
noncomputable def tateNormGH [H.Normal] (n : ℤ) :
    _root_.tateCohomology (Rep.res H.subtype A) n ⟶
      _root_.tateCohomology (Rep.res H.subtype A) n :=
  ∑ x : G ⧸ H, (tateConj A H (Quotient.out x) n).hom

-- **`res^G_H ∘ cor^H_G = N_{G/H}` on `Ĥⁿ(H, Res^G_H A)`, full Tate range `n ∈ ℤ`**
-- (`tateRes_comp_tateCor_normal`, blueprint.tex foundations:tate-cor-res, Prop. 1.20).
-- RELOCATED downstream to `CFT/Foundations/TateResCorBridge.lean`: its proof
-- consumes the positive-degree Tate ↔ ordinary agreement lemmas
-- (`tateRes_comp_iso_hom`, `tateCor_comp_iso_hom`) which themselves rest on the
-- Shapiro resolution-comparison machinery and therefore live in that module
-- (they cannot be closed in `TateChangeOfGroup` without a circular import).

omit [Finite G] [Finite (G ⧸ H)] in
/-- **Per-summand ordinary-range bridge for conjugation** (`foundations:conj`,
Prop. 1.18; `foundations:tate-cor-res`, Prop. 1.20).  For a normal subgroup
`H ◁ G`, `σ ∈ G` and `n ≥ 1`, the Tate conjugation endomorphism `tateConj A H σ`
agrees, under the comparison isomorphism `Ĥⁿ ≅ Hⁿ`
(`tateCohomologyIsoGroupCohomology`), with the ordinary conjugation
`TateCohomology.conj A H σ` transported along `σHσ⁻¹ = H`
(`conjSubgroup_of_normal`) — exactly the summand shape appearing in `quotNorm`.

Specialisation of `tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`
at the conjugation pair `((MulAut.conjNormal σ).symm, conjNormalCoeff A H σ)`,
combined with the identification of `groupCohomology.map` of that pair with the
ordinary conjugation `conj` (the same computation as `tateConj_mem_eq_refl_pos`,
without the inner-triviality conclusion). -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
lemma tateConj_hom_comp_isoGroupCohomology [H.Normal] (σ : G) (n : ℕ) [NeZero n] :
    (tateConj A H σ (n : ℤ)).hom
        ≫ (tateCohomologyIsoGroupCohomology (Rep.res H.subtype A) n).hom
      = (tateCohomologyIsoGroupCohomology (Rep.res H.subtype A) n).hom
        ≫ conj A H σ n
          ≫ eqToHom (congrArg (fun K : Subgroup G => groupCohomology (Rep.res K.subtype A) n)
              (conjSubgroup_of_normal H σ)) := by
  -- Bridge: `(conjNormal σ).symm.toMonoidHom = conjHom H σ ∘ (↥H ↪ ↥(conjSubgroup H σ))`.
  have hf : (MulAut.conjNormal σ).symm.toMonoidHom
      = (conjHom H σ).comp (Subgroup.inclusion (conjSubgroup_eq_self H σ).ge) := by
    ext τ
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conjNormal_symm_apply,
      conjHom, MulEquiv.subgroupMap_symm_apply, MulAut.conj_symm_apply, Subgroup.coe_inclusion]
  have hHeq : H = conjSubgroup H σ := (conjSubgroup_eq_self H σ).symm
  have e0 : Rep.res (Subgroup.inclusion (conjSubgroup_eq_self H σ).ge)
        (Rep.res (conjSubgroup H σ).subtype A) = Rep.res H.subtype A := rfl
  -- The ordinary functoriality map of the conjugation pair is `conj ≫ eqToHom`.
  have hmap : groupCohomology.map (MulAut.conjNormal σ).symm.toMonoidHom
      (conjNormalCoeff A H σ).hom n
      = conj A H σ n ≫ eqToHom (congrArg (fun K : Subgroup G =>
          groupCohomology (Rep.res K.subtype A) n) (conjSubgroup_of_normal H σ)) := by
    have hunder : ((conjNormalCoeff A H σ).hom).hom.toLinearMap
        = ((Rep.resFunctor (Subgroup.inclusion (conjSubgroup_eq_self H σ).ge)).map
              (conjCoeff A H σ) ≫ (eqToHom e0)).hom.toLinearMap := by
      ext v
      change ((conjNormalCoeff A H σ).hom).hom v
          = (Hom.hom (eqToHom e0)) (((conjCoeff A H σ)).hom v)
      rw [hom_eqToHom_incl_apply hHeq A]
      simp only [conjNormalCoeff, conjCoeff, Rep.mkIso, Representation.Equiv.mk,
        LinearMap.intertwiningMap_of_isIntertwiningMap]
      rfl
    rw [groupCohomology.map_congr hf (φ := (conjNormalCoeff A H σ).hom) (ψ := _) hunder n,
      groupCohomology.map_comp, map_inclusion_eqToHom hHeq A n]
  -- Transport across the Tate ≅ ordinary comparison in degree `n ≥ 1`.
  have hcmp := tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
    (MulAut.conjNormal σ).symm (conjNormalCoeff A H σ) n
  rw [hmap] at hcmp
  exact hcmp

omit [Finite G] in
attribute [local instance] Fintype.ofFinite in
/-- **`tateNormGH` agrees with the ordinary `G/H`-norm `quotNorm`** in the
ordinary range `n ≥ 1` (`foundations:cor-res`, Cor. 1.21;
`foundations:tate-cor-res`, Prop. 1.20).  Transported along the comparison
isomorphism `Ĥⁿ ≅ Hⁿ` (`tateCohomologyIsoGroupCohomology`), the Tate `G/H`-norm
`tateNormGH A H n` (the coset sum `∑_{σH∈G/H} tateConj σ`) corresponds to the
ordinary group-cohomology norm operator `quotNorm A H n` (the `N_{G/H}` acting
through the conjugation maps `σ_*`).

Proof: both operators are sums over `G/H`; the comparison iso is additive on
homology (`Preadditive.sum_comp` / `Preadditive.comp_sum`), so the identity
reduces to the per-summand bridge `tateConj_hom_comp_isoGroupCohomology`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21); foundations:tate-cor-res (Prop. 1.20) — n ≥ 1
theorem tateNormGH_comp_isoGroupCohomology [H.Normal] (n : ℕ) [NeZero n] :
    tateNormGH A H (n : ℤ)
        ≫ (tateCohomologyIsoGroupCohomology (Rep.res H.subtype A) n).hom
      = (tateCohomologyIsoGroupCohomology (Rep.res H.subtype A) n).hom
        ≫ TateCohomology.quotNorm A H n := by
  rw [tateNormGH, quotNorm, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact tateConj_hom_comp_isoGroupCohomology A H (Quotient.out x) n

end NormGH

end TateCohomology
