/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.InflationRestriction


/-!
# Relative inflation along a quotient `Γ ↠ Γ/N`, in the valid (cohomological) degree range

This module supplies the *change-of-group-along-a-quotient* inflation
infrastructure that the relative Tate–Nakayama comparison
(`CFT/ClassFormations/RelativeTateNakayama.lean`) needs, and it settles the
well-definedness question that blocked the construction of `relInfl`.

## Well-definedness finding (the key result of this module)

The scaffold `relInfl` was committed with the *all-degrees* signature

  `relInfl : Ĥⁱ(Γ/N, M^N) →+ Ĥⁱ(Γ, M)`   for every `i : ℤ`.

**This all-degrees signature is mathematically too broad.** Inflation is a
*cohomological* operation: along a group homomorphism `f : G →* H` Mathlib and
the standard theory build the induced map on ordinary cohomology `Hⁿ` only for
`n : ℕ` (`groupCohomology.map` / `groupCohomology.infNatTrans`). There is **no**
natural inflation on the negative Tate degrees (which are *homology*
`Hₙ(Γ, M)`, `n ≥ 0`): along a *non-injective* quotient projection `Γ ↠ Γ/N`
homology is *co*variant in the coefficient but the inflation coefficient map
`M^N ↪ M` points the wrong way for a homology (corestriction-type) transfer, and
no finite-index trace is available for a quotient. So an all-degrees
`Ĥⁱ(Γ/N, M^N) → Ĥⁱ(Γ, M)` does **not** exist in general.

Contrast: *restriction* and *corestriction* along a **subgroup** inclusion `H ↪ G`
*do* extend to all Tate degrees `i : ℤ` (the `Res ⊣ Coind` adjunction plus the
finite-index trace), which is why the sibling `relRes` is definable for all
`i : ℤ` — but inflation along a quotient is a genuinely different (one-sided)
operation.

What *does* exist, faithfully and reusably:

* the ordinary-cohomology inflation `Hⁿ(Γ/N, M^N) ⟶ Hⁿ(Γ, M)` for **every**
  `n : ℕ` (`ClassFieldTheory.RelativeInflation.inflation`), a thin reuse of
  `groupCohomology.map (QuotientGroup.mk' N) (…) n`; and
* its Tate-level image in the **positive** range `n ≥ 1`
  (`tateInflation`), obtained by transporting `inflation` across the bridge
  `tateCohomologyIsoGroupCohomology` (`Ĥⁿ ≅ Hⁿ` for `n ≥ 1`).

The corrective task `class-formations-4-2-1-1-2-1-1-1-1-2` re-scopes the
committed `relInfl` (and the downstream Hochschild–Serre comparison) to this
valid range, consuming the API below.

## Faithfulness / blueprint provenance

Faithful to `blueprint.tex` `foundations:inf-res` (Prop. 1.29): inflation
`inf : Hⁿ(Γ/N, M^N) → Hⁿ(Γ, M)` is a positive-degree (cohomological) map. The
relative Tate layer has no blueprint TN analogue.

## Reuse

`groupCohomology.map` / `Rep.quotientToInvariants` /
`Rep.Representation.quotientToInvariants_lift` (Mathlib), and
`TateCohomology.tateCohomologyIsoGroupCohomology` (Tate↔ordinary bridge).
-/

@[expose] public section

open CategoryTheory

namespace ClassFieldTheory.RelativeInflation

universe u

variable {Γ : Type} [Group Γ]
  (N : Subgroup Γ) [N.Normal]
  (M : Rep ℤ Γ)

-- Route P (p15-finite-refactor-8-1): Fintype hypothesis binders are generalized to
-- [Finite _]; the enumerations that Mathlib's Tate API binds (`[Fintype G]`) are supplied
-- locally from `Fintype.ofFinite` (proof-irrelevance defeq, Route-P idiom).  Declared as
-- narrow named instances rather than a file-level `attribute [local instance]`
-- (PORT_STANDARD.md rule 1); the instance *term* is the same `Fintype.ofFinite _` that
-- `CFT/Foundations/Tate.lean` pins into the statements consumed below.
noncomputable local instance instFintypeGammaRelInfl [Finite Γ] : Fintype Γ :=
  Fintype.ofFinite _

noncomputable local instance instFintypeQuotRelInfl [Finite (Γ ⧸ N)] : Fintype (Γ ⧸ N) :=
  Fintype.ofFinite _


/-- The `N`-invariants `M^N` of `M`, carrying its induced `Γ/N`-action. Alias
for Mathlib's `Rep.quotientToInvariants` (kept name-compatible with
`RelativeTateNakayama.fixedRep`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — the invariant coefficient `Mᴺ`.
noncomputable abbrev fixedRep : Rep ℤ (Γ ⧸ N) := M.quotientToInvariants N

/-- **Ordinary-cohomology inflation along the quotient `Γ ↠ Γ/N`**, in every
degree `n : ℕ`:
`inflation : Hⁿ(Γ/N, M^N) ⟶ Hⁿ(Γ, M)`.

This is the all-*non-negative*-degrees generalisation of the degree-1 inflation
`groupCohomology.H1InfRes` / `TateCohomology.infResH1`. It is a thin reuse of
`groupCohomology.map` along the quotient projection `QuotientGroup.mk' N`,
composed with the canonical coefficient lift `M^N ↪ M`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inflation `inf : Hⁿ(Γ/N, M^N) → Hⁿ(Γ, M)`.
noncomputable def inflation (n : ℕ) :
    groupCohomology (fixedRep N M) n ⟶ groupCohomology M n :=
  (groupCohomology.infNatTrans (k := ℤ) N n).app M

-- Transparent wrapper (one component of Mathlib's natural transformation
-- `groupCohomology.infNatTrans`): tagged so consumers need no defeq marker to see
-- through it (port standard rule 2).
attribute [implicit_reducible] inflation

/-- In degree `1`, `inflation` recovers the first map of Mathlib's
inflation–restriction short complex `groupCohomology.H1InfRes`
(`TateCohomology.infResH1`). -/
theorem inflation_one :
    inflation N M 1 = (groupCohomology.H1InfRes M N).f :=
  rfl

/-- **Tate-level inflation in the positive range `n ≥ 1`**:
`tateInflation : Ĥⁿ(Γ/N, M^N) ⟶ Ĥⁿ(Γ, M)`, obtained by transporting the
ordinary-cohomology `inflation` across the bridge
`tateCohomologyIsoGroupCohomology` (`Ĥⁿ ≅ Hⁿ` for `n ≥ 1`).

There is deliberately **no** all-`i : ℤ` version: see the module docstring —
inflation does not extend to the negative Tate (homology) degrees along a
non-injective quotient. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) lifted to Tate degrees `n ≥ 1`.
noncomputable def tateInflation [Finite Γ] [Finite (Γ ⧸ N)] (n : ℕ) [NeZero n] :
    tateCohomology (fixedRep N M) (n : ℤ) ⟶
      tateCohomology M (n : ℤ) :=
  (TateCohomology.tateCohomologyIsoGroupCohomology (fixedRep N M) n).hom ≫
    inflation N M n ≫
    (TateCohomology.tateCohomologyIsoGroupCohomology M n).inv

-- Transparent wrapper (the composite of the two `tateCohomologyIsoGroupCohomology`
-- relabels with `inflation`): tagged so consumers need no defeq marker to see through it
-- (port standard rule 2).
attribute [implicit_reducible] tateInflation

/-- The Tate-level inflation `tateInflation` packaged as an additive group
homomorphism, matching the shape of the sibling `relRes` /
`RelativeTateNakayama.relInfl` (which the corrective task re-scopes to this
positive range). -/
noncomputable def tateInflationHom [Finite Γ] [Finite (Γ ⧸ N)] (n : ℕ) [NeZero n] :
    tateCohomology (fixedRep N M) (n : ℤ) →+
      tateCohomology M (n : ℤ) :=
  (tateInflation N M n).hom.toAddMonoidHom

-- Transparent wrapper (the underlying additive map of `tateInflation`, no data of its own):
-- tagged so consumers need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] tateInflationHom

/-- **Vanishing of the change-of-group map along the trivial homomorphism** in
positive degree. For any group homomorphism that is trivial (`1 : S →* Q`) and
any coefficient morphism, the induced map on group cohomology
`Hⁿ(Q, A) ⟶ Hⁿ(S, B)` is zero for every `n ≥ 1`.

This is the general-degree analogue of Mathlib's degree-1 `groupCohomology.map₁_one`
(`map 1 φ 1 = 0`): the trivial homomorphism factors through the trivial group,
whose positive-degree cohomology vanishes
(`isZero_groupCohomology_succ_of_subsingleton`). It is the reusable functoriality
lemma behind `res ∘ inf = 0`. -/
theorem map_one_eq_zero {k : Type u} [CommRing k] {S Q : Type u}
    [Group S] [Group Q] {A : Rep k Q} {B : Rep k S}
    (φ : Rep.res (1 : S →* Q) A ⟶ B) (n : ℕ) [hn : NeZero n] :
    groupCohomology.map (1 : S →* Q) φ n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne
  -- Factor the trivial homomorphism `S →* Q` through the trivial group `PUnit`.
  set f : PUnit.{u + 1} →* Q := 1 with hf
  set g : S →* PUnit.{u + 1} := 1 with hg
  have hfg : f.comp g = (1 : S →* Q) := by ext s; simp [hf, hg]
  -- The first leg lands in a positive-degree cohomology of the trivial group, which is zero.
  have hz : groupCohomology.map f (𝟙 (Rep.res f A)) (m + 1) = 0 :=
    Limits.IsZero.eq_zero_of_tgt
      (isZero_groupCohomology_succ_of_subsingleton (Rep.res f A) m) _
  -- Prove the vanishing after transporting the homomorphism to `f.comp g`.
  suffices aux : ∀ (ρ : S →* Q) (_ : ρ = f.comp g) (ψ : Rep.res ρ A ⟶ B),
      groupCohomology.map ρ ψ (m + 1) = 0 from aux 1 hfg.symm φ
  intro ρ hρ ψ
  subst hρ
  have hcoef : (Rep.resFunctor g).map (𝟙 (Rep.res f A)) ≫ ψ = ψ := by
    rw [(Rep.resFunctor g).map_id, Category.id_comp]
  calc groupCohomology.map (f.comp g) ψ (m + 1)
      = groupCohomology.map (f.comp g)
          ((Rep.resFunctor g).map (𝟙 (Rep.res f A)) ≫ ψ) (m + 1) := by rw [hcoef]
    _ = groupCohomology.map f (𝟙 (Rep.res f A)) (m + 1)
          ≫ groupCohomology.map g ψ (m + 1) :=
        groupCohomology.map_comp f g (𝟙 (Rep.res f A)) ψ (m + 1)
    _ = 0 := by rw [hz, Limits.zero_comp]

/-- **Vanishing of a two-step change-of-group composite whose composite
homomorphism is trivial** in positive degree. If `f.comp g = 1` then
`map f α n ≫ map g β n = 0` for `n ≥ 1`, because `map_comp` collapses it to
`map (f.comp g) … n = map 1 … n`, which vanishes by `map_one_eq_zero`. -/
theorem map_comp_eq_zero_of_comp_one {k : Type u} [CommRing k]
    {S H Q : Type u} [Group S] [Group H] [Group Q]
    {A : Rep k Q} {B : Rep k H} {C : Rep k S}
    (f : H →* Q) (g : S →* H) (hfg : f.comp g = 1)
    (α : Rep.res f A ⟶ B) (β : Rep.res g B ⟶ C) (n : ℕ) [NeZero n] :
    groupCohomology.map f α n ≫ groupCohomology.map g β n = 0 := by
  rw [← groupCohomology.map_comp,
    groupCohomology.congr hfg (fun f φ => groupCohomology.map f φ n)]
  exact map_one_eq_zero _ n

/-- **Inflation–restriction complex identity at ordinary-cohomology level**
(`res ∘ inf = 0`) in every positive degree `n ≥ 1`: the composite
`Hⁿ(Γ/N, M^N) --inf--> Hⁿ(Γ, M) --res--> Hⁿ(N, M)` is zero.

Inflation is `groupCohomology.map (QuotientGroup.mk' N) …` and restriction is
`groupCohomology.map N.subtype (𝟙 _)`, so the composite is
`groupCohomology.map ((QuotientGroup.mk' N).comp N.subtype) …`; but
`(QuotientGroup.mk' N).comp N.subtype = 1` (`QuotientGroup.mk'_comp_subtype`),
so it vanishes. This is the all-degrees generalisation of Mathlib's degree-1
`groupCohomology.H1InfRes.zero`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — `res ∘ inf = 0`, ordinary cohomology, n ≥ 1.
theorem inflation_comp_res (n : ℕ) [NeZero n] :
    inflation N M n ≫ TateCohomology.res M N n = 0 :=
  map_comp_eq_zero_of_comp_one (QuotientGroup.mk' N) N.subtype
    (QuotientGroup.mk'_comp_subtype N) _ _ n

end ClassFieldTheory.RelativeInflation
