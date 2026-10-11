/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyConnecting

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroDesc

public import CFT.RepresentationTheory.Homological.ContCohomology.ShapiroHomologyDelta


/-!
# LHS-composite δ-square for the coinduced dimension-shift Shapiro composite

This file proves the single-step `δ`-compatibility of the *LHS Shapiro composite* (the
bar / homology side) with the coinduced dimension-shift short exact sequence, the LHS half of
part (a) of the uniqueness/dimension-shift engine
(`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-2-1-2`).

The LHS composite, as a functor of a `K`-representation `M : Rep k ↥K`, is

  `LHS(M, i, n) : Ĥ^{i}(G, Coind_K^G M) ⟶ Hₙ(K, M)`
    `:= (tateNegIsoHomology (Coind_K^G M) i n hmn).hom ≫ (homologyCoindIsoM K M n).hom`

with `i = -(n+1)`, where `homologyCoindIsoM K M n : Hₙ(G, Coind_K^G M) ≅ Hₙ(K, M)` is the
`K`-rep-generalized homology Shapiro isomorphism (a mild generalization of the existing
`ContinuousCohomology.homologyCoindIso`, whose coefficients are fixed to `Rep.res K.subtype A`).

## Main results

* `homologyCoindIsoM` — the `K`-rep-generalized homology Shapiro iso.
* `homologyCoindIsoM_hom` — its two-factor `groupHomology.map`/`indIso` normal form.
* `map_indCoindIso_inv_δ_square` — the coefficient-`δ`-naturality of the first factor
  `groupHomology.map (id) (indCoindIso M).inv`, transporting `δ` of the coinduced SES to `δ`
  of the induced SES via the `indCoindNatIso` SES-morphism.
* `homologyCoindIsoM_δ_square` — the full homology-side `δ`-square for `homologyCoindIsoM`,
  obtained by tiling the first-factor square with `groupHomology.indIso_naturality_δ`.
* `homologyCoindLHS_δ_square` — the deliverable: the single-step `δ`-square for the LHS
  composite, obtained by pasting `tateδ_comp_isoGroupHomology` (over `G`, coinduced SES) into
  `homologyCoindIsoM_δ_square`.

-- blueprint.tex foundations:shapiro (Prop 1.13) / foundations:tate-les (Thm. 1.12)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

-- `Fintype` out of `[Finite]` for the Tate-cohomology API: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids. A named
-- `local instance` is `instanceReducible`, so the statements stay defeq-interchangeable with the
-- `Fintype.ofFinite _` spelling of the neighbouring modules (TechDebt.md §21).
noncomputable local instance instFintypeOfFiniteHomologyCoindDeltaLHS (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

section Def

variable {K : Subgroup G}

open Classical in
/-- **`K`-rep-generalized homology Shapiro isomorphism.**

For a finite group `G`, a subgroup `K ≤ G` and an arbitrary `K`-representation `M : Rep k ↥K`,
this is the group-homology isomorphism `Hₙ(G, Coind_K^G M) ≅ Hₙ(K, M)`.

This is the mild generalization of `ContinuousCohomology.homologyCoindIso` to an arbitrary
`K`-rep `M`: the existing version fixes `M = Rep.res K.subtype A` for a `G`-rep `A`.  The
definition is copied verbatim with `Rep.res K.subtype A` replaced by `M`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable def homologyCoindIsoM (K : Subgroup G) (M : Rep k ↥K) (n : ℕ) :
    groupHomology (Rep.coind K.subtype M) n ≅ groupHomology M n := by
  classical
  exact (groupHomology.functor k G n).mapIso (Rep.indCoindIso M).symm ≪≫
    groupHomology.indIso K M n

open Classical in
/-- **Two-factor normal form of `(homologyCoindIsoM K M n).hom`.**

Mirror of `ContinuousCohomology.homologyCoindIso_hom`: `homologyCoindIsoM` is
`(functor).mapIso (indCoindIso).symm ≪≫ indIso`, so its `.hom` is
`groupHomology.map (id) (indCoindIso M).inv ≫ (indIso K M n).hom`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem homologyCoindIsoM_hom (K : Subgroup G) (M : Rep k ↥K) (n : ℕ) :
    (homologyCoindIsoM K M n).hom
      = groupHomology.map (MonoidHom.id G) (Rep.indCoindIso M).inv n
        ≫ (groupHomology.indIso K M n).hom := by
  rfl

/-- **`homologyCoindIsoM` at a restricted coefficient is `homologyCoindIso`.**  The two
definitions are the same composite (`homologyCoindIsoM` is `homologyCoindIso` with
`Rep.res K.subtype A` generalised to `M`); this is the API lemma consumers rewrite with instead
of unfolding both definitions inside a proof term (PORT_STANDARD §2). -/
theorem homologyCoindIsoM_res (K : Subgroup G) (A : Rep k G) (n : ℕ) :
    homologyCoindIsoM K (Rep.res K.subtype A) n = homologyCoindIso A K n :=
  rfl

end Def

section DeltaSquare

variable {K : Subgroup G} {S : ShortComplex (Rep.{u} k ↥K)}

open Classical in
/-- **Coefficient-`δ`-naturality of the first factor `groupHomology.map (id) (indCoindIso ·).inv`.**

For a short exact sequence `S` of `Rep k ↥K` with coinduced SES `hcoind` and induced SES `hind`
over `G`, the coefficient corestriction `groupHomology.map (id) (indCoindIso ·).inv` (transporting
`Coind_K^G` to `Ind_K^G`) intertwines the group-homology connecting map of the coinduced SES with
that of the induced SES, across one degree (`n+1 → n`):

  `δ hcoind (n+1) n ≫ map (id) (indCoindIso S.X₁).inv n`
    `= map (id) (indCoindIso S.X₃).inv (n+1) ≫ δ hind (n+1) n`.

This is `groupHomology.δ` naturality in the coefficient (`HomologySequence.δ_naturality`) applied
to the SES-morphism `S.mapNatTrans (indCoindNatIso k K).inv : S.map coindFunctor ⟶ S.map indFunctor`
(the `hindcoind` reindexing of `homologyCoindIso_naturality`, at connecting-map level).

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
lemma map_indCoindIso_inv_δ_square
    (hcoind : (S.map (Rep.coindFunctor k K.subtype)).ShortExact)
    (hind : (S.map (Rep.indFunctor k K.subtype)).ShortExact)
    (n : ℕ) :
    groupHomology.δ hcoind (n + 1) n rfl
        ≫ groupHomology.map (MonoidHom.id G) (Rep.indCoindIso S.X₁).inv n
      = groupHomology.map (MonoidHom.id G) (Rep.indCoindIso S.X₃).inv (n + 1)
        ≫ groupHomology.δ hind (n + 1) n rfl := by
  classical
  -- SES-morphism `coindSES ⟶ indSES` induced by the nat-transformation `indCoindNatIso.inv`.
  let Ψ : S.map (Rep.coindFunctor k K.subtype) ⟶ S.map (Rep.indFunctor k K.subtype) :=
    S.mapNatTrans (Rep.indCoindNatIso k K).inv
  -- Its image under the inhomogeneous-chains functor.
  let Φ := (groupHomology.chainsFunctor k G).mapShortComplex.map Ψ
  have key := HomologicalComplex.HomologySequence.δ_naturality Φ
    (groupHomology.map_chainsFunctor_shortExact hcoind)
    (groupHomology.map_chainsFunctor_shortExact hind) (n + 1) n rfl
  exact key

/-- **Homology-side `δ`-square for `homologyCoindIsoM`.**

The `K`-rep-generalized homology Shapiro iso `homologyCoindIsoM K M n` is a morphism of homology
`δ`-functors: it intertwines the group-homology connecting map of the coinduced SES over `G` with
that of `S` over `K`, across one degree (`n+1 → n`):

  `δ hcoind (n+1) n ≫ (homologyCoindIsoM K S.X₁ n).hom`
    `= (homologyCoindIsoM K S.X₃ (n+1)).hom ≫ δ hS (n+1) n`.

Assembled by tiling the first-factor square `map_indCoindIso_inv_δ_square` with the Shapiro
homology `δ`-naturality `groupHomology.indIso_naturality_δ`, through the two-factor normal form
`homologyCoindIsoM_hom`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem homologyCoindIsoM_δ_square (hS : S.ShortExact)
    (hcoind : (S.map (Rep.coindFunctor k K.subtype)).ShortExact)
    (hind : (S.map (Rep.indFunctor k K.subtype)).ShortExact)
    (n : ℕ) :
    groupHomology.δ hcoind (n + 1) n rfl ≫ (homologyCoindIsoM K S.X₁ n).hom
      = (homologyCoindIsoM K S.X₃ (n + 1)).hom ≫ groupHomology.δ hS (n + 1) n rfl := by
  classical
  -- The two per-factor δ-squares.
  have hfirst := map_indCoindIso_inv_δ_square hcoind hind n
  have hind' := groupHomology.indIso_naturality_δ K hS hind (n + 1) n rfl
  -- `δ hcoind`/`δ hind` are typed via `(S.map coindFunctor).X·`/`(S.map indFunctor).X·`, whereas
  -- the Shapiro factors are typed via `coind K.subtype S.X·`/`ind K.subtype S.X·` (all defeq).
  -- `set` with explicit type ascriptions folds the connecting maps (and `hfirst`/`hind'`) into the
  -- Shapiro typing, so the reassociation `rw`s below match syntactically (technique 1/6/11 of
  -- `ELABORATION.md`, avoiding the whnf reconciliation on the induced objects).
  set dCoind : groupHomology (Rep.coind K.subtype S.X₃) (n + 1)
      ⟶ groupHomology (Rep.coind K.subtype S.X₁) n :=
    groupHomology.δ hcoind (n + 1) n rfl with hdCoind
  set dInd : groupHomology (Rep.ind K.subtype S.X₃) (n + 1)
      ⟶ groupHomology (Rep.ind K.subtype S.X₁) n :=
    groupHomology.δ hind (n + 1) n rfl with hdInd
  -- Re-type the two per-factor squares with the clean (coind/ind) composition object indices
  -- (`hfirst`/`hind'` were formed with the `(S.map ·Functor).X·` indices of `δ hcoind`/`δ hind`).
  have hfirst2 :
      dCoind ≫ groupHomology.map (MonoidHom.id G) (Rep.indCoindIso S.X₁).inv n
        = groupHomology.map (MonoidHom.id G) (Rep.indCoindIso S.X₃).inv (n + 1) ≫ dInd :=
    hfirst
  have hind2 :
      dInd ≫ (groupHomology.indIso K S.X₁ n).hom
        = (groupHomology.indIso K S.X₃ (n + 1)).hom ≫ groupHomology.δ hS (n + 1) n rfl :=
    hind'
  -- Prove the square with the clean (coind/ind) typing, then bridge the (defeq) statement typing.
  have key : dCoind ≫ (homologyCoindIsoM K S.X₁ n).hom
      = (homologyCoindIsoM K S.X₃ (n + 1)).hom ≫ groupHomology.δ hS (n + 1) n rfl := by
    -- `(δ hcoind ≫ map X₁.inv) ≫ indIso X₁ = (map X₃.inv ≫ δ hind) ≫ indIso X₁`
    -- `  = map X₃.inv ≫ (δ hind ≫ indIso X₁) = map X₃.inv ≫ (indIso X₃ ≫ δ hS)`.
    rw [homologyCoindIsoM_hom, homologyCoindIsoM_hom, ← Category.assoc, hfirst2,
      Category.assoc, hind2, Category.assoc]
  exact key

end DeltaSquare

section LHS

variable {K : Subgroup G}

open Classical in
/-- **LHS Shapiro composite** (bar side), as a functor of a `K`-rep `M : Rep k ↥K`.

`LHS(M, i, n) : Ĥ^{i}(G, Coind_K^G M) ⟶ Hₙ(K, M)`, for `i = -(n+1)`, `n ≥ 1`, is the composite
of the modified-homology identification `tateNegIsoHomology (Coind_K^G M) i n hmn` on the coinduced
coefficients over `G` with the `K`-rep-generalized homology Shapiro iso `homologyCoindIsoM K M n`.

The index `i` and its proof `hmn : i = -(n+1)` are carried explicitly so the composite splices
against the connecting maps (whose target Tate degree `i+1` is only *provably* `-(n+1)`).

`@[implicit_reducible]`: a transparent wrapper — the composite of the `hom`s of the two
isomorphisms `tateNegIsoHomology` and `homologyCoindIsoM`.

-- blueprint.tex foundations:shapiro (Prop 1.13) / foundations:tate-les (Thm. 1.12) -/
@[implicit_reducible]
noncomputable def homologyCoindLHS (M : Rep k ↥K) (i : ℤ) (n : ℕ)
    (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    (tateCohomologyFunctor i).obj (Rep.coind K.subtype M) ⟶ groupHomology M n :=
  (tateNegIsoHomology (Rep.coind K.subtype M) i n hmn).hom ≫ (homologyCoindIsoM K M n).hom

variable {S : ShortComplex (Rep.{u} k ↥K)}

open Classical in
/-- **LHS-composite δ-square (deliverable).**

The single-step `δ`-compatibility of the LHS Shapiro composite with the coinduced dimension-shift
SES.  For a short exact `S : ShortComplex (Rep k ↥K)`, its coinduced SES `hcoind` and induced SES
`hind` over `G`, and `n ≥ 1`:

  `tateδ hcoind (-(n+2)) ≫ LHS(S.X₁, -(n+2)+1, n)`
    `= LHS(S.X₃, -(n+2), n+1) ≫ groupHomology.δ hS (n+1) n`.

The `X₁`-leg index is `-(n+2)+1` — the codomain of `tateδ hcoind (-(n+2))` — which is provably
`-(n+1)` (its `hmn` proof); this is the eqToHom-free way to carry the degree bookkeeping.

Proof: paste the Tate `δ`-square `tateδ_comp_isoGroupHomology` (over `G`, coinduced SES,
identifying `tateNegIsoHomology` with `groupHomology.δ hcoind`) into the homology-side `δ`-square
`homologyCoindIsoM_δ_square`.

-- blueprint.tex foundations:tate-les (Thm. 1.12) / foundations:shapiro (Prop 1.13) -/
theorem homologyCoindLHS_δ_square (hS : S.ShortExact)
    (hcoind : (S.map (Rep.coindFunctor k K.subtype)).ShortExact)
    (hind : (S.map (Rep.indFunctor k K.subtype)).ShortExact)
    (n : ℕ) [NeZero n] :
    TateCohomology.δ hcoind (-((n : ℤ) + 2))
        ≫ homologyCoindLHS S.X₁ (-((n : ℤ) + 2) + 1) n (by ring)
      = homologyCoindLHS S.X₃ (-((n : ℤ) + 2)) (n + 1) (by push_cast; ring)
        ≫ groupHomology.δ hS (n + 1) n rfl := by
  classical
  -- The Tate δ-square over `G` for the coinduced SES `hcoind` (in `tateCohomologyIsoGroupHomology`
  -- form, defeq to `tateNegIsoHomology`).
  have htate := TateCohomology.tateδ_comp_isoGroupHomology hcoind n (-((n : ℤ) + 2))
    (by ring)
  -- The homology-side δ-square for `homologyCoindIsoM`.
  have hhom := homologyCoindIsoM_δ_square hS hcoind hind n
  -- Unfold the LHS composites.
  simp only [homologyCoindLHS]
  -- Abbreviations.  The connecting map of the coinduced SES is `set` with an explicit type
  -- ascription (`coind K.subtype ·` rather than `(S.map coindFunctor).·`) so every composite
  -- below is syntactically well-typed under the reassociation chain.
  set tNeg3 := (tateNegIsoHomology (Rep.coind K.subtype S.X₃) (-((n : ℤ) + 2)) (n + 1)
    (by push_cast; ring)).hom with htNeg3
  set tNeg1 := (tateNegIsoHomology (Rep.coind K.subtype S.X₁) (-((n : ℤ) + 2) + 1) n
    (by ring)).hom with htNeg1
  set td := TateCohomology.δ hcoind (-((n : ℤ) + 2)) with htd
  set dCoind : groupHomology (Rep.coind K.subtype S.X₃) (n + 1)
      ⟶ groupHomology (Rep.coind K.subtype S.X₁) n :=
    groupHomology.δ hcoind (n + 1) n rfl with hdCoind
  set dS := groupHomology.δ hS (n + 1) n rfl with hdS
  set c1 := (homologyCoindIsoM K S.X₁ n).hom with hc1
  set c3 := (homologyCoindIsoM K S.X₃ (n + 1)).hom with hc3
  -- Retype the Tate δ-square with the goal's abbreviations (defeq: `tateNegIsoHomology`
  -- `= tateCohomologyIsoGroupHomology`, objects `coind K.subtype ·`).
  have htate2 : td ≫ tNeg1 = tNeg3 ≫ dCoind := htate.symm
  -- `hhom : dCoind ≫ c1 = c3 ≫ dS`.
  -- Explicit `Eq.trans` chain (default transparency), as in `groupHomology.indIso_naturality_δ`.
  exact
    ((Category.assoc td tNeg1 c1).symm).trans <|
      (congrArg (· ≫ c1) htate2).trans <|
        (Category.assoc tNeg3 dCoind c1).trans (congrArg (tNeg3 ≫ ·) hhom)

end LHS

end ContinuousCohomology
