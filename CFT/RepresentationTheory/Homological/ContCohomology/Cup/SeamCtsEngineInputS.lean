/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateConnectingCochain

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateDeltaZeroConcrete

public import CFT.RepresentationTheory.Homological.TateCohomology.DiagonalHomEquivComp

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2Pass


/-!
# S-side explicit cochain data for the SES-free two-sided cup δ-Leibniz engine

This module supplies the **S-side** explicit degree-`0`/`1` cochains over the
complete standard complex `X_• = completeStandardComplex ℤ H` of the finite layer
group `H = G ⧸ W` (with `W : OpenNormalSubgroup G` in a compact totally
disconnected `G`), together with the definitional heart facts and cocycle
witnesses consumed by the SES-free class-level engine
`groupCohomology.tateCupOfDiagonal_delta_both_heart_class`
(`CFT/Cup/TateConnectingCochain.lean`), keyed on the SES-free lift datum
`(mlift, hmW, hfix)`.

blueprint.tex `profinite-cup:cts-delta`, `cf:tate-les-lc`(ii).

## Contents

* Two general (finite-group) transport helpers relating the complete standard /
  standard resolution differential to the inhomogeneous coboundary through
  `Rep.diagonalHomEquiv`:
  * `inhomogeneousCochainsStandardIso_hom_f_symm` — the degree-`n` component of
    `inhomogeneousCochainsStandardIso` is `(diagonalHomEquiv n).symm`;
  * `diagonalHomEquiv_standardComplex_d` — `diagonalHomEquiv` intertwines
    precomposition with `standardComplex.d (n+1) n` and the inhomogeneous
    coboundary `d n (n+1)`.

* The S-side cochain data over `X_• = completeStandardComplex ℤ H`:
  * `sALift` — the degree-`0` principal cochain `[g] ↦ g • mlift`;
  * `sAConn` — the degree-`1` cochain realising `seamLayerCocycle` (`σ ↦ seamPre σ`);
  * `sADoublePrime := sALift ≫ gA`;
  * `sHga`, `sHfa` — the heart facts `hga`/`hfa`;
  * `sHaConn`, `sHaDoublePrime` — the `cyclesMk` cocycle witnesses in the
    `forget₂ (ModuleCat ℤ) Ab`-map `= 0` form the engine consumes.

## Reuse

`TateCohomology.diagonalHomEquiv_comp_apply` /
`groupCohomology.inhomogeneousCochainsStandardIso` (bar↔standard cochain identification),
`ClassFieldTheory.seamLayerCocycle` / `seamPre` / `seamPre_spec`.  Nothing is
redefined here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TateCohomology groupCohomology ClassFieldTheory ContinuousCohomology
open Representation
open scoped MonoidalCategory

namespace ContinuousCohomology

universe u

-- The source carried a file-level `attribute [local instance] Fintype.ofFinite` (Route-P idiom),
-- which the port standard (rule 1) forbids. The `tateCohomology` fields of `EngineInputSide` and
-- the layer statements need a `Fintype` out of `[Finite]`: the same `Fintype.ofFinite` datum,
-- supplied by one named, module-specific local instance (TechDebt.md Part I, rule-1 recipe).
noncomputable local instance instFintypeOfFiniteSCEIS (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

section GeneralHelpers

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- The `Hom`-cochain complex differential is precomposition with the resolution
differential; convenience `rfl`. -/
private lemma forget₂Ab_apply {M N : ModuleCat k} (f : M ⟶ N) (x : M) :
    (forget₂ (ModuleCat k) Ab).map f x = f.hom x := rfl

omit [Finite G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **The degree-`n` component of `inhomogeneousCochainsStandardIso` is
`(diagonalHomEquiv n).symm`.**  Both unfold to
`diagonalSuccIsoFree.hom ≫ (freeLiftLEquiv …).symm f`. -/
theorem inhomogeneousCochainsStandardIso_hom_f_symm (A : Rep k G) (n : ℕ)
    (f : (Fin n → G) → A) :
    ((inhomogeneousCochainsStandardIso A).hom.f n).hom f
      = (Rep.diagonalHomEquiv k G n A).symm f := by
  rw [inhomogeneousCochainsStandardIso_hom_f]
  simp only [Rep.diagonalHomEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  rw [Linear.homCongr_symm_apply]
  simp only [Iso.refl_inv, Category.comp_id]
  rw [Rep.barComplex.isoStandardComplex]
  simp only [HomologicalComplex.Hom.isoOfComponents_inv_f, Iso.symm_inv]
  rfl

omit [Finite G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **`diagonalHomEquiv` intertwines precomposition with `standardComplex.d
(n+1) n` and the inhomogeneous coboundary `d n (n+1)`.**  This is the naturality
of `inhomogeneousCochainsStandardIso` in the two adjacent degrees, read through
`inhomogeneousCochainsStandardIso_hom_f_symm`. -/
theorem diagonalHomEquiv_standardComplex_d (A : Rep k G) (n : ℕ)
    (c : (Rep.standardComplex k G).X n ⟶ A) :
    Rep.diagonalHomEquiv k G (n + 1) A ((Rep.standardComplex k G).d (n + 1) n ≫ c)
      = ((groupCohomology.inhomogeneousCochains A).d n (n + 1)).hom
          (Rep.diagonalHomEquiv k G n A c) := by
  set f := Rep.diagonalHomEquiv k G n A c with hf
  have hc : c = (Rep.diagonalHomEquiv k G n A).symm f := by
    rw [hf, LinearEquiv.symm_apply_apply]
  -- Chain-map naturality of `inhomogeneousCochainsStandardIso` at `(n, n+1)`.
  have key := ConcreteCategory.congr_hom
    ((inhomogeneousCochainsStandardIso A).hom.comm n (n + 1)) f
  simp only [CategoryTheory.comp_apply] at key
  -- `iso.hom.f n f = (diagonalHomEquiv n).symm f = c`.
  rw [show ((inhomogeneousCochainsStandardIso A).hom.f n) f = c from by
        rw [hc]; exact inhomogeneousCochainsStandardIso_hom_f_symm A n f] at key
  -- Left side of `key` is precomposition with `standardComplex.d (n+1) n`.
  rw [show ((Rep.standardComplex k G).linearYonedaObj k A).d n (n + 1) c
        = (Rep.standardComplex k G).d (n + 1) n ≫ c from by
        simp only [ChainComplex.linearYonedaObj_d]; rfl] at key
  -- Right side of `key`: `iso.hom.f (n+1) (d f) = (diagonalHomEquiv (n+1)).symm (d f)`.
  rw [inhomogeneousCochainsStandardIso_hom_f_symm A (n + 1)] at key
  -- Apply `diagonalHomEquiv (n+1)` to both sides of `key`; a plain `rw` cannot
  -- rewrite under `diagonalHomEquiv (n+1)` (its argument's expected type is the
  -- defeq `Rep.diagonal k G (n+1+1)`, not `standardComplex.X (n+1)`), so push the
  -- equality through `congrArg` with an explicitly typed lambda.
  have happ := congrArg
    (fun x : (Rep.standardComplex k G).X (n + 1) ⟶ A => Rep.diagonalHomEquiv k G (n + 1) A x) key
  simp only [LinearEquiv.apply_symm_apply] at happ
  exact happ

omit [Finite G] in
/-- **`completeStandardComplex` form of `diagonalHomEquiv_standardComplex_d`.**
In non-negative degrees the complete standard resolution is the positive half
(`completeStandardComplex.X_ofNat`/`d_ofNat`, both `rfl`), so the transport
identity of `diagonalHomEquiv_standardComplex_d` holds verbatim with
`(completeStandardComplex k G).d ((n+1:ℕ):ℤ) ((n:ℕ):ℤ)` in place of
`(Rep.standardComplex k G).d (n+1) n`.  Proved by `exact` across the defeq. -/
theorem diagonalHomEquiv_completeStandardComplex_d (A : Rep k G) (n : ℕ)
    (c : (TateCohomology.completeStandardComplex k G).X (n : ℤ) ⟶ A) :
    Rep.diagonalHomEquiv k G (n + 1) A
        ((TateCohomology.completeStandardComplex k G).d ((n + 1 : ℕ) : ℤ) ((n : ℕ) : ℤ) ≫ c)
      = ((groupCohomology.inhomogeneousCochains A).d n (n + 1)).hom
          (Rep.diagonalHomEquiv k G n A c) :=
  diagonalHomEquiv_standardComplex_d A n c

/-! ### Literal-degree readoffs of `diagonalHomEquiv_completeStandardComplex_d`

The consumers below (`sHfa`, `sHaConn`, `sHaDoublePrime`) meet the differential in three literal
spellings: `d 1 0` (the `hfa` statement) and `d (0 + 1) 0` / `d (1 + 1) 1` (produced by
`deflLayer_forget₂_cocycle` at `i = 0, 1`).  Instantiating the general lemma at a concrete
coefficient module and cochain forces the unifier to identify `X ((n : ℕ) : ℤ)` with the literal
index *through* `completeStandardComplex` and the concrete module, past the default recursion depth
(each consumer used to carry `set_option maxRecDepth 4000 in`).  Each readoff states the composite
in the consumer's spelling — including the type ascription `… : X i ⟶ A`, so that the elaborated
`≫` has the complete standard complex objects rather than `Rep.diagonal` — and makes the
identification once, for an abstract `A` and `c`, at default depth.  (The consumers also no longer
re-derive `(W : Subgroup G).Normal` locally: a second instance path for the quotient group made the
final `hR.symm` / `map_eq_zero_iff` steps compare two elaborations of the same composite, which hit
the same depth limit.) -/

omit [Finite G] in
/-- `diagonalHomEquiv_completeStandardComplex_d` in the spelling `d 1 0` (consumer: `sHfa`). -/
theorem diagonalHomEquiv_completeStandardComplex_d_one_zero (A : Rep k G)
    (c : (TateCohomology.completeStandardComplex k G).X 0 ⟶ A) :
    Rep.diagonalHomEquiv k G 1 A ((TateCohomology.completeStandardComplex k G).d 1 0 ≫ c :
        (TateCohomology.completeStandardComplex k G).X 1 ⟶ A)
      = ((groupCohomology.inhomogeneousCochains A).d 0 1).hom
          (Rep.diagonalHomEquiv k G 0 A c) :=
  diagonalHomEquiv_completeStandardComplex_d A 0 c

omit [Finite G] in
/-- `diagonalHomEquiv_completeStandardComplex_d` in the spelling `d (0 + 1) 0` (consumer:
`sHaDoublePrime`, after `deflLayer_forget₂_cocycle` at `i = 0`). -/
theorem diagonalHomEquiv_completeStandardComplex_d_zero_add_one (A : Rep k G)
    (c : (TateCohomology.completeStandardComplex k G).X 0 ⟶ A) :
    Rep.diagonalHomEquiv k G 1 A ((TateCohomology.completeStandardComplex k G).d (0 + 1) 0 ≫ c :
        (TateCohomology.completeStandardComplex k G).X (0 + 1) ⟶ A)
      = ((groupCohomology.inhomogeneousCochains A).d 0 1).hom
          (Rep.diagonalHomEquiv k G 0 A c) :=
  diagonalHomEquiv_completeStandardComplex_d A 0 c

omit [Finite G] in
/-- `diagonalHomEquiv_completeStandardComplex_d` in the spelling `d (1 + 1) 1` (consumer:
`sHaConn`, after `deflLayer_forget₂_cocycle` at `i = 1`). -/
theorem diagonalHomEquiv_completeStandardComplex_d_one_add_one (A : Rep k G)
    (c : (TateCohomology.completeStandardComplex k G).X 1 ⟶ A) :
    Rep.diagonalHomEquiv k G 2 A ((TateCohomology.completeStandardComplex k G).d (1 + 1) 1 ≫ c :
        (TateCohomology.completeStandardComplex k G).X (1 + 1) ⟶ A)
      = ((groupCohomology.inhomogeneousCochains A).d 1 2).hom
          (Rep.diagonalHomEquiv k G 1 A c) :=
  diagonalHomEquiv_completeStandardComplex_d A 1 c

omit [Finite G] in
/-- **Degree-`0` inhomogeneous coboundary of a constant `0`-cochain.**  For a
constant `0`-cochain with value `c`, the coboundary at `g` is `g • c − c`.  This
is the concrete `d⁰` formula, read off `inhomogeneousCochains.d_hom_apply`. -/
private lemma inhomogeneousCochains_d_zero_const {A : Rep k G} (c : A) (g : Fin 1 → G) :
    (((groupCohomology.inhomogeneousCochains A).d 0 (0 + 1)).hom (fun _ => c)) g
      = A.ρ (g 0) c - c := by
  rw [groupCohomology.inhomogeneousCochains.d_def, inhomogeneousCochains.d_hom_apply]
  simp [sub_eq_add_neg]

set_option backward.isDefEq.respectTransparency.types false in
/-- **Forward value of `invariantCochainZero` under `diagonalHomEquiv`.**
The degree-`0` augmentation cochain `invariantCochainZero A a` of an invariant
`a ∈ Aᴳ` is transported by `diagonalHomEquiv 0` to the *constant* `0`-cochain at
`a` (`(Fin 0 → G) → A`).  This is the forward companion of the dictionary in
`invariantCochainZero_cocyclesIso₀_cocyclesMk`, obtained by evaluating on the
augmentation generator `single (partialProd y) 1 ↦ 1 • a = a`. -/
-- blueprint.tex cup:tate (proof (ii)) — augmentation cochain ↦ constant cochain
theorem diagonalHomEquiv_invariantCochainZero (A : Rep k G) (a : A.ρ.invariants) :
    Rep.diagonalHomEquiv k G 0 A (invariantCochainZero A a) = fun _ => (a : A) := by
  funext y
  rw [TateCohomology.diagonalHomEquiv_apply]
  change (invariantTrivialHom A a).hom
      ((completeStandardResolution k G).augmentation.hom
        (MonoidAlgebra.single (Fin.partialProd y) (1 : k))) = (a : A)
  rw [show (completeStandardResolution k G).augmentation.hom
        (MonoidAlgebra.single (Fin.partialProd y) (1 : k)) = (1 : k) from by
    change (Rep.standardComplex.ε k G).hom.toLinearMap
        (MonoidAlgebra.single (Fin.partialProd y) (1 : k)) = 1
    simp [Rep.standardComplex.ε, Finsupp.linearCombination_single]]
  rw [invariantTrivialHom_hom_apply, one_smul]

end GeneralHelpers

section EngineInputBundle

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- **One-sided engine-input datum for the SES-free class-level two-sided cup
δ-Leibniz engine.**  Packages, for a coefficient triple `A₁ ⟶ A₂ ⟶ A₃`
(`fA`, `gA`) and a Tate degree `p`, *exactly* the arguments
`groupCohomology.tateCupOfDiagonal_delta_both_heart_class`
(`CFT/Cup/TateConnectingCochain.lean`) consumes on one side: the explicit
connecting-representative cochains over `X_• = completeStandardComplex k G`
(`aLift`/`aConn`/`aDoublePrime`), the two heart facts (`hga`/`hfa`), the two
`cyclesMk` cocycle witnesses (`haConn`/`haDoublePrime`), the two Tate classes
(`clConn`/`clDoublePrime`), and the two comparison-bridge equalities
(`hclConn`/`hclDoublePrime`) pinning those classes to the explicit
`homologyπ`-representatives.

The fields mirror the `A`-side (`clA_conn`/`clA''`/…) arguments of the engine
verbatim; the same structure supplies the `B`-side arguments as well (the engine
is symmetric in its two sides).  This is the single reusable object that
`dual-5-3-1-1-6-1-1-2-3-2-route-1-1-1` plugs into the engine for each side. -/
-- blueprint.tex profinite-cup:cts-delta ; cf:tate-les-lc (ii)
structure EngineInputSide (A₁ A₂ A₃ : Rep k G) (fA : A₁ ⟶ A₂) (gA : A₂ ⟶ A₃)
    (p : ℤ) where
  /-- The degree-`p` principal (lift) cochain. -/
  aLift : (completeStandardComplex k G).X p ⟶ A₂
  /-- The degree-`p+1` connecting (seam) cochain. -/
  aConn : (completeStandardComplex k G).X (p + 1) ⟶ A₁
  /-- The degree-`p` pushed-lift cochain `aLift ≫ gA`. -/
  aDoublePrime : (completeStandardComplex k G).X p ⟶ A₃
  /-- Heart fact `hga`: `aLift ≫ gA = aDoublePrime`. -/
  hga : aLift ≫ gA = aDoublePrime
  /-- Heart fact `hfa`: `aConn ≫ fA = ∂ aLift`. -/
  hfa : aConn ≫ fA = (completeStandardComplex k G).d (p + 1) p ≫ aLift
  /-- The seam cochain is a `(p+1)`-cocycle. -/
  haConn : (forget₂ (ModuleCat k) Ab).map
      ((homCochainComplex A₁).d (p + 1) (p + 1 + 1)) aConn = 0
  /-- The pushed-lift cochain is a `p`-cocycle. -/
  haDoublePrime : (forget₂ (ModuleCat k) Ab).map
      ((homCochainComplex A₃).d p (p + 1)) aDoublePrime = 0
  /-- The Tate class of the seam cocycle, degree `p+1`. -/
  clConn : tateCohomology A₁ (p + 1)
  /-- The Tate class of the pushed-lift cocycle, degree `p`. -/
  clDoublePrime : tateCohomology A₃ p
  /-- Comparison bridge pinning `clConn` to the `homologyπ`-representative. -/
  hclConn : (tateCohomologyIsoLinearYonedaHomology A₁ (p + 1)).hom.hom clConn
      = ((homCochainComplex A₁).homologyπ (p + 1)).hom
          ((homCochainComplex A₁).cyclesMk aConn (p + 1 + 1) (by simp) haConn)
  /-- Comparison bridge pinning `clDoublePrime` to the `homologyπ`-representative. -/
  hclDoublePrime : (tateCohomologyIsoLinearYonedaHomology A₃ p).hom.hom clDoublePrime
      = ((homCochainComplex A₃).homologyπ p).hom
          ((homCochainComplex A₃).cyclesMk aDoublePrime (p + 1) (by simp) haDoublePrime)

end EngineInputBundle

section SSide

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (W : OpenNormalSubgroup G)
  (mlift : S.X₂.V)
  (hmW : ∀ g : (W : Subgroup G),
      (S.X₂.ρ.comp (W : Subgroup G).subtype) g mlift = mlift)
  (hfix : ∀ g : G, S.X₃.ρ g (S.g.hom mlift) = S.g.hom mlift)

/-- **Deliverable 1: the principal degree-`0` cochain** `[g] ↦ g • mlift` over
`X_• = completeStandardComplex ℤ H`, `H = G ⧸ W` — the general-element analogue
of `invariantCochainZero`, realised as `(diagonalHomEquiv 0).symm` of the
constant `0`-cochain `mlift ∈ A₂ = (S.X₂)^W`. -/
-- blueprint.tex cf:tate-les-lc (the cochain lift `σ ↦ σ • m`, degree 0)
-- PORT (PORT_STANDARD.md rule 3): `@[implicit_reducible]` — transparent wrapper, the image of an
-- explicit constant cochain under Mathlib's equivalence `(Rep.diagonalHomEquiv …).symm`.
@[implicit_reducible]
noncomputable def sALift :
    (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 0 ⟶ Rep.quotientToInvariants S.X₂
        (W : Subgroup G) :=
  (Rep.diagonalHomEquiv ℤ (G ⧸ (W : Subgroup G)) 0 (Rep.quotientToInvariants S.X₂
      (W : Subgroup G))).symm
    (fun _ => (⟨mlift, hmW⟩ : (Rep.quotientToInvariants S.X₂ (W : Subgroup G)).V))

/-- **Deliverable 2: the degree-`1` seam cochain** realising
`seamLayerCocycle … mlift hmW hfix` (`σ ↦ seamPre σ`) over `X_•`, realised as
`(diagonalHomEquiv 1).symm` of the reindexed seam `1`-cocycle. -/
-- blueprint.tex cf:tate-les-lc (the seam `1`-cocycle `σ ↦ σ • m − m`, degree 1)
-- PORT (PORT_STANDARD.md rule 3): `@[implicit_reducible]` — transparent wrapper, the image of the
-- explicit reindexed seam cocycle under Mathlib's equivalence `(Rep.diagonalHomEquiv …).symm`.
@[implicit_reducible]
noncomputable def sAConn :
    (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1 ⟶ Rep.quotientToInvariants S.X₁
        (W : Subgroup G) :=
  (Rep.diagonalHomEquiv ℤ (G ⧸ (W : Subgroup G)) 1 (Rep.quotientToInvariants S.X₁
      (W : Subgroup G))).symm
    (fun v => ((seamLayerCocycle S.f S.g (TateCohomology.shortExact_function_exact hS)
        ((Rep.mono_iff_injective _).1 hS.mono_f) W mlift hmW hfix).1) (v 0))

/-- **Deliverable 3: `a'' := a_lift ≫ gA`**, the pushed-forward degree-`0`
cochain into `A₃ = (S.X₃)^W`. -/
-- blueprint.tex cf:tate-les-lc (the `H⁰` datum `[j m]`, degree 0)
-- PORT (PORT_STANDARD.md rule 3): `@[implicit_reducible]` — transparent wrapper, the composite
-- `sALift ≫ fixedRepMap …` of two known maps.
@[implicit_reducible]
noncomputable def sADoublePrime :
    (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 0 ⟶ Rep.quotientToInvariants S.X₃
        (W : Subgroup G) :=
  sALift S W mlift hmW ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Deliverable 4: `hga`** — `a_lift ≫ gA = a''`, definitional. -/
theorem sHga :
    sALift S W mlift hmW ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G)
      = sADoublePrime S W mlift hmW := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Deliverable 5: the seam heart relation** `a_conn ≫ fA = ∂₁₀ ≫ a_lift`.
Read `diagonalHomEquiv`-pointwise: the transported LHS is `f^W (seamPre σ)`, the
transported RHS is the inhomogeneous coboundary `σ • m − m` of the constant lift,
and `seamPre_spec` (`i (seamPre σ) = σ • m − m`) identifies them. -/
-- blueprint.tex cf:tate-les-lc(ii) (the seam relation `i(seamPre σ) = d⁰(mlift)`)
theorem sHfa :
    sAConn S hS W mlift hmW hfix ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
      = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d 1 0
          ≫ sALift S W mlift hmW := by
  apply (Rep.diagonalHomEquiv ℤ (G ⧸ (W : Subgroup G)) 1
    (Rep.quotientToInvariants S.X₂ (W : Subgroup G))).injective
  funext i
  have hL : Rep.diagonalHomEquiv ℤ (G ⧸ (W : Subgroup G)) 1 (Rep.quotientToInvariants S.X₂
      (W : Subgroup G))
        (sAConn S hS W mlift hmW hfix ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)) i
      = (fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)).hom
          ((seamLayerCocycle S.f S.g (TateCohomology.shortExact_function_exact hS)
            ((Rep.mono_iff_injective _).1 hS.mono_f) W mlift hmW hfix).1 (i 0)) := by
    refine (diagonalHomEquiv_comp_apply (fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)) 1
      (sAConn S hS W mlift hmW hfix) i).trans ?_
    congr 1
    simp only [sAConn, LinearEquiv.apply_symm_apply]
  have hR : Rep.diagonalHomEquiv ℤ (G ⧸ (W : Subgroup G)) 1 (Rep.quotientToInvariants S.X₂
      (W : Subgroup G))
        ((completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d 1 0 ≫ sALift S W mlift hmW :
          (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1 ⟶ _) i
      = (Rep.quotientToInvariants S.X₂ (W : Subgroup G)).ρ (i 0)
          (⟨mlift, hmW⟩ : (Rep.quotientToInvariants S.X₂ (W : Subgroup G)).V) - ⟨mlift, hmW⟩ := by
    refine (congrFun (diagonalHomEquiv_completeStandardComplex_d_one_zero _
      (sALift S W mlift hmW)) i).trans ?_
    have hlift : Rep.diagonalHomEquiv ℤ (G ⧸ (W : Subgroup G)) 0 (Rep.quotientToInvariants S.X₂
        (W : Subgroup G))
          (sALift S W mlift hmW)
        = fun _ => (⟨mlift, hmW⟩ : (Rep.quotientToInvariants S.X₂ (W : Subgroup G)).V) := by
      simp only [sALift, LinearEquiv.apply_symm_apply]
    rw [hlift]
    exact inhomogeneousCochains_d_zero_const (A := Rep.quotientToInvariants S.X₂ (W : Subgroup G))
      (⟨mlift, hmW⟩ : (Rep.quotientToInvariants S.X₂ (W : Subgroup G)).V) i
  refine hL.trans (Eq.trans ?_ hR.symm)
  set q : G ⧸ (W : Subgroup G) := i 0 with hq
  clear_value q
  induction q using QuotientGroup.induction_on with
  | H g =>
  apply Subtype.ext
  exact seamPre_spec S.f S.g (TateCohomology.shortExact_function_exact hS) mlift hfix g

omit [TotallyDisconnectedSpace G] in
/-- **Deliverable 6a: the seam cochain is a `1`-cocycle.** `a_conn` transports to
the seam `1`-cocycle `σ ↦ seamPre σ`, which lies in `cocycles₁` (`d₁₂ = 0`); via
`eq_d₁₂_comp_inv` this is the vanishing of the inhomogeneous `1→2` coboundary. -/
-- blueprint.tex cf:tate-les-lc(ii) (the seam `1`-cocycle condition)
theorem sHaConn :
    (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).d 1 2)
        (sAConn S hS W mlift hmW hfix)
      = 0 := by
  apply deflLayer_forget₂_cocycle (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) 1
    (sAConn S hS W mlift hmW hfix)
  refine (EmbeddingLike.map_eq_zero_iff (f := Rep.diagonalHomEquiv ℤ (G ⧸ (W : Subgroup G)) 2
    (Rep.quotientToInvariants S.X₁ (W : Subgroup G)))).mp ?_
  refine (diagonalHomEquiv_completeStandardComplex_d_one_add_one _
    (sAConn S hS W mlift hmW hfix)).trans ?_
  have hconn : Rep.diagonalHomEquiv ℤ (G ⧸ (W : Subgroup G)) 1 (Rep.quotientToInvariants S.X₁
      (W : Subgroup G))
        (sAConn S hS W mlift hmW hfix)
      = (groupCohomology.cochainsIso₁ (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).inv.hom
          (seamLayerCocycle S.f S.g (TateCohomology.shortExact_function_exact hS)
            ((Rep.mono_iff_injective _).1 hS.mono_f) W mlift hmW hfix).1 := by
    simp only [sAConn, LinearEquiv.apply_symm_apply]
    rfl
  rw [hconn]
  have key : ((groupCohomology.inhomogeneousCochains (Rep.quotientToInvariants S.X₁
      (W : Subgroup G))).d 1 2).hom
        ((groupCohomology.cochainsIso₁ (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).inv.hom
          (seamLayerCocycle S.f S.g (TateCohomology.shortExact_function_exact hS)
            ((Rep.mono_iff_injective _).1 hS.mono_f) W mlift hmW hfix).1) = 0 := by
    rw [groupCohomology.eq_d₁₂_comp_inv_apply]
    rw [show (groupCohomology.d₁₂ (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).hom
          (seamLayerCocycle S.f S.g (TateCohomology.shortExact_function_exact hS)
            ((Rep.mono_iff_injective _).1 hS.mono_f) W mlift hmW hfix).1 = 0
        from groupCohomology.cocycles₁.d₁₂_apply _]
    exact map_zero _
  exact key

include hfix in
omit [TotallyDisconnectedSpace G] in
/-- **Deliverable 6b: the pushed lift is a `0`-cocycle.** `a'' = a_lift ≫ gA`
transports to the constant `0`-cochain valued at `g^W ⟨m⟩`, whose underlying value
`S.g m` is `G`-fixed (`hfix`), hence `H`-invariant; so its `0→1` coboundary
`σ • (g^W m) − g^W m` vanishes. -/
-- blueprint.tex cf:tate-les-lc(ii) (the `H⁰` datum `[j m]` is a `0`-cocycle)
theorem sHaDoublePrime :
    (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).d 0 1)
        (sADoublePrime S W mlift hmW)
      = 0 := by
  apply deflLayer_forget₂_cocycle (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) 0
    (sADoublePrime S W mlift hmW)
  refine (EmbeddingLike.map_eq_zero_iff (f := Rep.diagonalHomEquiv ℤ (G ⧸ (W : Subgroup G)) 1
    (Rep.quotientToInvariants S.X₃ (W : Subgroup G)))).mp ?_
  refine (diagonalHomEquiv_completeStandardComplex_d_zero_add_one _
    (sADoublePrime S W mlift hmW)).trans ?_
  have hval : Rep.diagonalHomEquiv ℤ (G ⧸ (W : Subgroup G)) 0 (Rep.quotientToInvariants S.X₃
      (W : Subgroup G))
        (sADoublePrime S W mlift hmW)
      = fun _ => (fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G)).hom
          (⟨mlift, hmW⟩ : (Rep.quotientToInvariants S.X₂ (W : Subgroup G)).V) := by
    funext i
    change Rep.diagonalHomEquiv ℤ (G ⧸ (W : Subgroup G)) 0 (Rep.quotientToInvariants S.X₃
        (W : Subgroup G))
        (sALift S W mlift hmW ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G)) i = _
    refine (diagonalHomEquiv_comp_apply (fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G)) 0
      (sALift S W mlift hmW) i).trans ?_
    congr 1
    simp only [sALift, LinearEquiv.apply_symm_apply]
  rw [hval]
  funext i
  rw [inhomogeneousCochains_d_zero_const, Pi.zero_apply, sub_eq_zero]
  set q : G ⧸ (W : Subgroup G) := i 0 with hq
  clear_value q
  induction q using QuotientGroup.induction_on with
  | H g =>
  apply Subtype.ext
  rw [fixedRep_ρ_mk_coe, fixedRepMap_val]
  exact hfix g

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Cochain identity feeding the S-side degree-`0` H⁰ bridge.**  The degree-`0`
augmentation cochain of the connecting invariant `S.g(mlift)`
(`invariantCochainZero A₃ (seamConnectingInvariant …)`) *is* the pushed lift
cochain `a'' = a_lift ≫ gA` (`sADoublePrime`): both are the principal degree-`0`
cochain `[h] ↦ h • S.g(mlift)` over `X_• = completeStandardComplex ℤ H`.  Proof:
apply `diagonalHomEquiv 0` (injective) to both sides; the LHS becomes the constant
cochain at `S.g(mlift)` (`diagonalHomEquiv_invariantCochainZero`), and the RHS is
`gA` applied pointwise to the constant lift cochain
(`diagonalHomEquiv_comp_apply` + `LinearEquiv.apply_symm_apply`), and
`gA(⟨mlift, hmW⟩) = seamConnectingInvariant.1` by definition. -/
-- blueprint.tex cf:tate-les-lc(ii) (the `H⁰` datum `[j m]`, degree 0)
theorem invariantCochainZero_seamConnectingInvariant_eq :
    invariantCochainZero (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
        (seamConnectingInvariant S.g W mlift hmW hfix)
      = sADoublePrime S W mlift hmW := by
  apply (Rep.diagonalHomEquiv ℤ (G ⧸ (W : Subgroup G)) 0
    (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).injective
  rw [diagonalHomEquiv_invariantCochainZero]
  funext i
  -- Element-level (avoids `diagonalHomEquiv_comp_apply` on `completeStandardComplex`-
  -- typed composites, which `rw` cannot match): evaluate the pushed lift cochain on
  -- the augmentation generator `single (partialProd i) 1`.
  rw [sADoublePrime, TateCohomology.diagonalHomEquiv_apply]
  -- `sALift.hom (single (partialProd i) 1) = ⟨mlift, hmW⟩` (value of the constant cochain).
  have hsa : (sALift S W mlift hmW).hom (MonoidAlgebra.single (Fin.partialProd i) (1 : ℤ))
      = (⟨mlift, hmW⟩ : (Rep.quotientToInvariants S.X₂ (W : Subgroup G)).V) := by
    have h := TateCohomology.diagonalHomEquiv_apply
      (A := Rep.quotientToInvariants S.X₂ (W : Subgroup G)) 0 (sALift S W mlift hmW) i
    rw [sALift, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  change (seamConnectingInvariant S.g W mlift hmW hfix : (Rep.quotientToInvariants S.X₃
      (W : Subgroup G)).V)
      = (fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G)).hom
          ((sALift S W mlift hmW).hom (MonoidAlgebra.single (Fin.partialProd i) (1 : ℤ)))
  rw [hsa]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Deliverable 5 (route-1-1-1-2): S-side degree-`0` H⁰ bridge.**  Feeds the
`hclA''` hypothesis of `groupCohomology.tateCupOfDiagonal_delta_both_heart_class` at
`p = 0`: the Tate class of the connecting invariant `S.g(mlift)`, read into Tate
degree `0` via `tateH0ToTateZero ∘ H0Iso.inv` and transported through the
comparison bridge `tateCohomologyIsoLinearYonedaHomology`, is the `homologyπ`
class of the explicit `cyclesMk` representative built on `a'' = a_lift ≫ gA`.

Reuses `tateH0ToTateZero_comp_tateCohomologyIsoLinearYonedaHomology_zero`
(the degree-`0` bridge = norm-quotient/invariants identification) and the
cocycle-representative characterisation `invariantsToHomCochainCyclesH0_i`; the
remaining content is the cochain identity
`invariantCochainZero_seamConnectingInvariant_eq`. -/
-- blueprint.tex cf:tate-les-lc(ii) / profinite-cup:cts-delta (S-side H⁰ bridge)
theorem sHclADoublePrime
    (ha'' : (forget₂ (ModuleCat ℤ) Ab).map
        ((homCochainComplex (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).d 0 1)
        (sADoublePrime S W mlift hmW) = 0) :
    (tateCohomologyIsoLinearYonedaHomology (Rep.quotientToInvariants S.X₃
        (W : Subgroup G)) 0).hom.hom
        ((TateCohomology.tateH0ToTateZero (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).hom
          ((groupCohomology.H0Iso (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).inv.hom
            (seamConnectingInvariant S.g W mlift hmW hfix)))
      = ((homCochainComplex (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).homologyπ 0).hom
          ((homCochainComplex (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).cyclesMk
            (sADoublePrime S W mlift hmW) 1 (by simp) ha'') := by
  set A₃ := Rep.quotientToInvariants S.X₃ (W : Subgroup G) with hA₃
  set inv := seamConnectingInvariant S.g W mlift hmW hfix with hinv
  -- Step 2: the two cycles-level representatives agree (cancel the mono `iCycles`).
  have hcyc : (invariantsToHomCochainCyclesH0 A₃) inv
      = (homCochainComplex A₃).cyclesMk (sADoublePrime S W mlift hmW) 1 (by simp) ha'' := by
    apply (ModuleCat.mono_iff_injective ((homCochainComplex A₃).iCycles 0)).1 inferInstance
    have hL := congr($(invariantsToHomCochainCyclesH0_i A₃) inv)
    have hR := (homCochainComplex A₃).i_cyclesMk (i := 0) (sADoublePrime S W mlift hmW) 1
      (by simp) ha''
    simp only [ModuleCat.comp_apply, forget₂Ab_apply] at hL hR
    -- `hL : ⇑(iCycles 0) (invToHomCyclesH0 inv) = ⇑(ofHom (invariantCochainZero A₃)) inv`;
    -- the `ofHom`-coercion is defeq to `invariantCochainZero A₃ inv` (though `ofHom_apply`
    -- will not `simp`/`rw`-fire, owing to the ℤ-module diamond on `A₃.ρ.invariants`), so we
    -- close the residual goal by `exact` through the cochain identity and `i_cyclesMk`.
    rw [hL]
    exact (invariantCochainZero_seamConnectingInvariant_eq S W mlift hmW hfix).trans hR.symm
  -- Step 1: apply the degree-`0` comparison bridge to the element, then reduce.
  have h := tateH0ToTateZero_comp_tateCohomologyIsoLinearYonedaHomology_zero A₃
  apply_fun (fun φ => φ ((groupCohomology.H0Iso A₃).inv inv)) at h
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.hom_inv_apply] at h
  -- `h : bridge(tateH0ToTateZero(H0Iso.inv inv)) = invariantsToHomCochainH0 A₃ inv`.
  -- `invariantsToHomCochainH0 A₃ = invariantsToHomCochainCyclesH0 A₃ ≫ homologyπ 0`
  -- is definitional, so folding the goal's `cyclesMk` back through `hcyc` makes the
  -- goal defeq to `h` (avoids a `comp_apply` `rw` that cannot unify the composite's
  -- `invariantsFunctor.obj A₃` domain with the `ModuleCat.of ℤ A₃.ρ.invariants` of `inv`).
  rw [← hcyc]
  exact h

omit [TotallyDisconnectedSpace G] in
/-- **Deliverable 4 of `route-1-1-1-2`: the S-side degree-`1` seam bridge.**  The
group-cohomology seam class `seamLayerClass` (transported to Tate cohomology
through `tateCohomologyIsoGroupCohomology`), pushed forward through the positive
comparison bridge `tateCohomologyIsoLinearYonedaHomology A₁ 1`, equals the class
of the explicit degree-`1` seam cochain `sAConn` presented as a `cyclesMk` of the
`Hom`-cochain complex.  Feeds the `hclA_conn` hypothesis of
`groupCohomology.tateCupOfDiagonal_delta_both_heart_class`. -/
-- blueprint.tex profinite-cup:cts-delta ; cf:tate-les-lc (ii)
theorem sSeamBridge
    (ha_conn : (forget₂ (ModuleCat ℤ) Ab).map
        ((homCochainComplex (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).d 1 2)
        (sAConn S hS W mlift hmW hfix) = 0) :
    (tateCohomologyIsoLinearYonedaHomology (Rep.quotientToInvariants S.X₁
        (W : Subgroup G)) 1).hom.hom
        (seamLayerClass S.f S.g (TateCohomology.shortExact_function_exact hS)
          ((Rep.mono_iff_injective _).1 hS.mono_f) W mlift hmW hfix)
      = ((homCochainComplex (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).homologyπ 1).hom
          ((homCochainComplex (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).cyclesMk
            (sAConn S hS W mlift hmW hfix) 2 (by simp) ha_conn) := by
  set A₁ := Rep.quotientToInvariants S.X₁ (W : Subgroup G) with hA₁
  set slc := seamLayerCocycle S.f S.g (TateCohomology.shortExact_function_exact hS)
      ((Rep.mono_iff_injective _).1 hS.mono_f) W mlift hmW hfix with hslc
  set v : (Fin 1 → (G ⧸ (W : Subgroup G))) → A₁ := fun w => (slc.1) (w 0) with hv
  -- `(cochainsIso₁ A₁).inv slc.1 = v` (single-entry reindex).
  have hvv : (groupCohomology.cochainsIso₁ A₁).inv.hom ((slc : _ → A₁)) = v := by
    funext w
    simp only [hv, groupCohomology.cochainsIso₁, Iso.symm_inv, LinearEquiv.toModuleIso_hom,
      ModuleCat.hom_ofHom, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply, Equiv.funUnique_apply]
    congr 1
  -- The reindexed seam cochain is an inhomogeneous `1`-cocycle (same proof term as
  -- `groupCohomology.cocyclesMk₁_eq`, transported along `hvv`).
  have hcoc : inhomogeneousCochains.d A₁ 1 v = 0 := by
    rw [← hvv, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ← groupCohomology.inhomogeneousCochains.d_def, groupCohomology.eq_d₁₂_comp_inv,
      ModuleCat.hom_comp, LinearMap.comp_apply, groupCohomology.cocycles₁.d₁₂_apply, map_zero]
  -- `g ↦ v (fun _ => g)` is `slc.1`, hence a `cocycles₁` element.
  have hm : (fun g => v (fun _ => g)) ∈ groupCohomology.cocycles₁ A₁ := by
    have hrew : (fun g => v (fun _ => g)) = (slc : _ → A₁) := by funext g; rfl
    rw [hrew]; exact slc.2
  set z := (homCochainComplex A₁).cyclesMk (i := 1) (sAConn S hS W mlift hmW hfix) 2 (by simp)
    ha_conn with hz
  -- `iCycles z = sAConn = (diagonalHomEquiv 1).symm v` (the latter is `sAConn`'s def).
  have hcorr : ((homCochainComplex A₁).iCycles 1).hom z
      = (Rep.diagonalHomEquiv ℤ (G ⧸ (W : Subgroup G)) 1 A₁).symm v :=
    HomologicalComplex.i_cyclesMk (C := ModuleCat ℤ) (K := homCochainComplex A₁)
      (i := 1) (sAConn S hS W mlift hmW hfix) 2 (by simp) ha_conn
  have h1 := tateCohomologyIsoLinearYonedaHomology_inv_homologyπ_eq_tateCocycleClass
    A₁ 1 z v hcoc hcorr
  have h2 : tateCocycleClass A₁ 1 v hcoc
      = seamLayerClass S.f S.g (TateCohomology.shortExact_function_exact hS)
          ((Rep.mono_iff_injective _).1 hS.mono_f) W mlift hmW hfix := by
    rw [tateCocycleClass_eq_isoInv_H1π A₁ v hcoc hm]
    unfold seamLayerClass
    congr 2
  rw [← h2, ← h1]
  exact Iso.inv_hom_id_apply (tateCohomologyIsoLinearYonedaHomology A₁ 1) _

/-- **Route-1-1-1-2 assembly: the S-side engine-input datum.**  Bundles all the
S-side pieces landed in this module into the single reusable `EngineInputSide`
value consumed by `groupCohomology.tateCupOfDiagonal_delta_both_heart_class` at `p = 0`:
the cochains `sALift`/`sAConn`/`sADoublePrime`, the heart facts `sHga`/`sHfa`, the
two `cyclesMk` cocycle witnesses `sHaConn`/`sHaDoublePrime`, the two Tate classes
(`seamLayerClass`, and the H⁰ class `tateH0ToTateZero ∘ H0Iso.inv` of the
connecting invariant), and the two comparison bridges `sSeamBridge`/
`sHclADoublePrime`.

The three primitive facts `sHfa`, `sHaConn`, `sHaDoublePrime` (deliverables 5–6,
now proved in this module) are supplied directly, so this assembly is a fully
self-contained `EngineInputSide` value requiring no external hypotheses. -/
-- blueprint.tex profinite-cup:cts-delta ; cf:tate-les-lc (ii)
-- PORT (PORT_STANDARD.md rule 3): `@[implicit_reducible]` — transparent wrapper, a structure
-- literal whose every field is a named declaration of this module (or `seamLayerClass` /
-- `tateH0ToTateZero ∘ H0Iso.inv`); consumers read its fields by projection.
@[implicit_reducible]
noncomputable def seamEngineInputS :
    EngineInputSide (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (Rep.quotientToInvariants S.X₂
        (W : Subgroup G))
      (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
      (fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G))
      (fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G)) 0 where
  aLift := sALift S W mlift hmW
  aConn := sAConn S hS W mlift hmW hfix
  aDoublePrime := sADoublePrime S W mlift hmW
  hga := sHga S W mlift hmW
  hfa := sHfa S hS W mlift hmW hfix
  haConn := sHaConn S hS W mlift hmW hfix
  haDoublePrime := sHaDoublePrime S W mlift hmW hfix
  clConn := seamLayerClass S.f S.g (TateCohomology.shortExact_function_exact hS)
    ((Rep.mono_iff_injective _).1 hS.mono_f) W mlift hmW hfix
  clDoublePrime := (TateCohomology.tateH0ToTateZero (Rep.quotientToInvariants S.X₃
      (W : Subgroup G))).hom
    ((groupCohomology.H0Iso (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).inv.hom
      (seamConnectingInvariant S.g W mlift hmW hfix))
  hclConn := sSeamBridge S hS W mlift hmW hfix (sHaConn S hS W mlift hmW hfix)
  hclDoublePrime := sHclADoublePrime S W mlift hmW hfix (sHaDoublePrime S W mlift hmW hfix)

end SSide

end ContinuousCohomology
