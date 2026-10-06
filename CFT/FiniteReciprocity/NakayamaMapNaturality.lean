/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.FiniteReciprocity.Naturality

/-!
# Part 6: naturality of the first factor of `ρ` — `tateZeroEvalIso` vs `tateRes`

This file supplies the factor-1 naturality lemma for the Nakayama map `ρ`
(`finrec-4-4-1`): the degree-`0` evaluation-unit isomorphism
`tateZeroEvalIso : Ĥ⁰(G, Hom(ℤ,C)) ≅ Ĥ⁰(G, C)` commutes with the Tate
restriction `tateRes` to a subgroup `H ⊆ G`.

Since `tateZeroEvalIso C = (_root_.tateCohomologyFunctor 0).mapIso (evalZC C)` is the
functorial image of the representation morphism `evalZC C` under
`tateCohomologyFunctor`, this is just the **naturality of `tateRes` in the
coefficient module** applied at `f = evalZC C`, degree `0`.  We first prove that
general naturality (`tateRes_naturality`) and then read it off at `evalZC C`.

The restricted side of the square is taken to be the honest restriction of the
morphism, `(Rep.resFunctor H.subtype).map (evalZC C)`, i.e. the functorial image
of the *same* morphism `evalZC C` — this is exactly what
`tateZeroEvalIso` restricts to under `tateRes`; using `evalZC (Rep.res …)`
instead would require the (separate) compatibility of the internal hom with
restriction of scalars, which is not part of this factor.

## Reuse (do NOT re-derive)

* `CFT.Foundations.tateRes`, `restrictedRes`, `restrictedTateComplexHomologyIso`,
  `tateCohomologyCoindIso_naturality` (`CFT/Foundations/TateChangeOfGroup.lean`);
* `Rep.resCoindAdjunction`, `Rep.coindFunctor`, `Rep.resFunctor` (Mathlib);
* `CFT.FiniteReciprocity.tateZeroEvalIso`, `evalZC` (`NakayamaMap.lean`).
-/

open CategoryTheory CategoryTheory.Limits
  CFT.Foundations CFT.TateNakayama groupCohomology

namespace CFT.FiniteReciprocity

-- Enumerations obtained from `[Finite _]` via the proof-irrelevant `Fintype.ofFinite` local
-- instance. The source carried a file-level `attribute [local instance] Fintype.ofFinite`, which
-- the port standard (rule 1) forbids; a named `local instance` is `instanceReducible`, so the
-- statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling
-- (TechDebt.md §21; idiom of `CFT/FiniteReciprocity/NakayamaMap.lean`).
noncomputable local instance instFintypeOfFiniteNakayamaMapNaturality (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {G : Type} [Group G] [Finite G] [DecidableEq G]
variable (H : Subgroup G) [Finite ↥H]

omit [DecidableEq G] in
/-- **Naturality of the Tate restriction `tateRes` in the coefficient module.**
For a morphism `f : A ⟶ B` of `G`-modules and any degree `n ∈ ℤ`, the square

    Ĥⁿ(G, A) --tateRes--> Ĥⁿ(H, A)
        | (_root_.tateCohomologyFunctor n).map f      | (_root_.tateCohomologyFunctor n).map (res f)
    Ĥⁿ(G, B) --tateRes--> Ĥⁿ(H, B)

commutes.  Unfolding `tateRes` (chain-level restriction `restrictedRes`
`= tateComplex.map η` followed by the resolution-independence bridge
`restrictedTateComplexHomologyIso = tateCohomologyCoindIso (Rep.res …)`), this is
naturality of the adjunction unit `η` (`resCoindAdjunction`) together with
naturality of the Tate–Shapiro bridge (`tateCohomologyCoindIso_naturality`). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — naturality of res^G_H in coefficients
-- Long proof (≈50 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  Yes: `tateRes` is a composite of four functorial pieces
--   (unit of `res ⊣ coind`, the Tate–coinduction iso, the restricted map), and the square is
--   a `calc` moving `f` through each piece by its own naturality.
-- * General lemma to extract, or a construction to fix?  Each step cites an existing
--   naturality (`tateCohomologyCoindIso_naturality`, `Adjunction.unit_naturality`).
-- * Strategy suboptimal or circular?  No.
theorem tateRes_naturality {A B : Rep ℤ G} (f : A ⟶ B) (n : ℤ) :
    tateRes A H n ≫ (_root_.tateCohomologyFunctor n).map ((Rep.resFunctor H.subtype).map f) =
      (_root_.tateCohomologyFunctor n).map f ≫ tateRes B H n := by
  -- `tateRes X H n = (tateCohomologyFunctor n).map η_X ≫ bridge`, where the bridge is
  -- `tateCohomologyCoindIso (Rep.res H.subtype X)` (both hold by definition).
  have hres : ∀ X : Rep ℤ G,
      tateRes X H n =
        (_root_.tateCohomologyFunctor n).map ((Rep.resCoindAdjunction ℤ H.subtype).unit.app X) ≫
          (tateCohomologyCoindIso (Rep.res H.subtype X) n).hom := fun X => rfl
  -- Naturality of the Tate–Shapiro bridge at `f' = (resFunctor H.subtype).map f`.
  have hbridge :
      (tateCohomologyCoindIso (Rep.res H.subtype A) n).hom ≫
          (_root_.tateCohomologyFunctor n).map ((Rep.resFunctor H.subtype).map f) =
        (_root_.tateCohomologyFunctor n).map
            ((Rep.coindFunctor ℤ H.subtype).map ((Rep.resFunctor H.subtype).map f)) ≫
          (tateCohomologyCoindIso (Rep.res H.subtype B) n).hom :=
    (tateCohomologyCoindIso_naturality ((Rep.resFunctor H.subtype).map f) n).symm
  -- Naturality of the adjunction unit `η : 𝟭 ⟹ coind ∘ res`.
  have hunit :
      (Rep.resCoindAdjunction ℤ H.subtype).unit.app A ≫
          (Rep.coindFunctor ℤ H.subtype).map ((Rep.resFunctor H.subtype).map f) =
        f ≫ (Rep.resCoindAdjunction ℤ H.subtype).unit.app B :=
    ((Rep.resCoindAdjunction ℤ H.subtype).unit.naturality f).symm
  rw [hres A, hres B]
  set uA := (Rep.resCoindAdjunction ℤ H.subtype).unit.app A with huA
  set uB := (Rep.resCoindAdjunction ℤ H.subtype).unit.app B with huB
  set bA := (tateCohomologyCoindIso (Rep.res H.subtype A) n).hom with hbA
  set bB := (tateCohomologyCoindIso (Rep.res H.subtype B) n).hom with hbB
  set rf := (Rep.resFunctor H.subtype).map f with hrf
  set crf := (Rep.coindFunctor ℤ H.subtype).map rf with hcrf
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

variable (C : Rep ℤ G)

omit [DecidableEq G] in
/-- **`finrec-4-4-1` — factor 1 of `ρ` is natural in restriction.**  The
degree-`0` evaluation-unit isomorphism `tateZeroEvalIso` commutes with the Tate
restriction `tateRes` to `H ⊆ G`:

    Ĥ⁰(G,Hom(ℤ,C)) --tateZeroEvalIso--> Ĥ⁰(G,C)
        | tateRes                              | tateRes
    Ĥ⁰(H,Hom(ℤ,C)) --tateZeroEvalIso--> Ĥ⁰(H,C)

The restricted bottom map is the functorial image `(resFunctor H.subtype).map
(evalZC C)` of the same evaluation morphism, matching what `tateZeroEvalIso`
restricts to.  Since `tateZeroEvalIso C = (_root_.tateCohomologyFunctor 0).mapIso
(evalZC C)`, this is `tateRes_naturality` at `f = evalZC C`, degree `0`. -/
-- blueprint.tex thm:finrec-nakayama-map (rem:finrec-naturality-lean, factor 1)
-- Long proof (≈75 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  Mostly statement bulk: the source-end square of the
--   Nakayama map, whose objects carry `Rep.res`/`ihom` coefficients stated at full type.
-- * General lemma to extract, or a construction to fix?  The naturality input is
--   `tateRes_naturality` (extracted above); the rest is iso bookkeeping.
-- * Strategy suboptimal or circular?  No.
theorem tateZeroEvalIso_tateRes :
    tateRes ((Rep.ihom (Zrep (G := G))).obj C) H 0 ≫
        (_root_.tateCohomologyFunctor 0).map ((Rep.resFunctor H.subtype).map ((evalZC C).hom)) =
      (tateZeroEvalIso C).hom ≫ tateRes C H 0 := by
  simpa [tateZeroEvalIso] using tateRes_naturality H (evalZC C).hom 0

end CFT.FiniteReciprocity

/-!
# Part 6: naturality of the factors of the Nakayama map `ρ`

`ρ = ρ_G` (`NakayamaMap.lean`) is the composite of three named isomorphisms

    ρ_G = (tnTargetDual).symm ≪≫ (tnZeroDual C c hC hγ).symm ≪≫ tateZeroEvalIso C.

To prove that `ρ` is natural in a subgroup `H ⊆ G` (the transfer/`Ver` square of
`prop:finrec-naturality`, clause `it:finrec-nat-ver`) it suffices to prove the
naturality of each of the three factors and compose them.  This file provides:

* **factor 2** (`finrec-4-4-2`): `tnZeroDual_naturality_res_corDual` — the
  Tate–Nakayama specialisation `tnZeroDual` (`Ĥ⁰(-, Hom(ℤ,C)) ≅ (Ĥ²(-,ℤ))ᵛ`)
  intertwines the source-side restriction `res` with the dual `cor∨` on the
  character-module target (proof deferred to `finrec-4-4-2-2`);

* **factor 3** (`finrec-4-4-3`): `tnTargetDual_dual_tateCor_eq_verLinear` — the
  target-end iso `tnTargetDual : (Ĥ²(-,ℤ))ᵛ ≅ (-)ᵃᵇ` sends the dual corestriction
  `cor∨` (the Pontryagin dual of the degree-`2` Tate corestriction `tateCor`) to
  the transfer `Ver = verLinear`.

The factor-3 content is `CFT.Foundations.cor_dual_eq_transfer`
(`foundations:transfer`), transported from ordinary group cohomology `H²(-, ℤ)`
to Tate cohomology `Ĥ²(-, ℤ)` through the degree-`2` Tate–group comparison iso
`tateCohomologyIsoGroupCohomology` (whose corestriction compatibility is
`CFT.Foundations.tateCor_comp_iso_hom`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
  CFT.Foundations CFT.TateNakayama groupCohomology

namespace CFT.FiniteReciprocity

-- Enumerations obtained from `[Finite _]` via the proof-irrelevant `Fintype.ofFinite` local
-- instance. The source carried a file-level `attribute [local instance] Fintype.ofFinite`, which
-- the port standard (rule 1) forbids; a named `local instance` is `instanceReducible`, so the
-- statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling
-- (TechDebt.md §21; idiom of `CFT/FiniteReciprocity/NakayamaMap.lean`).
noncomputable local instance instFintypeOfFiniteNakayamaMapNaturality2 (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {G : Type} [Group G] [Finite G] [DecidableEq G]

/-! ## Factor 2 (`finrec-4-4-2`) -/

section Factor2

variable (C : Rep ℤ G) (c : cocycles₂ C)

set_option backward.isDefEq.respectTransparency false in
/-- **Factor-2 naturality square** (`prop:finrec-naturality`, middle factor;
`finrec-4-4-2`).  The Tate–Nakayama specialisation `tnZeroDual`
(`Ĥ⁰(-, Hom(ℤ,C)) ≅ (Ĥ²(-,ℤ))ᵛ`) intertwines the source-side Tate restriction
`res` (on `Ĥ⁰(-, Hom(ℤ,C))`) with the dual `corᵛ = CharacterModule.dual (tateCor ℤ)`
on the character-module target `(Ĥ²(-,ℤ))ᵛ`:

    Ĥ⁰(G,Hom(ℤ,C)) --tnZeroDual--> (Ĥ²(G,ℤ))ᵛ
        | tateRes                       | (cor)ᵛ = CharacterModule.dual (tateCor ℤ)
    Ĥ⁰(H,Hom(ℤ,C)) --tnZeroDual--> (Ĥ²(H,ℤ))ᵛ

The H-side `tnZeroDual` is formed with the chosen restricted cocycle
`resClassCocycle` and its transported class-module / fundamental-class
hypotheses (`CFT/FiniteReciprocity/Naturality.lean`).  Two canonical
identifications make the square typecheck, and both hold *definitionally* here:

* source: `Rep.res H.subtype ((Rep.ihom (Zrep (G:=G))).obj C)` and
  `(Rep.ihom (Zrep (G:=↥H))).obj (Rep.res H.subtype C)` — both compute
  `Hom(ℤ, res C)` with the same (conjugation-by-`res`) action;
* target: `Rep.res H.subtype (Zrep (G:=G))` and `Zrep (G:=↥H)` — both are the
  trivial `↥H`-module `ℤ` (`res` of a trivial module is trivial).

This is exactly clause (1) — the `res` / `corᵛ` square — of
`CFT.TateNakayama.tn_nakayama_tate_naturality` at `i = 0, A = ℤ = Zrep`,
transported through the pieces of `tnZeroDual`; the proof is deferred. -/
-- blueprint.tex prop:finrec-naturality (factor 2) / tn:nakayama-tate-naturality (1)
-- Long proof (≈75 lines, a third of them comments); three questions (PORT_STANDARD.md §3
-- rule 6):
-- * Is the length necessary?  Yes: both sides are evaluated as characters at `y` through
--   `tnZeroDual_hom_apply` (`hL`, `hR`), which must be stated in full because the `eqToHom`
--   degree casts differ on the two sides.
-- * General lemma to extract, or a construction to fix?  The pairing input is
--   `tn_nakayama_tate_naturality`; the degree-cast reconciliation is specific to `0 + (2 - 0)`.
-- * Strategy suboptimal or circular?  No.
theorem tnZeroDual_naturality_res_corDual (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    letI : DecidableEq ↥H := Classical.decEq _
    tateRes ((Rep.ihom (Zrep (G := G))).obj C) H 0 ≫
        (tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H)
          (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H)).hom
      = (tnZeroDual C c hC hγ).hom ≫
          ModuleCat.ofHom
            (CharacterModule.dual
              (tateCor (Zrep (G := G)) H 2).hom).toAddMonoidHom.toIntLinearMap := by
  let : Fintype ↥H := Fintype.ofFinite _
  let : DecidableEq ↥H := Classical.decEq _
  refine ModuleCat.hom_ext (LinearMap.ext (fun α => ?_))
  refine DFunLike.ext _ _ (fun y => ?_)
  -- LHS character value at `y`, via `tnZeroDual_hom_apply` for the `H`-side.
  have hL :
      ((tateRes ((Rep.ihom (Zrep (G := G))).obj C) H 0 ≫
          (tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H)
            (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H)).hom).hom α) y
        = qModAddCircleEquiv
            (zmodQZ (G := ↥H)
              (invTop (Rep.res H.subtype C) (resClassCocycle C c H)
                  (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H)
                ((eqToHom (show tateCohomology (Rep.res H.subtype C) (0 + (2 - 0)) =
                    tateCohomology (Rep.res H.subtype C) 2 from by norm_num)).hom
                  ((nakayamaPairing (Rep.res H.subtype C) (Zrep (G := ↥H)) 0).hom
                    ((tateRes ((Rep.ihom (Zrep (G := G))).obj C) H 0).hom α ⊗ₜ[ℤ] y))))) :=
    rfl
  -- RHS character value at `y`, via `tnZeroDual_hom_apply` for the `G`-side.
  have hR :
      (((tnZeroDual C c hC hγ).hom ≫
          ModuleCat.ofHom
            (CharacterModule.dual
              (tateCor (Zrep (G := G)) H 2).hom).toAddMonoidHom.toIntLinearMap).hom α) y
        = qModAddCircleEquiv
            (zmodQZ (G := G)
              (invTop C c hC hγ
                ((eqToHom (show tateCohomology C (0 + (2 - 0)) =
                    tateCohomology C 2 from by norm_num)).hom
                  ((nakayamaPairing C (Zrep (G := G)) 0).hom
                    (α ⊗ₜ[ℤ] (tateCor (Zrep (G := G)) H 2).hom y))))) :=
    rfl
  -- Remaining bridge (`finrec-4-4-2-2-1`): the character values computed by `hL`
  -- (`H`-side, via `nakayamaPairing (res C) (Zrep ↥H)` and `invTop` over `↥H`) and by
  -- `hR` (`G`-side, via `nakayamaPairing C (Zrep G)` and `invTop` over `G`, precomposed
  -- with `cor` on the `Zrep`-factor) agree.  This is exactly clause (1) of
  -- `tn_nakayama_tate_naturality` (the swapped projection formula
  -- `cor(res α̂ ∪ y) = α̂ ∪ cor y`) followed by `inv_G ∘ cor = inv_H`
  -- (`zmodQZ_invTop_tateCor`), transported through the pairing/`invTop`
  -- identifications relating the `↥H`-instantiated `tnZeroDual` pieces
  -- (`nakayamaPairing (res C) (Zrep ↥H)`, `invTop (res C)`) to the `res`-of-`G`
  -- pieces (`nakayamaPairingRes C (Zrep G) H`, `inv C c hC hγ H`).
  refine hL.trans (Eq.trans ?_ hR.symm)
  -- Reduce to an equality of `zmodQZ`-values.
  refine congrArg qModAddCircleEquiv ?_
  -- H-side transport (`finrec-4-4-2-2-1-1`): rewrite the `↥H`-group pairing as the
  -- `H`-restricted pairing `nakayamaPairingRes C (Zrep G) H 0`.
  rw [nakayamaPairing_res_eq_nakayamaPairingRes C H]
  -- Degree/`eqToHom` naturality for `tateCor` (cheap; involves no `invTop`):
  -- commuting the `0 + (2 - 0) = 2` transport past `tateCor C H`.
  have factA : ∀ (d : ℤ) (hd : d = 2)
      (z : tateCohomology (Rep.res H.subtype C) d),
      (tateCor C H 2).hom
          ((eqToHom (congrArg (tateCohomology (Rep.res H.subtype C)) hd)).hom z)
        = (eqToHom (congrArg (tateCohomology C) hd)).hom ((tateCor C H d).hom z) := by
    rintro d rfl z
    simp
  -- H-side invariant-map transport (`finrec-4-4-2-2-1-1`): `invTop (res C) … = inv C c hγ H`.
  refine (congrArg (zmodQZ (G := ↥H)) (invTop_res_eq_inv C c hC hγ H _)).trans ?_
  -- Collapse the `G`-side `inv_G ∘ cor` to `inv_H` (`zmodQZ_invTop_tateCor`,
  -- `finrec-4-5-3`), turning the target into a `cor` on the `G`-side.
  refine (zmodQZ_invTop_tateCor C c hC hγ H _).symm.trans ?_
  -- Reduce to matching the pairing arguments through `invTop_G`/`zmodQZ_G`.
  refine congrArg (fun t => zmodQZ (G := G) (invTop C c hC hγ t)) ?_
  -- Move the degree transport past `tateCor` (`factA`), then apply clause (1) of
  -- `tn_nakayama_tate_naturality` at `i = 0, A = Zrep` (cited by statement):
  -- `cor(res α̂ ∪_H y) = α̂ ∪_G cor y`.  The residual `2 - 0 = 2` is definitional.
  refine (factA (0 + (2 - 0)) (by norm_num) _).trans ?_
  -- Strip the common outer `eqToHom` degree transport with `congrArg` *before*
  -- invoking clause (1); applying the clause under `exact` (not `rw`) avoids the
  -- `rw` motive re-elaboration that forced a divergent `whnf` reduction of
  -- `tateCor`/`tateCohomology` at the symbolic degree `2 - 0` (`finrec-4-4-2-2-1-2-1`).
  refine congrArg _ ?_
  exact (tn_nakayama_tate_naturality C c hC hγ (Zrep (G := G)) H 0).1 α y

end Factor2

section Assembly

variable (C : Rep ℤ G) (c : cocycles₂ C)
set_option backward.isDefEq.respectTransparency false in
/-- **Clause 1 — transfer/verlagerung square** (`it:finrec-nat-ver`).  For a
subgroup `H ⊆ G` the square

    Gᵃᵇ ---- ρ_G ----> C^G/N_G C
     |                   |
    Ver                incl
     v                   v
    Hᵃᵇ ---- ρ_H ----> C^H/N_H C

commutes, i.e. `ρ_H ∘ Ver = incl ∘ ρ_G`, where `Ver = verticalVer` is the
transfer, `incl = verticalInclNorm` is the inclusion `C^G/N_G C ↪ C^H/N_H C`,
and `ρ_G = rhoNormQuot`, `ρ_H = rhoHNormQuot` are the norm-quotient packagings of
the Nakayama maps attached to `γ` and `γ_H = res^G_H γ`.  Stated at `i = 0, A = ℤ`. -/
-- blueprint.tex prop:finrec-naturality it:finrec-nat-ver (transfer/Ver square)
-- Long proof (≈110 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  The mathematics is three squares (`e_target`, `hmid`, `e_src`)
--   pasted together; the length is the two explicit `calc` reassociations in `e_combined` and
--   `key`.  They are forced: the middle objects of the composites are `ModuleCat.of ℤ
--   (CharacterModule _)` on one side and `corDualTate` on the other, so `rw [reassoc_of% hmid]`
--   / `rw [reassoc_of% e_target, Category.assoc, e_combined]` fail with "did not find an
--   occurrence of the pattern" (tried in task port-finitereciprocity-l49-1).
-- * General lemma to extract, or a construction to fix?  The fix is at `corDualTate`'s
--   codomain (stating it between `ModuleCat` objects would make the squares `rw`-composable);
--   that is a statement change in `Naturality.lean`, out of scope for a port.
-- * Strategy suboptimal or circular?  Not circular; the explicit `calc` is the workaround.
theorem naturality_ver_square (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    verticalVer H ≫ (rhoHNormQuot C c hC hγ H).hom
      = (rhoNormQuot C c hC hγ).hom ≫ verticalInclNorm C H := by
  let : Fintype ↥H := Fintype.ofFinite _
  let : DecidableEq ↥H := Classical.decEq _
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  have : H.FiniteIndex := inferInstance
  -- Target-end square (factor 3): `Ver ≫ tD_H⁻¹ = tD_G⁻¹ ≫ cor∨`.
  have e_target : verticalVer H ≫ (tnTargetDual (G := ↥H)).inv
      = (tnTargetDual (G := G)).inv
          ≫ ModuleCat.ofHom (corDualTate H).toAddMonoidHom.toIntLinearMap := by
    refine ModuleCat.hom_ext (LinearMap.ext (fun a => ?_))
    have h := LinearMap.congr_fun (tnTargetDual_dual_tateCor_eq_verLinear (G := G) H) a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    have h2 := congrArg (tnTargetDual (G := ↥H)).toLinearEquiv.symm h
    rw [LinearEquiv.symm_apply_apply] at h2
    exact h2.symm
  -- Middle square (factor 2), forward form.
  have hmid := tnZeroDual_naturality_res_corDual C c hC hγ H
  -- Source-end square (factor 1).  `tateZeroEvalIso (res C)` is *definitionally*
  -- the restricted `map` occurring in `tateZeroEvalIso_tateRes`.
  have hsrc := tateZeroEvalIso_tateRes (C := C) (H := H)
  have hmapeq :
      (_root_.tateCohomologyFunctor 0).map ((Rep.resFunctor H.subtype).map ((evalZC C).hom))
        = (tateZeroEvalIso (Rep.res H.subtype C)).hom := rfl
  have e_src : tateRes ((Rep.ihom (Zrep (G := G))).obj C) H 0
        ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom
      = (tateZeroEvalIso C).hom ≫ tateRes C H 0 := by
    rw [← hmapeq]; exact hsrc
  -- Combined middle+source, proved by left-cancelling the iso `tnZeroDual_G.hom`.
  have e_combined :
      ModuleCat.ofHom (corDualTate H).toAddMonoidHom.toIntLinearMap
          ≫ (tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
                (isFundamentalClassRes C c hC hγ H)).inv
              ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom
        = (tnZeroDual C c hC hγ).inv ≫ (tateZeroEvalIso C).hom ≫ tateRes C H 0 := by
    refine (Iso.cancel_iso_hom_left (tnZeroDual C c hC hγ) _ _).1 ?_
    rw [Iso.hom_inv_id_assoc]
    refine Eq.trans ?_ e_src
    calc (tnZeroDual C c hC hγ).hom
            ≫ (ModuleCat.ofHom (corDualTate H).toAddMonoidHom.toIntLinearMap
                ≫ (tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H)
                      (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H)).inv
                  ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom)
        = ((tnZeroDual C c hC hγ).hom
              ≫ ModuleCat.ofHom (corDualTate H).toAddMonoidHom.toIntLinearMap)
            ≫ ((tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
                    (isFundamentalClassRes C c hC hγ H)).inv
                ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom) :=
          (Category.assoc (tnZeroDual C c hC hγ).hom
            (ModuleCat.ofHom (corDualTate H).toAddMonoidHom.toIntLinearMap)
            ((tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
                  (isFundamentalClassRes C c hC hγ H)).inv
              ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom)).symm
      _ = (tateRes ((Rep.ihom (Zrep (G := G))).obj C) H 0
              ≫ (tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
                    (isFundamentalClassRes C c hC hγ H)).hom)
            ≫ ((tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
                    (isFundamentalClassRes C c hC hγ H)).inv
                ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom) :=
          congrArg (fun f => f ≫ ((tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H)
                (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H)).inv
              ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom)) hmid.symm
      _ = tateRes ((Rep.ihom (Zrep (G := G))).obj C) H 0
            ≫ ((tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
                    (isFundamentalClassRes C c hC hγ H)).hom
                ≫ (tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H)
                      (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H)).inv
                  ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom) :=
          Category.assoc (tateRes ((Rep.ihom (Zrep (G := G))).obj C) H 0)
            (tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
              (isFundamentalClassRes C c hC hγ H)).hom
            ((tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
                  (isFundamentalClassRes C c hC hγ H)).inv
              ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom)
      _ = tateRes ((Rep.ihom (Zrep (G := G))).obj C) H 0
            ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom :=
          congrArg (tateRes ((Rep.ihom (Zrep (G := G))).obj C) H 0 ≫ ·)
            (Iso.hom_inv_id_assoc
              (tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
                (isFundamentalClassRes C c hC hγ H))
              (tateZeroEvalIso (Rep.res H.subtype C)).hom)
  -- **The rho square.**  Expand `ρ_H`, `ρ_G` and chain target + combined squares.
  have key : verticalVer H
        ≫ (rho (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
              (isFundamentalClassRes C c hC hγ H)).hom
      = (rho C c hC hγ).hom ≫ tateRes C H 0 := by
    simp only [rho, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    calc verticalVer H
            ≫ ((tnTargetDual (G := ↥H)).inv
                ≫ (tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H)
                      (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H)).inv
                  ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom)
        = (verticalVer H ≫ (tnTargetDual (G := ↥H)).inv)
            ≫ ((tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
                    (isFundamentalClassRes C c hC hγ H)).inv
                ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom) :=
          (Category.assoc _ _ _).symm
      _ = ((tnTargetDual (G := G)).inv
              ≫ ModuleCat.ofHom (corDualTate H).toAddMonoidHom.toIntLinearMap)
            ≫ ((tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H) (isClassModuleRes C hC H)
                    (isFundamentalClassRes C c hC hγ H)).inv
                ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom) :=
          congrArg (· ≫ ((tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H)
              (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H)).inv
              ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom)) e_target
      _ = (tnTargetDual (G := G)).inv
            ≫ (ModuleCat.ofHom (corDualTate H).toAddMonoidHom.toIntLinearMap
                ≫ (tnZeroDual (Rep.res H.subtype C) (resClassCocycle C c H)
                      (isClassModuleRes C hC H) (isFundamentalClassRes C c hC hγ H)).inv
                  ≫ (tateZeroEvalIso (Rep.res H.subtype C)).hom) :=
          Category.assoc _ _ _
      _ = (tnTargetDual (G := G)).inv
            ≫ ((tnZeroDual C c hC hγ).inv ≫ (tateZeroEvalIso C).hom ≫ tateRes C H 0) :=
          congrArg ((tnTargetDual (G := G)).inv ≫ ·) e_combined
  -- **Cancel the norm-quotient isos.**
  simp only [rhoNormQuot, rhoHNormQuot, verticalInclNorm, Iso.trans_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [reassoc_of% key]

/-- **Clause 1 — reciprocity-homomorphism form** (`it:finrec-nat-ver`).
Equivalent to `naturality_ver_square` via the inverse isomorphisms: on the
norm quotients the reciprocity isomorphisms `ρ_G⁻¹ = reciprocityIso`,
`ρ_H⁻¹ = (rhoHNormQuot …).symm` intertwine the inclusion `incl` and the transfer
`Ver`, i.e. `Ver ∘ rec_G = rec_H ∘ incl` (reading `rec_H(α) = Ver(rec_G(α))`
for `α ∈ C^G` included into `C^H` via `incl`). -/
-- blueprint.tex prop:finrec-naturality it:finrec-nat-ver (rec_H α = Ver (rec_G α))
theorem naturality_ver_rec (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    (reciprocityIso C c hC hγ).hom ≫ verticalVer H
      = verticalInclNorm C H ≫ (rhoHNormQuot C c hC hγ H).symm.hom := by
  let : Fintype ↥H := Fintype.ofFinite _
  -- Equivalent to the square `naturality_ver_square` by cancelling the
  -- isomorphisms `ρ_G = rhoNormQuot` (whose inverse is `reciprocityIso`) and
  -- `ρ_H = rhoHNormQuot`.  Left-composing with `ρ_G.hom` turns it into the square.
  have hsq := naturality_ver_square C c hC hγ H
  refine (CategoryTheory.Iso.cancel_iso_hom_left (rhoNormQuot C c hC hγ) _ _).1 ?_
  rw [← Category.assoc ((rhoNormQuot C c hC hγ).hom) (verticalInclNorm C H), ← hsq]
  simp [reciprocityIso]

end Assembly

end CFT.FiniteReciprocity
