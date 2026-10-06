/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.TateNakayama.Theorem
import CFT.Foundations

/-!
# Part 6: the Nakayama map `ρ_G : Gᵃᵇ ≅ Cᴳ/N_G C` (scaffold)

For a finite group `G` and a class module `C : Rep ℤ G` with a chosen fundamental
class `γ = [c] ∈ Ĥ²(G, C)`, the blueprint's headline reciprocity result
(`\label{thm:finrec-nakayama-map}`) constructs the canonical **Nakayama map**

    ρ = ρ_G : Gᵃᵇ ≃ Cᴳ / N_G C

as a composite of *named* isomorphisms (per `rem:finrec-nakayama-functoriality`,
**not** from the characterizing identity), and proves the characterizing identity

    χ(σ) = inv(ρ(σ) ∪ δχ)   for all σ ∈ Gᵃᵇ, χ ∈ H¹(G, ℚ/ℤ),

where `δ : H¹(G,ℚ/ℤ) ≅ H²(G,ℤ)` is the connecting iso of `0→ℤ→ℚ→ℚ/ℤ→0` and `∪`
is the Tate cup product `Ĥ⁰(G,C) × H²(G,ℤ) → Ĥ²(G,C)`.

## Status

This file is the **scaffold** (`finrec-1-1`): it fixes the faithful *types* of the
building-block isomorphisms, assembles `ρ` as their composite, and *states* the
characterizing identity. Two kinds of `sorry` occur, each faithful in type:

* the building-block isomorphisms/pairings whose construction is pure
  reuse-bookkeeping (evaluation unit iso, the Tate–Nakayama specialisation at
  `i=0,A=ℤ`, the target-end Pontryagin/abelianization iso, the trivial pairing,
  the whole-group invariant map, the character evaluation) are deferred to
  `finrec-1-3` with faithful types;
* the characterizing identity `finrec_nakayama_map_spec` is deferred to
  `finrec-1-2`.

The genuinely-assembled composites (`tateZeroEvalIso`, `tateZeroNormIso`, `rho`,
`rhoNormQuot`, `deltaIso`, `nakayamaCup`) are built here from the reused pieces.

## Reuse (do NOT re-derive)

* `CFT.TateNakayama.Zrep`, `evalPairing`, `nakayamaAdjoint`, `tn_nakayama_tate`,
  `inv` (`CFT/TateNakayama/{Duality,Theorem}.lean`);
* `CFT.Foundations.tateCohomologyIsoNormQuotient`,
  `tateCohomologyIsoGroupCohomology`, `tateCohomologyFunctor`
  (`CFT/Foundations/Tate.lean`);
* `CFT.Foundations.hTwoZDualIsoAbelianization`, `hTwoZIsoHOneQModZ`, `QZMod`
  (`CFT/Foundations/HMinusTwo.lean`, `DimensionShift.lean`);
* `groupCohomology.H1IsoOfIsTrivial`, Mathlib `CharacterModule` / Pontryagin.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
  CFT.Foundations CFT.TateNakayama groupCohomology

namespace CFT.FiniteReciprocity

-- Enumerations obtained from `[Finite _]` via the proof-irrelevant `Fintype.ofFinite` local
-- instance (Route-P idiom). The source carried a file-level `attribute [local instance]
-- Fintype.ofFinite`, which the port standard (rule 1) forbids; a named `local instance` is
-- `instanceReducible`, so the statements below stay defeq-interchangeable with the
-- `Fintype.ofFinite _` spelling (TechDebt.md §21; idiom of `CFT/TateNakayama/Theorem.lean`).
noncomputable local instance instFintypeOfFiniteNakayamaMap (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {G : Type} [Group G] [Finite G] [DecidableEq G]
variable (C : Rep ℤ G) (c : cocycles₂ C)

-- Every `ℤ`-module has commuting `ℤ`-scalars; needed to view `ℤ`-linear hom-spaces
-- (`LinearMap.module`) between Tate-cohomology modules as `ModuleCat ℤ` objects.
instance (priority := 100) intSMulCommClassSelf {M : Type*} [AddCommGroup M] [Module ℤ M] :
    SMulCommClass ℤ ℤ M :=
  ⟨fun a b x => by rw [smul_smul, smul_smul, mul_comm]⟩

/-! ## Building-block isomorphisms -/

/-- **Evaluation unit iso** `Hom(ℤ, C) ≅ C` of `G`-modules (`ℤ = Zrep` is the
monoidal unit of `Rep ℤ G`; `Hom(𝟙_, C) ≅ C`).  Construction (monoidal-closed
unit iso for `Rep ℤ G`) is reuse-bookkeeping, deferred. -/
-- blueprint.tex thm:finrec-nakayama-map (Source, eval-at-1)
@[implicit_reducible]
noncomputable def evalZC : (Rep.ihom (Zrep (G := G))).obj C ≅ C :=
  -- `Zrep = Rep.trivial ℤ G ℤ = 𝟙_ (Rep ℤ G)` and `ihom (𝟙_) = Rep.ihom (𝟙_)`, so
  -- this is the monoidal-closed unit iso `(ihom (𝟙_)).obj C ≅ C`.
  MonoidalClosed.unitIsoSelf C

/-- Degree-`0` functoriality of the evaluation unit iso:
`Ĥ⁰(G, Hom(ℤ,C)) ≅ Ĥ⁰(G, C)`.  Genuine composite: `(tateCohomologyFunctor 0)`
applied to `evalZC`. -/
-- blueprint.tex foundations:tate-def (functoriality of `evalZC` at degree 0)
@[implicit_reducible]
noncomputable def tateZeroEvalIso :
    tateCohomology ((Rep.ihom (Zrep (G := G))).obj C) 0 ≅
      tateCohomology C 0 :=
  (tateCohomologyFunctor (R := ℤ) (G := G) 0).mapIso (evalZC C)

/-- **Deliverable 2 — the degree-`0` Tate identification**
`Ĥ⁰(G, Hom(ℤ,C)) ≅ Ĥ⁰(G,C) = Cᴳ/N_G C`, the composite of degree-`0`
functoriality of `evalZC` with `tateCohomologyIsoNormQuotient C`.  The
norm-quotient description is reused, not re-derived. -/
-- blueprint.tex foundations:tate-def
-- Transparent wrapper (an iso composite `tateZeroEvalIso C ≪≫ tateCohomologyIsoNormQuotient C`),
-- like `rhoNormQuot`/`reciprocityIso`.
@[implicit_reducible]
noncomputable def tateZeroNormIso :
    tateCohomology ((Rep.ihom (Zrep (G := G))).obj C) 0 ≅ cokernel (tateH0Norm C) :=
  tateZeroEvalIso C ≪≫ tateCohomologyIsoNormQuotient C

/-- The whole-group **invariant map** `inv : Ĥ²(G,C) ≃+ ZMod (#G)`, the `H = ⊤`
instance of `CFT.TateNakayama.inv` transported along the (canonical) identification
`Ĥ²(⊤, res C) ≅ Ĥ²(G, C)` and `#⊤ = #G`.  Deferred (reuse-bookkeeping). -/
-- blueprint.tex tn:cup-delta-gamma (inv), whole-group instance
noncomputable def invTop (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) :
    (tateCohomology C 2 : Type) ≃+ ZMod (Nat.card G) := by
  classical
  letI : Fintype ↥(⊤ : Subgroup G) := Fintype.ofFinite _
  have hcard : Nat.card ↥(⊤ : Subgroup G) = Nat.card G :=
    Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv
  refine ((Foundations.tateCohomologyResTopIso C 2).symm.toLinearEquiv.toAddEquiv.trans
    (inv C c hC hγ ⊤)).trans ?_
  exact hcard ▸ AddEquiv.refl (ZMod (Nat.card ↥(⊤ : Subgroup G)))

/-! ## The `#G`-torsion identification `ZMod (#G) ≅ (1/#G)ℤ/ℤ ↪ ℚ/ℤ`

The coefficient module of `QZMod` is `ℚ ⧸ Submodule.span ℤ {(1 : ℚ)} = ℚ/ℤ`.  Its
`#G`-torsion subgroup is `(1/#G)ℤ/ℤ`, canonically `ZMod (#G)`.  We build the
inclusion `ZMod (#G) ↪ ℚ/ℤ`, `k ↦ (k/#G) mod ℤ`, prove it injective, and package
the identification `ZMod (#G) ≃+ (ℚ/ℤ)[#G]` reused across `finrec-1-3-{1,3}`. -/

/-- The scaled inclusion `ℤ → ℚ/ℤ`, `k ↦ (k/#G) mod ℤ`.  Auxiliary for the
`#G`-torsion identification `(1/#G)ℤ/ℤ`. -/
-- blueprint.tex thm:finrec-nakayama-map (χ(σ) ∈ (1/#G)ℤ/ℤ)
noncomputable def qzInclZ : ℤ →+ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) :=
  (Submodule.mkQ (Submodule.span ℤ {(1 : ℚ)})).toAddMonoidHom.comp
    ((AddMonoidHom.mk' (fun q : ℚ => q / (Nat.card G : ℚ))
        (fun a b => add_div a b _)).comp (Int.castAddHom ℚ))

omit [Group G] [Finite G] [DecidableEq G] in
@[simp] lemma qzInclZ_apply (k : ℤ) :
    qzInclZ (G := G) k = Submodule.Quotient.mk ((k : ℚ) / (Nat.card G : ℚ)) := rfl

/-- The inclusion `ZMod (#G) ↪ ℚ/ℤ`, `k ↦ (k/#G) mod ℤ`, identifying `ZMod (#G)`
with the `#G`-torsion subgroup `(1/#G)ℤ/ℤ` of `ℚ/ℤ`.  This is the
`(1/#G)ℤ/ℤ ↪ ℚ/ℤ` map reused across `finrec-1-3-{1,3}`. -/
-- blueprint.tex thm:finrec-nakayama-map (χ(σ) ∈ (1/#G)ℤ/ℤ ↪ ℚ/ℤ)
@[implicit_reducible]
noncomputable def zmodQZ : ZMod (Nat.card G) →+ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) :=
  ZMod.lift (Nat.card G) ⟨qzInclZ (G := G), by
    have hne : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
    rw [qzInclZ_apply, Int.cast_natCast, div_self hne]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self (1 : ℚ))⟩

omit [DecidableEq G] in
@[simp] lemma zmodQZ_intCast (k : ℤ) :
    zmodQZ (G := G) (k : ZMod (Nat.card G)) =
      Submodule.Quotient.mk ((k : ℚ) / (Nat.card G : ℚ)) := by
  unfold zmodQZ
  rw [ZMod.lift_coe]
  exact qzInclZ_apply k

omit [DecidableEq G] in
lemma zmodQZ_injective : Function.Injective (zmodQZ (G := G)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [zmodQZ_intCast, Submodule.Quotient.mk_eq_zero] at ha
  obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.mp ha
  have hne : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
  rw [zsmul_eq_mul, mul_one] at hm
  -- hm : (m : ℚ) = (k : ℚ) / (Nat.card G : ℚ)
  rw [eq_div_iff hne] at hm
  -- hm : (m : ℚ) * (Nat.card G : ℚ) = (k : ℚ)
  have hkm : k = (Nat.card G : ℤ) * m := by
    have hq : ((Nat.card G : ℤ) * m : ℚ) = (k : ℚ) := by
      rw [mul_comm] at hm; push_cast; linarith [hm]
    have : ((Nat.card G : ℤ) * m : ℤ) = (k : ℤ) := by exact_mod_cast hq
    exact this.symm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd k (Nat.card G)).mpr ⟨m, hkm⟩

omit [DecidableEq G] in
lemma zmodQZ_mem_torsion (a : ZMod (Nat.card G)) :
    zmodQZ (G := G) a ∈
      Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G : ℤ) := by
  rw [Submodule.mem_torsionBy_iff, ← map_zsmul]
  have h0 : (Nat.card G : ℤ) • a = 0 := by
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  rw [h0, map_zero]

/-- The `#G`-torsion identification `ZMod (#G) ≃+ (ℚ/ℤ)[#G] = (1/#G)ℤ/ℤ`,
reusing the injective inclusion `zmodQZ`. -/
-- blueprint.tex thm:finrec-nakayama-map (ZMod (#G) ≅ (1/#G)ℤ/ℤ)
noncomputable def zmodQZTorsionEquiv :
    ZMod (Nat.card G) ≃+
      (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G : ℤ)) := by
  refine AddEquiv.ofBijective
    ({ toFun := fun a => ⟨zmodQZ (G := G) a, zmodQZ_mem_torsion a⟩
       map_zero' := by ext; exact map_zero _
       map_add' := fun a b => by ext; exact map_add _ _ _ } :
      ZMod (Nat.card G) →+
        (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G : ℤ)))
    ⟨?_, ?_⟩
  · -- injective
    intro a b h
    exact zmodQZ_injective (congrArg Subtype.val h)
  · -- surjective onto the torsion subgroup
    rintro ⟨x, hx⟩
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.mem_torsionBy_iff, ← Submodule.mkQ_apply, ← map_zsmul,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_span_singleton] at hx
    obtain ⟨m, hm⟩ := hx
    have hne : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
    -- `hm : m • (1:ℚ) = (#G:ℤ) • q`, i.e. `m = #G * q`, so `q = m/#G`.
    rw [zsmul_eq_mul, mul_one, zsmul_eq_mul] at hm
    refine ⟨(m : ZMod (Nat.card G)), ?_⟩
    ext
    change zmodQZ (G := G) (m : ZMod (Nat.card G)) = Submodule.Quotient.mk q
    rw [zmodQZ_intCast]
    congr 1
    rw [div_eq_iff hne, hm]; push_cast; ring

omit [DecidableEq G] in
/-- The underlying element of `zmodQZTorsionEquiv a` is `zmodQZ a` (API lemma, so consumers
do not unfold the `AddEquiv.ofBijective` construction). -/
@[simp] lemma zmodQZTorsionEquiv_apply_coe (a : ZMod (Nat.card G)) :
    ((zmodQZTorsionEquiv (G := G) a : ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) = zmodQZ (G := G) a :=
  rfl

omit [DecidableEq G] in
/-- `zmodQZ` inverts `zmodQZTorsionEquiv.symm` on the `#G`-torsion subgroup. -/
@[simp] lemma zmodQZ_zmodQZTorsionEquiv_symm
    (x : Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G : ℤ)) :
    zmodQZ (G := G) ((zmodQZTorsionEquiv (G := G)).symm x) = x := by
  rw [← zmodQZTorsionEquiv_apply_coe, AddEquiv.apply_symm_apply]

/-- **Torsion post-composition equivalence.**  For a `#G`-torsion `ℤ`-module `X`
(every element annihilated by `#G`), post-composition with the inclusion of the
`#G`-torsion subgroup `T = (ℚ/ℤ)[#G] ↪ ℚ/ℤ` is a linear equivalence
`(X →ₗ T) ≃ₗ (X →ₗ ℚ/ℤ)`: injective because the inclusion is, surjective because
every `ℤ`-linear map from a `#G`-torsion `X` into `ℚ/ℤ` lands in the `#G`-torsion
subgroup `T` (`#G • f x = f (#G • x) = 0`).  Auxiliary for `tnZeroDual`. -/
-- blueprint.tex thm:finrec-nakayama-map (χ(σ) ∈ (1/#G)ℤ/ℤ ↪ ℚ/ℤ, torsion argument)
noncomputable def torsionArrowEquiv (X : Type) [AddCommGroup X] [Module ℤ X]
    (hX : ∀ x : X, (Nat.card G : ℤ) • x = 0) :
    (X →ₗ[ℤ]
        (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G : ℤ)))
      ≃ₗ[ℤ] (X →ₗ[ℤ] (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) :=
  LinearEquiv.ofLinearMap
    { toFun := fun f =>
        (Submodule.subtype
          (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G : ℤ))) ∘ₗ f
      map_add' := fun f g => by ext x; simp
      map_smul' := fun c f => by ext x; rfl }
    { toFun := fun h =>
        LinearMap.codRestrict
          (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G : ℤ)) h
          (fun x => (Submodule.mem_torsionBy_iff _ _).mpr (by
            rw [← map_zsmul, hX x, map_zero]))
      map_add' := fun h₁ h₂ => by ext x; simp
      map_smul' := fun c h => by ext x; rfl }
    (by ext h x; simp)
    (by ext f x; simp)

/-- **`ℚ/ℤ`-valued characters via the module quotient.**  Post-composition with
`qModAddCircleEquiv : ℚ ⧸ span ℤ {1} ≃ₗ AddCircle 1` identifies `ℤ`-linear maps
`X →ₗ ℚ/ℤ` with `CharacterModule X = X →+ AddCircle 1`.  (The `CharacterModule`
module structure acts on the source, so this is a `ℤ`-linear equivalence.) -/
-- blueprint.tex foundations:H-2-ab (ℚ/ℤ coefficient bookkeeping)
noncomputable def qArrowCharEquiv (X : Type) [AddCommGroup X] [Module ℤ X] :
    (X →ₗ[ℤ] (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) ≃ₗ[ℤ] (X →+ AddCircle (1 : ℚ)) :=
  LinearEquiv.ofLinearMap
    { toFun := fun f => (qModAddCircleEquiv.toLinearMap.comp f).toAddMonoidHom
      map_add' := fun f g => by ext x; simp
      map_smul' := fun c f => by
        ext x; exact map_smul qModAddCircleEquiv c (f x) }
    { toFun := fun g =>
        { toFun := fun x => qModAddCircleEquiv.symm (g x)
          map_add' := fun x y => by simp only [map_add]
          map_smul' := fun c x => by
            simpa only [Int.cast_id, RingHom.id_apply, AddMonoidHom.coe_comp,
              Function.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe]
              using map_intCast_smul
                ((qModAddCircleEquiv.symm.toLinearMap.toAddMonoidHom).comp g) ℤ ℤ c x }
      map_add' := fun g h => by ext x; simp
      map_smul' := fun c g => by
        ext x; exact map_smul qModAddCircleEquiv.symm c (g x) }
    (by
      ext g x
      simp [LinearMap.toAddMonoidHom_coe])
    (by
      ext f x
      simp [LinearMap.toAddMonoidHom_coe])

/-- **`ℚ/ℤ`-valued characters, typed at `CharacterModule`.**  The same identification as
`qArrowCharEquiv` (post-composition with `qModAddCircleEquiv`), but with codomain literally
`CharacterModule X` (Mathlib's plain `def`), so that consumers whose target is spelled
`CharacterModule X` (the `codEquiv` step of `nakayamaTateDualIso`) stay type-correct at
`.implicit` transparency.  Built field by field rather than as a cast of `qArrowCharEquiv`. -/
-- blueprint.tex foundations:H-2-ab (ℚ/ℤ coefficient bookkeeping)
noncomputable def qArrowCharacterModuleEquiv (X : Type) [AddCommGroup X] [Module ℤ X] :
    (X →ₗ[ℤ] (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) ≃ₗ[ℤ] CharacterModule X :=
  LinearEquiv.ofLinearMap
    { toFun := fun f => (qModAddCircleEquiv.toLinearMap.comp f).toAddMonoidHom
      map_add' := fun f g => by ext x; exact map_add qModAddCircleEquiv (f x) (g x)
      map_smul' := fun c f => by
        ext x; exact map_smul qModAddCircleEquiv c (f x) }
    { toFun := fun g =>
        { toFun := fun x => qModAddCircleEquiv.symm (g x)
          map_add' := fun x y => by
            rw [← map_add qModAddCircleEquiv.symm]
            exact congrArg _ (AddMonoidHom.map_add g x y)
          map_smul' := fun c x =>
            map_intCast_smul ((qModAddCircleEquiv.symm.toLinearMap.toAddMonoidHom).comp g)
              ℤ ℤ c x }
      map_add' := fun g h => by
        ext x; exact map_add qModAddCircleEquiv.symm (g x) (h x)
      map_smul' := fun c g => by
        ext x; exact map_smul qModAddCircleEquiv.symm c (g x) }
    (by
      ext g x
      exact qModAddCircleEquiv.apply_symm_apply (g x))
    (by
      ext f x
      exact qModAddCircleEquiv.symm_apply_apply (f x))

/-- Value of `qArrowCharacterModuleEquiv`: post-composition with `qModAddCircleEquiv`. -/
@[simp] lemma qArrowCharacterModuleEquiv_apply (X : Type) [AddCommGroup X] [Module ℤ X]
    (f : X →ₗ[ℤ] (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) (x : X) :
    qArrowCharacterModuleEquiv X f x = qModAddCircleEquiv (f x) := rfl

/-- **Deliverable 3 — the Tate–Nakayama specialisation** at `i=0`, `A=ℤ`:
`Ĥ⁰(G, Hom(ℤ,C)) ≅ (Ĥ²(G,ℤ))ᵛ`, where `(-)ᵛ = CharacterModule -`.  Obtained by
`asIso (nakayamaAdjoint C Zrep 0)` (using `IsIso` from `tn_nakayama_tate`), then
post-composing with the invariant map `inv C c hC hγ ⊤` and the standard
inclusion `ZMod (#G) = (1/#G)ℤ/ℤ ↪ ℚ/ℤ` into the Pontryagin dual.  The
`nakayamaAdjoint`→`CharacterModule` bookkeeping is deferred. -/
-- blueprint.tex thm:finrec-nakayama-map (Target) + rem:finrec-nakayama-functoriality
-- Length (~40 lines, half of them comments): necessary — it is the assembly of the
-- adjoint iso with the codomain identifications; the reusable pieces are already
-- extracted (`torsionArrowEquiv`, `qArrowCharEquiv`, `zmodQZTorsionEquiv`, `invTop`).
-- The strategy is a direct composite of named isos (not circular, no detour).
noncomputable def tnZeroDual (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) :
    tateCohomology ((Rep.ihom (Zrep (G := G))).obj C) 0 ≅
      ModuleCat.of ℤ (CharacterModule (tateCohomology (Zrep (G := G)) 2)) := by
  classical
  -- `Zrep` is `ℤ`-free, so the Tate–Nakayama adjoint is an iso at `i = 0`.
  haveI : Module.Free ℤ (Zrep (G := G)) := inferInstance
  haveI := tn_nakayama_tate C c hC hγ (Zrep (G := G)) 0
  -- Every element of `Ĥ²(G,ℤ)` is `#G`-torsion (`foundations:annihilation`).
  have hX : ∀ x : (tateCohomology (Zrep (G := G)) 2 : Type),
      (Nat.card G : ℤ) • x = 0 := by
    intro x
    rw [Nat.card_eq_fintype_card, natCast_zsmul]
    exact card_smul_tateCohomology (Zrep (G := G)) 2 x
  -- The invariant map + torsion identification give `Ĥ²(G,C) ≅ (ℚ/ℤ)[#G]`.
  let e0 :
      (tateCohomology C 2 : Type) ≃+
        (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G : ℤ)) :=
    (invTop C c hC hγ).trans (zmodQZTorsionEquiv (G := G))
  -- Promote it to a `ℤ`-linear equivalence (`ℤ`-scalars are unique on the ambient
  -- module structures, so `AddEquiv.toLinearEquiv` with the ambient instances).
  let ea :
      tateCohomology C 2 ≃ₗ[ℤ]
        (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G : ℤ)) :=
    e0.toLinearEquiv (fun r x => by
      simpa only [Int.cast_id] using map_intCast_smul e0 ℤ ℤ r x)
  -- The codomain identification lives entirely on the *nice* torsion target
  -- `T = (ℚ/ℤ)[#G]` (canonical `Module ℤ`), so the hom↔linear-map bridge
  -- `ModuleCat.homLinearEquiv` synthesises `SMulCommClass ℤ ℤ T` without diamond:
  --   `(Ĥ²(G,ℤ) ⟶ T) ≃ₗ (Ĥ²(G,ℤ) →ₗ T) ≃ₗ (Ĥ²(G,ℤ) →ₗ ℚ/ℤ) ≃ₗ CharacterModule …`.
  let codEquiv :
      ((ihom (tateCohomology (Zrep (G := G)) 2)).obj
          (ModuleCat.of ℤ (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})
            (Nat.card G : ℤ))) : Type)
        ≃ₗ[ℤ] CharacterModule (tateCohomology (Zrep (G := G)) 2) :=
    ModuleCat.homLinearEquiv.trans
      ((torsionArrowEquiv (tateCohomology (Zrep (G := G)) 2 : Type) hX).trans
        (qArrowCharEquiv (tateCohomology (Zrep (G := G)) 2 : Type)))
  -- Assemble: adjoint iso, reindex `2-0`/`0+(2-0) = 2`, post-compose `ihom.mapIso ea`
  -- (kept in `ModuleCat`, so `Ĥ²(G,C)`'s Rep-`Module` never meets a linear-map
  -- space), then the codomain identification.
  refine asIso (nakayamaAdjoint C (Zrep (G := G)) 0) ≪≫ eqToIso ?_ ≪≫
    (ihom (tateCohomology (Zrep (G := G)) 2)).mapIso ea.toModuleIso ≪≫
    codEquiv.toModuleIso
  · congr 1

/-- **Forward value of `tnZeroDual`** (helper for `finrec-1-2-3`).  The character
`(tnZeroDual C c hC hγ).hom α` evaluated at `β ∈ Ĥ²(G,ℤ)` is the explicit
composite `qModAddCircleEquiv ∘ zmodQZ ∘ invTop` of the Nakayama cup pairing at
`α ⊗ β`.  Pure definitional unfolding of the curry-adjoint (`monoidalClosed_curry`)
and the codomain identifications (`homLinearEquiv`, `torsionArrowEquiv`,
`qArrowCharEquiv`, `zmodQZTorsionEquiv`); no new mathematics. -/
-- blueprint.tex thm:finrec-nakayama-map (curry unfolding of tnZeroDual)
lemma tnZeroDual_hom_apply (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (α : tateCohomology ((Rep.ihom (Zrep (G := G))).obj C) 0)
    (β : tateCohomology (Zrep (G := G)) 2) :
    (tnZeroDual C c hC hγ).hom.hom α β
      = qModAddCircleEquiv
          (zmodQZ (G := G) (invTop C c hC hγ
            ((eqToHom (show tateCohomology C (0 + (2 - 0)) =
                tateCohomology C 2 from by norm_num)).hom
              ((nakayamaPairing C (Zrep (G := G)) 0).hom (α ⊗ₜ[ℤ] β))))) :=
  rfl

/-- **Deliverable 4 — the target-end iso** `(Ĥ²(G,ℤ))ᵛ ≅ Gᵃᵇ`, reusing
`CFT.Foundations.hTwoZDualIsoAbelianization` (composed with
`tateCohomologyIsoGroupCohomology` degree bookkeeping so it applies to the Tate
`Ĥ²`).  Pontryagin double duality and the abelianization identification are
reused, not re-derived. -/
-- blueprint.tex foundations:H-2-ab
@[implicit_reducible]
noncomputable def tnTargetDual :
    ModuleCat.of ℤ (CharacterModule (tateCohomology (Zrep (G := G)) 2)) ≅
      ModuleCat.of ℤ (Additive (Abelianization G)) :=
  -- `CharacterModule.congr` of ` Ĥ²(G,ℤ) ≅ H²(G,ℤ)` (Tate = group cohomology in
  -- degree 2), then `hTwoZDualIsoAbelianization`. The `eqToIso` mediates the
  -- `CharacterModule`/canonical `Module ℤ` diamond (as in `hTwoZDualIsoAbelianization`).
  eqToIso (show
      ModuleCat.of ℤ (CharacterModule (tateCohomology (Zrep (G := G)) 2)) =
        @ModuleCat.of ℤ _
          (CharacterModule (tateCohomology (Zrep (G := G)) ((2 : ℕ) : ℤ))) _
          (CharacterModule.instModule ℤ
            (tateCohomology (Zrep (G := G)) ((2 : ℕ) : ℤ))) from by
        rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) from by norm_num]
        congr 1
        exact Subsingleton.elim _ _) ≪≫
  (CharacterModule.congr
      (tateCohomologyIsoGroupCohomology (Zrep (G := G)) 2).toLinearEquiv).toModuleIso ≪≫
    eqToIso (show
        @ModuleCat.of ℤ _ (CharacterModule (groupCohomology (Zrep (G := G)) 2)) _
            (CharacterModule.instModule ℤ (groupCohomology (Zrep (G := G)) 2)) =
          ModuleCat.of ℤ (CharacterModule (groupCohomology (Rep.trivial ℤ G ℤ) 2)) from by
        congr 1
        exact Subsingleton.elim _ _) ≪≫
    hTwoZDualIsoAbelianization G

/-! ## The Nakayama map `ρ_G` -/

/-- **Deliverable 5 — the Nakayama map** `ρ = ρ_G : Gᵃᵇ ≅ Ĥ⁰(G,C)`, the composite
`(tnTargetDual).symm ≪≫ (tnZeroDual).symm ≪≫ tateZeroEvalIso`.  This is a genuine
composite of named isos per `rem:finrec-nakayama-functoriality` — NOT defined from
the characterizing identity. -/
-- blueprint.tex thm:finrec-nakayama-map
@[implicit_reducible]
noncomputable def rho (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) :
    ModuleCat.of ℤ (Additive (Abelianization G)) ≅ tateCohomology C 0 :=
  (tnTargetDual (G := G)).symm ≪≫ (tnZeroDual C c hC hγ).symm ≪≫ tateZeroEvalIso C

/-- The blueprint's `Cᴳ/N_G C` packaging of `ρ_G`: `Gᵃᵇ ≅ Cᴳ/N_G C`, obtained by
post-composing `rho` with the norm-quotient description
`tateCohomologyIsoNormQuotient C`. -/
-- blueprint.tex thm:finrec-nakayama-map (ρ_G : Gᵃᵇ ≅ Cᴳ/N_G C)
@[implicit_reducible] noncomputable def rhoNormQuot (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) :
    ModuleCat.of ℤ (Additive (Abelianization G)) ≅ cokernel (tateH0Norm C) :=
  rho C c hC hγ ≪≫ tateCohomologyIsoNormQuotient C

/-! ## The characterizing identity -/

/-- The connecting iso `δ : H¹(G, ℚ/ℤ) ≅ Ĥ²(G, ℤ)` of `0→ℤ→ℚ→ℚ/ℤ→0`.  Genuine
composite of `hTwoZIsoHOneQModZ.symm` (`H¹(G,ℚ/ℤ) ≅ H²(G,ℤ)`) with the Tate–group
comparison `tateCohomologyIsoGroupCohomology Zrep 2` in reverse (`H² ≅ Ĥ²`). -/
-- blueprint.tex foundations:H-2-ab (δ of `0→ℤ→ℚ→ℚ/ℤ→0`)
@[implicit_reducible]
noncomputable def deltaIso :
    groupCohomology (QZMod (G := G)) 1 ≅ tateCohomology (Zrep (G := G)) 2 :=
  (hTwoZIsoHOneQModZ G).symm ≪≫ (tateCohomologyIsoGroupCohomology (Zrep (G := G)) 2).symm

/-- The **trivial pairing** `C ⊗ ℤ → C`, `x ⊗ m ↦ m • x`, as a `G`-module map.
Underlying map is `TensorProduct.rid`; the `Rep`-morphism packaging (same
`Module ℤ` diamond as `trivRightPairingRes`) is deferred. -/
-- blueprint.tex thm:finrec-nakayama-map (trivial pairing `ℤ × C → C`)
@[implicit_reducible] noncomputable def trivPairing : C ⊗ (Zrep (G := G)) ⟶ C :=
  -- `Zrep = 𝟙_ (Rep ℤ G)`, so the trivial pairing `x ⊗ m ↦ m • x` is the right
  -- unitor (underlying `TensorProduct.rid`); cf. `trivRightPairingRes`.
  (ρ_ C).hom

/-- The **Tate cup** `∪ : Ĥ⁰(G,C) ⊗ Ĥ²(G,ℤ) ⟶ Ĥ²(G,C)`, the specialisation of
`CFT.Cup.tateCup` to the trivial pairing at bidegree `(0, 2)`.  The trailing
`eqToHom` absorbs `0 + 2 = 2`. -/
-- blueprint.tex thm:finrec-nakayama-map (∪ : Ĥ⁰(G,C) × H²(G,ℤ) → Ĥ²(G,C))
@[implicit_reducible]
noncomputable def nakayamaCup :
    tateCohomology C 0 ⊗ tateCohomology (Zrep (G := G)) 2 ⟶
      tateCohomology C 2 :=
  CFT.Cup.tateCup C (Zrep (G := G)) C (trivPairing C) 0 2 ≫ eqToHom (by norm_num)

omit [Finite G] [DecidableEq G] in
/-- **Underlying `Rep`-morphism identity** behind `nakayamaCup_eq_evalPairing`:
evaluation-at-`1` of `Hom(ℤ, C)` is scalar multiplication.  Concretely, the
Tate–Nakayama evaluation pairing `evalPairing Zrep C : Hom(ℤ,C) ⊗ ℤ ⟶ C`
factors as the unit iso `evalZC C : Hom(ℤ,C) ≅ C` tensored with `𝟙 ℤ`, followed
by the trivial (right-unitor) pairing `C ⊗ ℤ ⟶ C`.  On elements `φ ⊗ m` both
sides are `φ(m) = m • φ(1)`. -/
-- blueprint.tex thm:finrec-nakayama-map (eval-at-1 = right unitor after evalZC)
lemma evalPairing_zrep_eq :
    evalPairing (Zrep (G := G)) C
      = MonoidalCategory.tensorHom (evalZC C).hom (𝟙 (Zrep (G := G))) ≫ trivPairing C := by
  -- Categorical proof (avoids the `ℤ`-module diamond on the tensor carrier).
  -- `evalZC` is the monoidal-closed unit iso, which factors through `λ⁻¹` and `ev`
  -- (`Zrep = 𝟙_`, so `ihom Zrep` is the internal hom out of the unit).
  have hevalZC : (evalZC C).hom
      = (λ_ ((ihom (𝟙_ (Rep ℤ G))).obj C)).inv ≫ (ihom.ev (𝟙_ (Rep ℤ G))).app C := by
    simp only [evalZC, MonoidalClosed.unitIsoSelf, Iso.symm_hom, Iso.app_inv,
      MonoidalClosed.unitNatIso, conjugateIsoEquiv_apply_inv]
    rw [conjugateEquiv_adjunction_id, ihom.ihom_adjunction_counit,
      MonoidalCategory.leftUnitorNatIso_inv_app]
    -- BUMP (bump-final-green-16): `rw` now closes the goal itself (A.3); trailing `rfl` deleted.
  -- Pure braided-unitor coherence identity (stated over the monoidal unit).
  have hcoh : ∀ (H : Rep ℤ G) (e : (𝟙_ (Rep ℤ G)) ⊗ H ⟶ C),
      (β_ H (𝟙_ (Rep ℤ G))).hom ≫ e
        = (MonoidalCategory.tensorHom ((λ_ H).inv ≫ e) (𝟙 (𝟙_ (Rep ℤ G)))) ≫ (ρ_ C).hom := by
    intro H e
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.comp_whiskerRight, Category.assoc,
      MonoidalCategory.rightUnitor_naturality, ← Category.assoc,
      MonoidalCategory.rightUnitor_naturality]
    congr 1
    rw [← braiding_leftUnitor]
    simp
  rw [evalPairing, trivPairing, hevalZC]
  exact hcoh _ _

omit [DecidableEq G] in
/-- **finrec-1-2-1 — cup/eval compatibility.**  The trivial-pairing Tate cup
`nakayamaCup C` on `Ĥ⁰(G,C) ⊗ Ĥ²(G,ℤ)` agrees, after the degree-`0` unit
identification `tateZeroEvalIso`, with the Tate–Nakayama evaluation pairing
`nakayamaPairing C Zrep 0` on `Ĥ⁰(G,Hom(ℤ,C)) ⊗ Ĥ²(G,ℤ)`.  This is the
functoriality clause `IsTateCup.functorial` of the Tate cup product applied to the
unit square `(evalZC C ⊗ 𝟙) ≫ trivPairing = evalPairing` (`evalPairing_zrep_eq`),
plus the degree bookkeeping `0 + (2 - 0) = 2`. -/
-- blueprint.tex thm:finrec-nakayama-map (nakayamaCup ≡ nakayamaPairing C Zrep 0)
lemma nakayamaCup_eq_evalPairing
    (α : tateCohomology ((Rep.ihom (Zrep (G := G))).obj C) 0)
    (β : tateCohomology (Zrep (G := G)) 2) :
    (nakayamaCup C).hom ((tateZeroEvalIso C).hom.hom α ⊗ₜ[ℤ] β)
      = (eqToHom (congrArg (tateCohomology C)
            (by norm_num : (0 + (2 - 0) : ℤ) = 2))).hom
          ((nakayamaPairing C (Zrep (G := G)) 0).hom (α ⊗ₜ[ℤ] β)) := by
  -- Functoriality of the Tate cup in its pairing argument, at bidegree `(0, 2)`.
  have hsq : MonoidalCategory.tensorHom (evalZC C).hom (𝟙 (Zrep (G := G))) ≫ trivPairing C
      = evalPairing (Zrep (G := G)) C ≫ 𝟙 C := by
    rw [Category.comp_id]; exact (evalPairing_zrep_eq C).symm
  have hfun := (CFT.Cup.tateCup_isTateCup (k := ℤ) (G := G)).functorial
    (evalZC C).hom (𝟙 (Zrep (G := G))) (𝟙 C) (evalPairing (Zrep (G := G)) C)
    (trivPairing C) hsq 0 2
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at hfun
  -- Evaluate the morphism identity at `α ⊗ₜ β`.
  have key := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfun) (α ⊗ₜ[ℤ] β)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_tensorHom,
    ModuleCat.hom_id, LinearMap.id_coe, id_eq] at key
  -- `key : (tateCup … trivPairing 0 2)(tateZeroEvalIso α ⊗ₜ β)`
  --   `= (nakayamaPairing C Zrep 0)(α ⊗ₜ β)`.
  have key2 : (CFT.Cup.tateCup C (Zrep (G := G)) C (trivPairing C) 0 2).hom
        ((tateZeroEvalIso C).hom.hom α ⊗ₜ[ℤ] β)
      = (nakayamaPairing C (Zrep (G := G)) 0).hom (α ⊗ₜ[ℤ] β) := key
  -- Unfold `nakayamaCup` and finish by the degree-`(0,2)` identity (`2 - 0` defeq `2`).
  simp only [nakayamaCup, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact congrArg _ key2

omit [DecidableEq G] in
/-- The character value `χ(σ)` is `#G`-torsion in `ℚ/ℤ`: `#G • χ = 0` in
`H¹(G, ℚ/ℤ)` (`foundations:annihilation`), transported through the linear
identification `hOneQModZIsoHom` and evaluated at `σ`. -/
-- blueprint.tex foundations:annihilation (Prop. 1.15) applied to χ(σ)
lemma charValue_card_smul (χ : groupCohomology (QZMod (G := G)) 1)
    (σ : Additive (Abelianization G)) :
    (Nat.card G : ℤ) •
        ((hOneQModZIsoHom (G := G)).hom.hom χ σ) = 0 := by
  -- `#G` annihilates `H¹(G, ℚ/ℤ)`, transported from Tate cohomology.
  set iso := tateCohomologyIsoGroupCohomology (QZMod (G := G)) 1 with hiso
  have hz := card_smul_tateCohomology (QZMod (G := G)) (1 : ℤ) (iso.inv.hom χ)
  have hpush := congrArg (fun y => iso.hom.hom y) hz
  simp only [map_nsmul, map_zero] at hpush
  have hinv : iso.hom.hom (iso.inv.hom χ) = χ :=
    congrArg (fun f : groupCohomology (QZMod (G := G)) 1 ⟶ _ => f.hom χ) iso.inv_hom_id
  rw [hinv] at hpush
  -- `hpush : Fintype.card G • χ = 0`.
  have hzero : (Nat.card G : ℤ) • χ = 0 := by
    rw [Nat.card_eq_fintype_card, natCast_zsmul]; exact hpush
  -- the evaluation `χ ↦ (L χ) σ` is additive; push `#G • χ = 0` through it.
  let E : groupCohomology (QZMod (G := G)) 1 →+ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) :=
    { toFun := fun χ => (hOneQModZIsoHom (G := G)).hom.hom χ σ
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hE : (Nat.card G : ℤ) • E χ = 0 := by rw [← map_zsmul, hzero, map_zero]
  exact hE

/-- Character evaluation `χ(σ) ∈ (1/#G)ℤ/ℤ = ZMod (#G)` of a class
`χ ∈ H¹(G, ℚ/ℤ)` at `σ ∈ Gᵃᵇ`, via `H¹(G,ℚ/ℤ) ≅ Hom(Gᵃᵇ, ℚ/ℤ)`
(`hOneQModZIsoHom` / abelianization) and the `#G`-torsion identification
`(1/#G)ℤ/ℤ ≅ ZMod (#G)` (`zmodQZTorsionEquiv`).  The value lands in the
`#G`-torsion subgroup by `charValue_card_smul` (`foundations:annihilation`), so
we pull it back along `zmodQZTorsionEquiv`. -/
-- blueprint.tex thm:finrec-nakayama-map (χ(σ))
noncomputable def charEval (χ : groupCohomology (QZMod (G := G)) 1)
    (σ : Additive (Abelianization G)) : ZMod (Nat.card G) :=
  (zmodQZTorsionEquiv (G := G)).symm
    ⟨(hOneQModZIsoHom (G := G)).hom.hom χ σ,
      (Submodule.mem_torsionBy_iff _ _).mpr (charValue_card_smul χ σ)⟩

private theorem char_eqToIso_inv_apply {A : Type} [AddCommGroup A] {m1 m2 : Module ℤ A}
    (h : @ModuleCat.of ℤ _ A _ m1 = @ModuleCat.of ℤ _ A _ m2) (y : A) :
    (ConcreteCategory.hom (eqToIso h).inv) y = y := by
  have hm : m2 = m1 := Subsingleton.elim _ _
  subst hm
  rfl

/-- Pointwise value of `CharacterModule.dual`: `(dual f L) a = L (f a)`.  Stated with
`CharacterModule`'s own coercion, so it rewrites where `CharacterModule.dual_apply` +
`AddMonoidHom.comp_apply` would expose the `CharacterModule B = B →+ AddCircle 1` unfolding. -/
private theorem charDual_apply_apply {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ A] [Module ℤ B]
    (f : A →ₗ[ℤ] B) (L : CharacterModule B) (a : A) :
    CharacterModule.dual f L a = L (f a) := rfl

omit [DecidableEq G] in
/-- **Target-end Pontryagin evaluation** (helper for `finrec-1-2-3`).  Unfolds the
value at `y ∈ H²(G,ℤ)` of the character `(hTwoZDualIsoAbelianization G).symm σ`
obtained from `σ ∈ Gᵃᵇ` by inverse Pontryagin double duality.  It is the
character `y ↦ qModAddCircleEquiv (δ y)(σ)`, where `δ = hOneQModZIsoHom ∘
hTwoZIsoHOneQModZ` presents `H²(G,ℤ) ≅ Hom(Gᵃᵇ, ℚ/ℤ)`; this is exactly the
defining content of `hTwoZDualIsoAbelianization` (`characterModuleReflexive`). -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20) — Pontryagin double-dual evaluation
private theorem hTwoZDual_symm_apply_eval
    (σ : Additive (Abelianization G))
    (y : groupCohomology (Rep.trivial ℤ G ℤ) 2) :
    ((hTwoZDualIsoAbelianization G).toLinearEquiv.symm σ) y
      = qModAddCircleEquiv
          ((hOneQModZIsoHom G).toLinearEquiv ((hTwoZIsoHOneQModZ G).toLinearEquiv y) σ) := by
  rw [hTwoZDualIsoAbelianization_symm_apply_eq G σ, charDual_apply_apply,
    characterModuleReflexive_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    homToChar]
  rfl

omit [DecidableEq G] in
/-- **Bridging lemma**: value at `β ∈ Ĥ²(G,ℤ)` of the character
`(tnTargetDual).symm σ`.  Unfolds `tnTargetDual` (an `eqToIso`-mediated
`CharacterModule.congr` of the Tate–group comparison composed with
`hTwoZDualIsoAbelianization`) down to the underlying dual, reducing to
`hTwoZDual_symm_apply_eval` at `y = comparison β`. -/
-- blueprint.tex foundations:H-2-ab (target-end evaluation of tnTargetDual)
private theorem tnTargetDual_symm_apply_eval
    (σ : Additive (Abelianization G))
    (β : tateCohomology (Zrep (G := G)) 2) :
    ((tnTargetDual (G := G)).symm.hom.hom σ) β
      = ((hTwoZDualIsoAbelianization G).toLinearEquiv.symm σ)
          ((tateCohomologyIsoGroupCohomology (Zrep (G := G)) 2).toLinearEquiv β) := by
  simp only [tnTargetDual, Iso.trans_symm, Iso.trans_hom, Iso.symm_hom,
    ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_inv,
    ConcreteCategory.hom_ofHom]
  rw [char_eqToIso_inv_apply, char_eqToIso_inv_apply]
  simp only [CharacterModule.congr, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    CharacterModule.dual_apply, Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply,
    LinearEquiv.coe_coe]
  rfl

/-- **Deliverable 6 — the characterizing identity** (`thm:finrec-nakayama-map`).
For all `σ ∈ Gᵃᵇ` and `χ ∈ H¹(G, ℚ/ℤ)`,

    χ(σ) = inv(ρ(σ) ∪ δχ),

where `ρ = rho`, `δ = deltaIso`, `∪ = nakayamaCup`, and `inv = invTop`.  No added
hypotheses; `γ` enters only through `inv`. -/
-- blueprint.tex thm:finrec-nakayama-map (characterizing identity)
theorem finrec_nakayama_map_spec (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (σ : Additive (Abelianization G)) (χ : groupCohomology (QZMod (G := G)) 1) :
    charEval (G := G) χ σ =
      invTop C c hC hγ
        ((nakayamaCup C).hom
          ((rho C c hC hγ).hom.hom σ ⊗ₜ[ℤ] (deltaIso (G := G)).hom.hom χ)) := by
  classical
  set β : tateCohomology (Zrep (G := G)) 2 :=
    (deltaIso (G := G)).hom.hom χ with hβ
  set αT : CharacterModule (tateCohomology (Zrep (G := G)) 2) :=
    (tnTargetDual (G := G)).symm.hom.hom σ with hαT
  set α : tateCohomology ((Rep.ihom (Zrep (G := G))).obj C) 0 :=
    (tnZeroDual C c hC hγ).symm.hom.hom αT with hα
  -- `ρ(σ) = tateZeroEvalIso(α)` by unfolding the composite `rho`.
  have hrho : (rho C c hC hγ).hom.hom σ = (tateZeroEvalIso C).hom.hom α := by
    simp only [rho, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [← hαT, ← hα]
  -- round-trip: `tnZeroDual.hom (tnZeroDual.symm αT) = αT`.
  have hround : (tnZeroDual C c hC hγ).hom.hom α = αT := by
    rw [hα, Iso.symm_hom, Iso.inv_hom_id_apply]
  -- `compZ β = (hTwoZIsoHOneQModZ).symm χ`, so `hTwoZ (compZ β) = χ`.
  have hcompβ : (tateCohomologyIsoGroupCohomology (Zrep (G := G)) 2).toLinearEquiv β
      = (hTwoZIsoHOneQModZ G).toLinearEquiv.symm χ := by
    rw [hβ]
    simp only [deltaIso, Iso.trans_hom, ModuleCat.comp_apply, Iso.toLinearEquiv_apply]
    rw [Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply]
    simp only [Iso.symm_hom]
    exact Iso.inv_hom_id_apply (tateCohomologyIsoGroupCohomology (Zrep (G := G)) 2) _
  -- the character value of `(tnZeroDual.hom α)` at `β` is `qModAddCircleEquiv (χ(σ))`.
  have hval : (tnZeroDual C c hC hγ).hom.hom α β
      = qModAddCircleEquiv ((hOneQModZIsoHom (G := G)).hom.hom χ σ) := by
    rw [hround, hαT, tnTargetDual_symm_apply_eval, hTwoZDual_symm_apply_eval, hcompβ,
      LinearEquiv.apply_symm_apply]
    rfl
  -- assemble via injectivity of `zmodQZ`.
  apply zmodQZ_injective (G := G)
  rw [hrho, nakayamaCup_eq_evalPairing, charEval]
  -- LHS: `zmodQZ (zmodQZTorsionEquiv.symm ⟨χ(σ), _⟩) = χ(σ)`.
  rw [zmodQZ_zmodQZTorsionEquiv_symm]
  -- RHS: `χ(σ) = zmodQZ (invTop (eqToHom (nakayamaPairing (α ⊗ β))))` from `tnZeroDual_hom_apply`.
  have h := tnZeroDual_hom_apply C c hC hγ α β
  rw [hval] at h
  exact qModAddCircleEquiv.injective h

/-! ## Invariant-map / corestriction compatibility (`inv_G ∘ cor = inv_H`)

The compatibility of the invariant maps with corestriction, needed to convert the
cup-product identity of `tn_nakayama_tate_naturality` clause (2) into commutativity
of the square of adjoint isomorphisms (`naturality_cor_square`, `finrec-4-5-4`).

Route (blueprint `rem:finrec-naturality-lean`): the whole-group invariant map sends
the fundamental class `γ` to `1` and the `H`-level invariant map sends the
restricted class `γ_H = res^G_H γ` to `1` (both `finrec-4-5-3-1`); then
`cor^H_G γ_H = [G:H] γ` (`foundations:cor-res`, here via the Tate identity
`tateCor ∘ tateRes = [G:H]`, `CFT.Foundations.tateCor_tateRes_apply`), and
cyclicity of `Ĥ²(H,C)` (a fundamental class generates) reduce the general identity
to these two normalisations. -/

/-- **The whole-group invariant map sends the fundamental class to `1`.**  Deferred
cohomological normalisation: `invTop` is built from the inverse of the degree-`0`
`δ²`-iso, which by construction sends the generator `1̄ ∈ Ĥ⁰(G,ℤ)` to `γ`. -/
-- blueprint.tex tn:cup-delta-gamma (inv sends γ ↦ 1); rem:finrec-naturality-lean
theorem invTop_tateClass (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) :
    invTop C c hC hγ (tateClassOfCocycle C c) = 1 := by
  classical
  have hcard : Nat.card ↥(⊤ : Subgroup G) = Nat.card G :=
    Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv
  -- Unfold `invTop`: it is `(resTopIso.symm ⤳ inv ⊤)` followed by the cardinality
  -- cast `hcard ▸ refl`.  On `γ` the middle map is `inv ⊤ (resTopIso.inv γ) = 1`
  -- (`CFT.TateNakayama.inv_resTopIso_inv_tateClass`), and casting `1` yields `1`.
  rw [invTop]
  simp only [AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv]
  -- `resTopIso.symm.toLinearEquiv` coe is defeq to `resTopIso.inv.hom`, so the
  -- middle map is `inv ⊤ (resTopIso.inv γ) = 1` (`inv_resTopIso_inv_tateClass`).
  -- `erw`: plain `rw` (also after `simp only [Iso.toLinearEquiv_apply, Iso.symm_hom]`)
  -- finds no occurrence: the coercion of `resTopIso.symm.toLinearEquiv` matches
  -- `resTopIso.inv.hom` only up to instance unfolding.
  erw [CFT.TateNakayama.inv_resTopIso_inv_tateClass C c hC hγ]
  -- The trailing cardinality cast `hcard ▸ AddEquiv.refl _` sends `1 ↦ 1`.
  have gen : ∀ {a b : ℕ} (h : a = b),
      (h ▸ AddEquiv.refl (ZMod a) : ZMod a ≃+ ZMod b) (1 : ZMod a) = (1 : ZMod b) := by
    intro a b h; subst h; rfl
  exact gen hcard

/-- **The `H`-level invariant map sends the restricted fundamental class to `1`.**
Same normalisation as `invTop_tateClass`, for the subgroup `H` and the restricted
class `γ_H = res^G_H γ` (a fundamental class for `↥H` by
`tn:class-module-restriction`). -/
-- blueprint.tex tn:cup-delta-gamma (inv sends γ_H ↦ 1); rem:finrec-naturality-lean
theorem inv_tateRes_tateClass (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (H : Subgroup G) [Finite ↥H] :
    inv C c hC hγ H ((tateRes C H 2).hom (tateClassOfCocycle C c)) = 1 :=
  CFT.TateNakayama.inv_tateRes_class C c hC hγ H

/-- **Invariant-map / corestriction compatibility** (`inv_G ∘ cor = inv_H`).
For a subgroup `H ⊆ G` and `x ∈ Ĥ²(↥H, res^G_H C)`, the whole-group invariant of
the corestriction `cor^H_G x` and the `H`-level invariant of `x` agree as elements
of `ℚ/ℤ` (under the standard inclusions `ZMod (#G), ZMod (#H) ↪ ℚ/ℤ` given by
`zmodQZ`):
`inv_G(cor^H_G x) = inv_H(x)`.  This is blueprint `rem:finrec-naturality-lean`,
clause (2) glue: no fresh cohomology, only `tateCor ∘ tateRes = [G:H]`, the
normalisations `invTop_tateClass` / `inv_tateRes_tateClass`, and cyclicity of
`Ĥ²(↥H, C)`. -/
-- blueprint.tex rem:finrec-naturality-lean (inv_G ∘ cor = inv_H); foundations:cor-res
theorem zmodQZ_invTop_tateCor (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (H : Subgroup G) [Finite ↥H]
    (x : tateCohomology (Rep.res H.subtype C) 2) :
    zmodQZ (G := G) (invTop C c hC hγ ((tateCor C H 2).hom x))
      = zmodQZ (G := ↥H) (inv C c hC hγ H x) := by
  classical
  -- `γ_H = res^G_H γ` is a fundamental class for `↥H`, so it generates `Ĥ²(↥H,C)`.
  have hfH := tateRes_isFundamentalClass C hC (tateClassOfCocycle C c) hγ H
  -- (FACT-1/P4) the `Subsingleton.elim (Fintype.ofFinite _) ‹Fintype _›` reconciliation
  -- is dead: with `[Finite ↥H]` + uniform `Fintype.ofFinite`, both witnesses coincide.
  have hfH' : AddSubgroup.zmultiples ((tateRes C H 2).hom (tateClassOfCocycle C c)) = ⊤ := by
    rw [IsFundamentalClass] at hfH; exact hfH
  have hx : x ∈ AddSubgroup.zmultiples ((tateRes C H 2).hom (tateClassOfCocycle C c)) := by
    rw [hfH']; exact AddSubgroup.mem_top x
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  -- Reduce to the generator: `x = m • γ_H`.
  rw [← hm]
  -- Left side: `cor(m • γ_H) = m • (H.index • γ)` and `inv_G γ = 1`.
  rw [map_zsmul (tateCor C H 2).hom, tateCor_tateRes_apply C H 2 (tateClassOfCocycle C c),
    map_zsmul (invTop C c hC hγ), map_nsmul (invTop C c hC hγ), invTop_tateClass]
  -- Right side: `inv_H (m • γ_H) = m • 1`.
  rw [map_zsmul (inv C c hC hγ H), inv_tateRes_tateClass]
  -- Both invariants are now integer/nat multiples of `1`; rewrite as integer casts.
  have eL : (m • (H.index • (1 : ZMod (Nat.card G))))
      = (((m * (H.index : ℤ)) : ℤ) : ZMod (Nat.card G)) := by
    rw [zsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have eR : (m • (1 : ZMod (Nat.card ↥H))) = ((m : ℤ) : ZMod (Nat.card ↥H)) := by
    rw [zsmul_eq_mul, mul_one]
  rw [eL, eR, zmodQZ_intCast, zmodQZ_intCast]
  -- Reduce to the rational identity `(m·[G:H])/#G = m/#H`, using `#G = [G:H]·#H`.
  congr 1
  have hcardH : (0 : ℚ) < (Nat.card ↥H : ℚ) := by exact_mod_cast Nat.card_pos (α := ↥H)
  have hidx : (H.index : ℚ) ≠ 0 := by
    exact_mod_cast H.index_ne_zero_of_finite
  have hcard : (Nat.card G : ℚ) = (H.index : ℚ) * (Nat.card ↥H : ℚ) := by
    exact_mod_cast (H.index_mul_card).symm
  rw [hcard]
  push_cast
  field_simp

end CFT.FiniteReciprocity

