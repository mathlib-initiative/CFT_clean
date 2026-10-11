/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NaturalityGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardComplexGroupIso


/-!
# Change-of-group canonicity of the trivial-module norm-quotient iso to `ZMod (#G)`

For a group isomorphism `e : G₁ ≃* G₂` of finite groups and the trivial `ℤ`-modules
`Rep.trivial ℤ Gᵢ ℤ`, the degree-`0` identification
`cokernelTateH0NormTrivialIsoZMod G : cokernel (tateH0Norm (Rep.trivial ℤ G ℤ))
  ≅ ModuleCat.of ℤ (ZMod (Nat.card G))` (`CFT/Foundations/Tate.lean`) is canonical
under `e`: the norm-quotient transport `cokernelNormTransport e φ` for the trivial
relabel `φ = (resTrivialIso e).symm` intertwines the two identifications with the
`ℤ`-linear cast `ZMod (#G₁) → ZMod (#G₂)` induced by `#G₁ = #G₂`.

## Main results

* `zmodCastCard e : ModuleCat.of ℤ (ZMod (#G₁)) ⟶ ModuleCat.of ℤ (ZMod (#G₂))` — the
  `ℤ`-linear residue cast `(a : ℤ) : ZMod (#G₁) ↦ (a : ℤ) : ZMod (#G₂)`, via
  `ZMod.castHom` for `#G₂ ∣ #G₁` (`Nat.card_congr e.toEquiv`).
* `cokernelTateH0NormTrivialIsoZMod_naturality` — the change-of-group canonicity
  square
  `(cokernelTateH0NormTrivialIsoZMod G₁).hom ≫ zmodCastCard e
     = cokernelNormTransport e φ ≫ (cokernelTateH0NormTrivialIsoZMod G₂).hom`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
  TateCohomology TateCohomology groupCohomology

namespace ClassFieldTheory

-- Enumerations obtained from `[Finite _]` via the proof-irrelevant `Fintype.ofFinite` local
-- instance. The source carried a file-level `attribute [local instance] Fintype.ofFinite`, which
-- the port standard (rule 1) forbids; a named `local instance` is `instanceReducible`, so the
-- statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling
-- (TechDebt.md §21; idiom of `CFT/FiniteReciprocity/NakayamaMap.lean`).
noncomputable local instance instFintypeOfFiniteNaturalityGroupIsoZMod (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
  [DecidableEq G₁] [DecidableEq G₂]

/-- **The `ℤ`-linear residue cast `ZMod (#G₁) → ZMod (#G₂)` induced by `#G₁ = #G₂`.**
Concretely the ring-hom `ZMod.castHom` for the divisibility `#G₂ ∣ #G₁` (an equality
here, `Nat.card_congr e.toEquiv`), read as a `ℤ`-linear `ModuleCat ℤ` morphism.  It
sends the residue `(a : ℤ) : ZMod (#G₁)` to `(a : ℤ) : ZMod (#G₂)`. -/
-- blueprint.tex foundations:tate-def (Ĥ⁰(G,ℤ)=ℤ/#Gℤ): the residue cast under `#G₁=#G₂`.
@[implicit_reducible]
noncomputable def zmodCastCard (e : G₁ ≃* G₂) :
    ModuleCat.of ℤ (ZMod (Nat.card G₁)) ⟶ ModuleCat.of ℤ (ZMod (Nat.card G₂)) :=
  ModuleCat.ofHom
    (ZMod.castHom (dvd_of_eq (Nat.card_congr e.toEquiv).symm)
      (ZMod (Nat.card G₂))).toAddMonoidHom.toIntLinearMap

omit [Finite G₁] [Finite G₂] [DecidableEq G₁] [DecidableEq G₂] in
@[simp]
lemma zmodCastCard_intCast (e : G₁ ≃* G₂) (a : ℤ) :
    (zmodCastCard e).hom ((a : ZMod (Nat.card G₁))) = (a : ZMod (Nat.card G₂)) := by
  change (ZMod.castHom (dvd_of_eq (Nat.card_congr e.toEquiv).symm)
      (ZMod (Nat.card G₂))) ((a : ZMod (Nat.card G₁))) = _
  exact map_intCast _ a

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- **Change-of-group canonicity of `cokernelTateH0NormTrivialIsoZMod`.**  Under a
group isomorphism `e : G₁ ≃* G₂` of finite groups, the norm-quotient transport
`cokernelNormTransport e φ` for the trivial-module relabel
`φ = (resTrivialIso e).symm : Rep.trivial ℤ G₁ ℤ ≅ Rep.res e (Rep.trivial ℤ G₂ ℤ)`
intertwines the degree-`0` trivial-module identifications
`cokernelTateH0NormTrivialIsoZMod Gᵢ : cokernel (tateH0Norm (Rep.trivial ℤ Gᵢ ℤ))
  ≅ ModuleCat.of ℤ (ZMod (#Gᵢ))` with the residue cast `zmodCastCard e`. -/
-- blueprint.tex foundations:tate-def (Ĥ⁰(G,ℤ)=ℤ/#Gℤ), change-of-group canonicity
-- Long proof (≈45 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  Yes: it evaluates both sides on a representative `x : ℤ`
--   through `recProjection_naturality` and the `H0Iso` identifications.
-- * General lemma to extract, or a construction to fix?  `zmodCastCard_intCast` is the
--   extracted value lemma; the remainder is specific to the square.
-- * Strategy suboptimal or circular?  No.
theorem cokernelTateH0NormTrivialIsoZMod_naturality (e : G₁ ≃* G₂) :
    (cokernelTateH0NormTrivialIsoZMod G₁).hom ≫ zmodCastCard e
      = cokernelNormTransport e (TateCohomology.resTrivialIso e).symm
          ≫ (cokernelTateH0NormTrivialIsoZMod G₂).hom := by
  classical
  set A₁ : Rep ℤ G₁ := Rep.trivial ℤ G₁ ℤ with hA₁
  set A₂ : Rep ℤ G₂ := Rep.trivial ℤ G₂ ℤ with hA₂
  set φ : A₁ ≅ Rep.res e.toMonoidHom A₂ := (TateCohomology.resTrivialIso e).symm with hφ
  -- Cancel the epi `p = H0Iso.inv ≫ cokernel.π` on the left, reducing to a
  -- pointwise statement over the invariants `x ∈ A₁ᴳ¹ = ℤ`.
  refine (cancel_epi ((groupCohomology.H0Iso A₁).inv
    ≫ cokernel.π (tateH0Norm A₁))).1 ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  -- LHS: iso₁ sends the class of `x` to `(x : ℤ) : ZMod (#G₁)`, then cast.
  have hπ : cokernelNormTransport e φ
      (cokernel.π (tateH0Norm A₁) ((groupCohomology.H0Iso A₁).inv.hom x))
      = cokernel.π (tateH0Norm A₂)
          ((groupCohomologyIsoOfCompatiblePair e φ.symm 0).hom
            ((groupCohomology.H0Iso A₁).inv.hom x)) := by
    simp [cokernelNormTransport]
  -- Identify `q x := (groupCohomologyIsoOfCompatiblePair e φ.symm 0).hom (H0Iso.inv x)`
  -- as `H0Iso.inv x'` for the invariant `x'` with `(x' : ℤ) = (x : ℤ)`.
  set qx : groupCohomology A₂ 0 :=
    (groupCohomologyIsoOfCompatiblePair e φ.symm 0).hom
      ((groupCohomology.H0Iso A₁).inv.hom x) with hqx
  set x' : A₂.ρ.invariants := (groupCohomology.H0Iso A₂).hom.hom qx with hx'
  have hqxinv : (groupCohomology.H0Iso A₂).inv.hom x' = qx := by
    rw [hx']
    exact (groupCohomology.H0Iso A₂).hom_inv_id_apply qx
  -- `(x' : ℤ) = (x : ℤ)` via the `map_H0Iso_hom_f` naturality square.
  have hmapqx : (groupCohomology.map e.symm.toMonoidHom (compatResSymmHom e φ.symm) 0).hom
      ((groupCohomology.H0Iso A₁).inv.hom x) = qx := by
    rw [hqx, groupCohomologyIsoOfCompatiblePair_hom]
  have hval : ((x' : A₂) : ℤ) = ((x : A₁) : ℤ) := by
    have hnat := groupCohomology.map_H0Iso_hom_f_apply (f := e.symm.toMonoidHom)
      (φ := compatResSymmHom e φ.symm) ((groupCohomology.H0Iso A₁).inv.hom x)
    -- LHS of hnat: `(shortComplexH0 A₂).f (H0Iso A₂ (map ... (H0Iso A₁.inv x)))`
    --   = ↑x' (subtype of the invariant).
    -- RHS: `φ (shortComplexH0 A₁).f (H0Iso A₁ (H0Iso A₁.inv x))` = ↑x (φ = id on ℤ).
    rw [(groupCohomology.H0Iso A₁).inv_hom_id_apply, hmapqx, ← hx'] at hnat
    simp only [groupCohomology.shortComplexH0_f,
      compatResSymmHom_hom_toLinearMap] at hnat
    exact hnat
  -- Assemble both sides.
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [cokernelTateH0NormTrivialIsoZMod_apply G₁ x]
  rw [zmodCastCard_intCast]
  rw [hπ, ← hqxinv, cokernelTateH0NormTrivialIsoZMod_apply G₂ x']
  rw [hval]

end ClassFieldTheory
