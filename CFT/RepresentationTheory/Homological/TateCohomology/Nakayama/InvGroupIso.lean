/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.SplitDeltaSqGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.Theorem

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NaturalityGroupIso

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NaturalityGroupIsoZMod


/-!
# Change-of-group naturality of the invariant map `inv` (at `H = ⊤`)

Let `e : G₁ ≃* G₂` be an isomorphism of finite groups, `C₂ : Rep ℤ G₂` a class
module with fundamental cocycle `c₂`, `C₁ : Rep ℤ G₁` with a compatible
coefficient iso `φ : C₁ ≅ Rep.res e C₂`, and
`c₁ := splittingCocycleRelabel e C₂ c₂ C₁ φ` the transported cocycle.

The invariant map (`CFT/TateNakayama/Theorem.lean`, blueprint `tn:cup-delta-gamma`)
`inv C c hC hγ H : Ĥ²(H, res C) ≃+ ZMod (#H)` is, at `H = ⊤`, the additive form
of the `ℤ`-module composite iso
```
e' = eqToIso (2 = 0+2)
   ≪≫ (asIso (splitDeltaSq C c ⊤ 0)).symm
   ≪≫ tateCohomologyIsoNormQuotient (Rep.res ⊤.subtype (Rep.trivial ℤ G ℤ))
   ≪≫ cokernelTateH0NormTrivialIsoZMod ↥⊤.
```

This file records the **change-of-group naturality square** for `inv` at
`H = ⊤`: the degree-`2` relabel iso `Ĥ²(⊤, res C₂) ≅ Ĥ²(⊤, res C₁)` and the
residue cast `ZMod (#⊤_{G₂}) → ZMod (#⊤_{G₁})` intertwine `inv C₂ c₂ ⊤` with
`inv C₁ c₁ ⊤`.

The proof is a pure assembly of the naturality of each of the four factors of
`e'` under `e`, restricted to `⊤` via `splittingTopEquiv e`:

* `eqToIso (2 = 0+2)` — `eqToHom` naturality (degree normalisation),
  `tateCohomologyIsoOfCompatiblePair_eqToHom_naturality`;
* `splitDeltaSq` — the sibling `splitDeltaSq_top_naturality`
  (`SplitDeltaSqGroupIso.lean`);
* `tateCohomologyIsoNormQuotient` — the generic
  `tateCohomologyIsoNormQuotient_naturality_groupIso`
  (`NaturalityGroupIso.lean`), instantiated at the `⊤`-restricted trivial module;
* `cokernelTateH0NormTrivialIsoZMod` — the generic
  `cokernelTateH0NormTrivialIsoZMod_naturality`
  (`NaturalityGroupIsoZMod.lean`), giving the `ZMod` residue cast `zmodCastCard`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits groupCohomology
open TateCohomology ClassFieldTheory

namespace TateCohomology

variable {G₁ G₂ : Type} [Group G₁] [Group G₂]
  [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂]
variable (e : G₁ ≃* G₂)
variable (C₂ : Rep ℤ G₂) (c₂ : cocycles₂ C₂)
variable (C₁ : Rep ℤ G₁) (φ : C₁ ≅ Rep.res e.toMonoidHom C₂)

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- Reconciliation: the two trivial-module relabel isos appearing in the
factor-3 (`resTopRelabel`) and factor-4 (`resTrivialIso`) lemmas induce the same
norm-quotient transport. -/
lemma cokernelNormTransport_trivial_recon :
    cokernelNormTransport (splittingTopEquiv e)
        (resTopRelabel e (resTrivialRelabel e)).symm
      = cokernelNormTransport (splittingTopEquiv e)
          (TateCohomology.resTrivialIso (splittingTopEquiv e)).symm := by
  rfl

omit [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂] in
/-- Residue-cast round trip: the `#⊤₁ = #⊤₂` cast followed by the `#⊤₂ = #⊤₁`
cast is the identity on `ZMod (#⊤₁)`. -/
lemma zmodCastCard_roundtrip :
    zmodCastCard (splittingTopEquiv e) ≫ zmodCastCard (splittingTopEquiv e.symm)
      = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
  rw [zmodCastCard_intCast, zmodCastCard_intCast]

/-- **Change-of-group naturality of the invariant map `inv` at `H = ⊤`.**
The degree-`2` relabel `Ĥ²(⊤, res C₂) ≅ Ĥ²(⊤, res C₁)` and the residue cast
`ZMod (#⊤_{G₂}) → ZMod (#⊤_{G₁})` intertwine `inv C₂ c₂ ⊤` with `inv C₁ c₁ ⊤`. -/
-- blueprint.tex tn:cup-delta-gamma (inv, change-of-group naturality at H = ⊤)
-- Proof length (~90 lines), the three questions: (1) necessary? Half of it is `set`
-- abbreviations naming the four factors of `inv` and their relabels on both sides, which the
-- factor squares `hA`–`hD` are stated in; the assembly proper is ~30 lines of `rw`. (2) Lemma to
-- extract / construction to fix? Each factor square is already a library lemma (one per factor,
-- see the module docstring) and `inv` is entered through its interface `inv_eq_comp_apply`;
-- what remains is the specific gluing of these four squares, used only here. (3) Strategy: the
-- direct factor-by-factor pasting, not circular (no lemma here mentions `inv`).
theorem inv_top_naturality
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁
      (tateClassOfCocycle C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ)))
    (x : ↥(tateCohomology (Rep.res (⊤ : Subgroup G₂).subtype C₂) 2)) :
    inv C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ) hC₁ hγ₁ ⊤
        ((tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e)
          (resTopRelabel e φ.symm) 2).hom.hom x)
      = (zmodCastCard (splittingTopEquiv e.symm)).hom
          (inv C₂ c₂ hC₂ hγ₂ ⊤ x) := by
  classical
  -- Discrete topology to feed part (b) of the TFAE (the `IsIso` instances for `δ²`).
  let : TopologicalSpace G₁ := ⊥
  have : DiscreteTopology G₁ := ⟨rfl⟩
  let : TopologicalSpace G₂ := ⊥
  have : DiscreteTopology G₂ := ⟨rfl⟩
  set c₁ := splittingCocycleRelabel e C₂ c₂ C₁ φ with hc₁
  have hct₁ := splittingModule_cohomologicallyTrivial_of_isClassModule C₁ c₁ hC₁ hγ₁
  have hct₂ := splittingModule_cohomologicallyTrivial_of_isClassModule C₂ c₂ hC₂ hγ₂
  have hi₁ : IsIso (splitDeltaSq C₁ c₁ ⊤ 0) :=
    splitDeltaSq_isIso_of_cohomologicallyTrivial C₁ c₁ hct₁ 0 ⊤
  have hi₂ : IsIso (splitDeltaSq C₂ c₂ ⊤ 0) :=
    splitDeltaSq_isIso_of_cohomologicallyTrivial C₂ c₂ hct₂ 0 ⊤
  -- Abbreviations for the factors and relabels.
  set Zcast := zmodCastCard (splittingTopEquiv e.symm) with hZ
  set R2 := tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e) (resTopRelabel e φ.symm) 2
    with hR2
  set R2' := tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e) (resTopRelabel e φ.symm)
    (0 + 2) with hR2'
  set T0 := tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e)
    (resTopRelabel e (resTrivialRelabel e)) 0 with hT0
  set nq1 := TateCohomology.tateCohomologyIsoNormQuotient
    (Rep.res (⊤ : Subgroup G₁).subtype (Rep.trivial ℤ G₁ ℤ)) with hnq1
  set nq2 := TateCohomology.tateCohomologyIsoNormQuotient
    (Rep.res (⊤ : Subgroup G₂).subtype (Rep.trivial ℤ G₂ ℤ)) with hnq2
  set z1 : cokernel (tateH0Norm (Rep.res (⊤ : Subgroup G₁).subtype (Rep.trivial ℤ G₁ ℤ))) ≅
      ModuleCat.of ℤ (ZMod (Nat.card ↥(⊤ : Subgroup G₁))) :=
    TateCohomology.cokernelTateH0NormTrivialIsoZMod (↥(⊤ : Subgroup G₁)) with hz1
  set z2 : cokernel (tateH0Norm (Rep.res (⊤ : Subgroup G₂).subtype (Rep.trivial ℤ G₂ ℤ))) ≅
      ModuleCat.of ℤ (ZMod (Nat.card ↥(⊤ : Subgroup G₂))) :=
    TateCohomology.cokernelTateH0NormTrivialIsoZMod (↥(⊤ : Subgroup G₂)) with hz2
  set K := cokernelNormTransport (splittingTopEquiv e)
    (resTopRelabel e (resTrivialRelabel e)).symm with hK
  -- The two composite isos underlying `inv` at `⊤`.
  set e'₁ : tateCohomology (Rep.res (⊤ : Subgroup G₁).subtype C₁) 2 ≅
      ModuleCat.of ℤ (ZMod (Nat.card ↥(⊤ : Subgroup G₁))) :=
    eqToIso (by rw [zero_add]) ≪≫ (asIso (splitDeltaSq C₁ c₁ ⊤ 0)).symm ≪≫ nq1 ≪≫ z1
    with he'₁
  set e'₂ : tateCohomology (Rep.res (⊤ : Subgroup G₂).subtype C₂) 2 ≅
      ModuleCat.of ℤ (ZMod (Nat.card ↥(⊤ : Subgroup G₂))) :=
    eqToIso (by rw [zero_add]) ≪≫ (asIso (splitDeltaSq C₂ c₂ ⊤ 0)).symm ≪≫ nq2 ≪≫ z2
    with he'₂
  -- Factor squares.
  have hA : R2.hom ≫ eqToHom (show tateCohomology
        (Rep.res (⊤ : Subgroup G₁).subtype C₁) 2
      = tateCohomology (Rep.res (⊤ : Subgroup G₁).subtype C₁) (0 + 2) by rw [zero_add])
      = eqToHom (show tateCohomology
          (Rep.res (⊤ : Subgroup G₂).subtype C₂) 2
        = tateCohomology (Rep.res (⊤ : Subgroup G₂).subtype C₂) (0 + 2) by rw [zero_add])
        ≫ R2'.hom :=
    tateCohomologyIsoOfCompatiblePair_eqToHom_naturality e (resTopRelabel e φ.symm)
      (show (2 : ℤ) = 0 + 2 by rw [zero_add])
  have hB : T0.hom ≫ splitDeltaSq C₁ c₁ ⊤ 0 = splitDeltaSq C₂ c₂ ⊤ 0 ≫ R2'.hom :=
    splitDeltaSq_top_naturality e C₂ c₂ C₁ φ 0
  have hgi : (tateCohomologyGroupIso (splittingTopEquiv e)
        (resTopRelabel e (resTrivialRelabel e)).symm 0).hom = T0.inv := by
    rw [tateCohomologyGroupIso, Iso.symm_hom, Iso.symm_symm_eq, ← hT0]
  have hC : nq1.hom ≫ K = T0.inv ≫ nq2.hom := by
    rw [hK, tateCohomologyIsoNormQuotient_naturality_groupIso (splittingTopEquiv e)
      (resTopRelabel e (resTrivialRelabel e)).symm, hgi]
  have hD : z1.hom ≫ zmodCastCard (splittingTopEquiv e) = K ≫ z2.hom := by
    have h := cokernelTateH0NormTrivialIsoZMod_naturality (splittingTopEquiv e)
    rw [← cokernelNormTransport_trivial_recon e, ← hK] at h
    exact h
  -- Derived: the connecting square at `Ĥ⁰`.
  have hB' : R2'.hom ≫ CategoryTheory.inv (splitDeltaSq C₁ c₁ ⊤ 0)
      = CategoryTheory.inv (splitDeltaSq C₂ c₂ ⊤ 0) ≫ T0.hom := by
    rw [IsIso.comp_inv_eq, Category.assoc, eq_comm, IsIso.inv_comp_eq]
    exact hB
  -- The tail identity `(**)`.
  have hE : T0.hom ≫ nq1.hom ≫ K = nq2.hom := by
    rw [hC, Iso.hom_inv_id_assoc]
  have hKz : K ≫ z2.hom ≫ Zcast = z1.hom := by
    rw [← Category.assoc, ← hD, Category.assoc, hZ, zmodCastCard_roundtrip, Category.comp_id]
  have hstar : T0.hom ≫ nq1.hom ≫ z1.hom
      = nq2.hom ≫ z2.hom ≫ Zcast := by
    rw [← hE]
    simp only [Category.assoc]
    rw [hKz]
  -- Assemble the ModuleCat square.
  have hsq : R2.hom ≫ e'₁.hom = e'₂.hom ≫ Zcast := by
    rw [he'₁, he'₂]
    repeat rw [Iso.trans_hom]
    rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv, eqToIso.hom, eqToIso.hom]
    simp only [Category.assoc]
    rw [reassoc_of% hA, reassoc_of% hB', hstar]
  -- Conclude on the element `x`.
  have hL : inv C₁ c₁ hC₁ hγ₁ ⊤ (R2.hom.hom x) = e'₁.hom.hom (R2.hom.hom x) :=
    inv_eq_comp_apply C₁ c₁ hC₁ hγ₁ ⊤ _
  have hR : inv C₂ c₂ hC₂ hγ₂ ⊤ x = e'₂.hom.hom x := inv_eq_comp_apply C₂ c₂ hC₂ hγ₂ ⊤ x
  rw [hL, hR]
  have := congrArg (fun m => m.hom x) hsq
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this

end TateCohomology
