/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.IhomShortExact

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift

public import CFT.RepresentationTheory.Homological.TateCohomology.Induced

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateBase

public import CFT.RepresentationTheory.Homological.ContCohomology.TateDeltaDeflationNegOne


/-!
# Contravariant `ihom` dimension-shift SES for the genuine deflated slot, and the
genuine-deflation ↔ `tateδ` commutation across it

This module builds the **first-slot (genuine, contravariant internal-hom)
dimension-shift infrastructure** consumed by the genuine deflation–cup diagonal
step (`class-formations-…-1-3-1-2`).

## Deliverable (1): the contravariant `ihom` dimension-shift short exact sequence

For a finite group `G` and `G`-modules `B`, `D`, applying the contravariant
internal-hom `Hom(-, D)` to the dimension-shift SES
`0 → B → Ind_G(B) → B₁ → 0` (`shiftUpShortComplex`, `k`-split by evaluation at
`1`) yields the reversed short exact sequence

  `0 → Hom(B₁, D) → Hom(Ind_G(B), D) → Hom(B, D) → 0`   (`ihomShiftUpSES`).

Its **middle term `Hom(Ind_G(B), D)` is Tate-acyclic**: for finite `G` the
internal-hom out of an induced module is again induced
(`TateCohomology.isInduced_ihom_ind_left`), hence has vanishing Tate cohomology in
every degree (`TateCohomology.isZero_tateCohomology_of_isInduced`).  Consequently the
associated Tate connecting map `tateδ` is an isomorphism in every degree
(`isIso_tateδ_of_acyclic_middle`).  This is the contravariant/first-slot analogue
of `shiftUpShortComplex_shortExact` + `isZero_tateCohomology_ind_full`.

Note.  The dimension shift **must** be taken over the ambient group `G = Γ'`
directly (i.e. `Ind = Ind_{Γ'}`), not by pulling back an induced module along a
surjection `π : Γ' ↠ Γ`.  The inflation `Rep.res π (Ind_Γ B)` of an induced
`Γ`-module is **not** `Γ'`-induced (the kernel `π.ker` acts trivially on the
`Map(Γ, ·)` index), so its Tate cohomology over `Γ'` does not vanish; the
middle-term acyclicity that powers the dimension shift is only available for the
honest `Γ'`-induced module `Ind_{Γ'}(res π A)`.

## Deliverable (2): genuine deflation ↔ `tateδ` commutation across the SES

For a normal subgroup `N ⊴ Γ'` and a genuine short exact sequence `S` of
`Γ'`-modules (e.g. `ihomShiftUpSES (res π A) D`) that stays short exact on
`N`-invariants, the raw quotient deflation `ContinuousCohomology.deflation · N`
commutes with `tateδ` (`ContinuousCohomology.tateδ_comp_deflation`, applied
directly to `S`).  Transported back to the base group `Γ` along a compatible pair
`(e, φ)` — exactly the transport in `finiteHeartHomDeflationGenuine` — this gives
`genuineDeflationTransport_tateδ_naturality`, the genuine (non-inflated)
analogue of `deflationTransport_tateδ_naturality`
(`CFT/ClassFormations/FiniteHeartADeflationDelta.lean`).  The coefficient is kept
GENUINE (no `Rep.res π` specialization): the base-side SES `T` over `Γ` and the
component compatible-coefficient isos `φ₁, φ₂, φ₃` are carried as data, exactly as
the compatible-pair δ-naturality `tateCohomologyIsoOfCompatiblePair_δ_naturality`
requires.

We do **not** introduce a res/cor square or a deflation↔corestriction bridge
(refuted upstream); the deflation ↔ `tateδ` commutation is reduced to the
profinite-cohomology deflation δ-naturality `tateδ_comp_deflation`.

This is `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-5-1-3-1-2-2`.

Source anchors: `blueprint.tex eq:finrec-infl-cup`, `rem:finrec-inflation-lean`,
`foundations:dim-shift`, `cup:tate` (Prop. 2.13)(iii),
`foundations:ind-acyclic` (Prop. 1.10)(iii), `profinite-cohom:tate-les`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TateCohomology ContinuousCohomology

namespace ClassFieldTheory

universe u

-- Route P (p15-finite-refactor-8-1): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via `Fintype.ofFinite`. A named `local instance` is `instanceReducible`, so it unfolds
-- at `.implicit` transparency and the statements below stay defeq-interchangeable with the
-- `Fintype.ofFinite _` spelling used by the neighbouring modules.
noncomputable local instance instFintypeOfFiniteIhomDimShiftDeflationDelta (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

section IhomDimShiftSES

variable {G : Type} [Group G] [Finite G]

/-- **The contravariant `ihom` dimension-shift short complex.**  Applying
`Hom(-, D)` to the dimension-shift SES `0 → B → Ind_G(B) → B₁ → 0` gives the
reversed complex `Hom(B₁, D) → Hom(Ind_G(B), D) → Hom(B, D)`. -/
-- blueprint.tex foundations:dim-shift; foundations:ind-acyclic (Prop. 1.10)(iii)
@[implicit_reducible]
noncomputable def ihomShiftUpSES (B D : Rep ℤ G) : ShortComplex (Rep ℤ G) :=
  TateCohomology.ihomShortComplex (TateCohomology.shiftUpShortComplex B) D

omit [Finite G] in
@[simp] lemma ihomShiftUpSES_X₁ (B D : Rep ℤ G) :
    (ihomShiftUpSES B D).X₁ = (Rep.ihom (TateCohomology.shiftUp B)).obj D := rfl

omit [Finite G] in
@[simp] lemma ihomShiftUpSES_X₂ (B D : Rep ℤ G) :
    (ihomShiftUpSES B D).X₂ = (Rep.ihom (TateCohomology.ind B)).obj D := rfl

omit [Finite G] in
@[simp] lemma ihomShiftUpSES_X₃ (B D : Rep ℤ G) :
    (ihomShiftUpSES B D).X₃ = (Rep.ihom B).obj D := rfl

/-- **`k`-linear retraction of the inclusion of constants** `shiftUpHom B : B ↪ Ind_G(B)`
given by evaluation at `1 : G`.  Stated generically in `k` and produced by reusing the
generic conclusion type (as in `exists_retraction_of_shortExact`) so that the later
`k := ℤ` instantiation lands on a single coherent `ℤ`-module structure, avoiding the
`AddCommGroup.toIntModule` ↔ `hV2` diamond on the coerced carrier. -/
-- blueprint.tex foundations:dim-shift (evaluation-at-1 retraction)
theorem exists_shiftUpHom_retraction {k : Type} [CommRing k] {H : Type} [Group H]
    [Finite H] (B : Rep k H) :
    ∃ r : (TateCohomology.shiftUpShortComplex B).X₂.V →ₗ[k]
        (TateCohomology.shiftUpShortComplex B).X₁.V,
      r ∘ₗ (TateCohomology.shiftUpShortComplex B).f.hom.toLinearMap = LinearMap.id := by
  refine ⟨{ toFun := fun x => x (1 : H)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }, ?_⟩
  apply LinearMap.ext; intro b
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  exact TateCohomology.shiftUpHom_hom_apply B b (1 : H)

/-- **Short-exactness of the contravariant `ihom` dimension-shift SES.**  The
dimension-shift SES `0 → B → Ind_G(B) → B₁ → 0` is `ℤ`-split by evaluation at
`1 : G` (a `ℤ`-linear retraction of the inclusion of constants `shiftUpHom B`),
so `Hom(-, D)` sends it to a short exact sequence (`ihomShortComplex_shortExact`). -/
-- blueprint.tex foundations:dim-shift; triviality:p-elementary (Step 2)
theorem ihomShiftUpSES_shortExact (B D : Rep ℤ G) :
    (ihomShiftUpSES B D).ShortExact :=
  let ⟨r, hr⟩ := exists_shiftUpHom_retraction B
  TateCohomology.ihomShortComplex_shortExact
    (TateCohomology.shiftUpShortComplex_shortExact B) D r hr

/-- **Tate-acyclicity of the middle term** `Hom(Ind_G(B), D)` of the contravariant
`ihom` dimension-shift SES.  For finite `G` the internal-hom out of an induced
module is again induced (`isInduced_ihom_ind_left`), hence Tate-acyclic. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10)(iii)
theorem isZero_tateCohomology_ihomShiftUpSES_X₂ (B D : Rep ℤ G) (n : ℤ) :
    IsZero (tateCohomology (ihomShiftUpSES B D).X₂ n) :=
  TateCohomology.isZero_tateCohomology_of_isInduced
    (TateCohomology.isInduced_ihom_ind_left B D) n

/-- **Dimension-shift isomorphism (deliverable (1)).**  Because the middle term of
`ihomShiftUpSES B D` is Tate-acyclic, its Tate connecting map `tateδ` is an
isomorphism in every degree.  This is the contravariant/first-slot analogue of the
covariant dimension-shift iso used in `DeflationCupProjection`. -/
-- blueprint.tex foundations:dim-shift; cup:tate (Prop. 2.13)(iii)
theorem isIso_tateδ_ihomShiftUpSES (B D : Rep ℤ G) (q : ℤ) :
    IsIso (TateCohomology.δ (ihomShiftUpSES_shortExact B D) q) :=
  groupCohomology.isIso_tateδ_of_acyclic_middle (ihomShiftUpSES_shortExact B D)
    (isZero_tateCohomology_ihomShiftUpSES_X₂ B D) q

/-- Bundled dimension-shift iso `Ĥᵍ(Hom(B, D)) ≅ Ĥᵍ⁺¹(Hom(B₁, D))`. -/
-- blueprint.tex foundations:dim-shift; cup:tate (Prop. 2.13)(iii)
@[implicit_reducible]
noncomputable def ihomShiftUpSESδIso (B D : Rep ℤ G) (q : ℤ) :
    tateCohomology (ihomShiftUpSES B D).X₃ q ≅
      tateCohomology (ihomShiftUpSES B D).X₁ (q + 1) :=
  groupCohomology.tateδIsoOfAcyclicMiddle (ihomShiftUpSES_shortExact B D)
    (isZero_tateCohomology_ihomShiftUpSES_X₂ B D) q

end IhomDimShiftSES

section GenuineDeflationDelta

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]

/-- **Raw genuine-deflation ↔ `tateδ` commutation (deliverable (2), untransported).**
For a normal subgroup `N ⊴ Γ'` and a genuine short exact sequence `S` of
`Γ'`-modules that stays short exact on `N`-invariants, the raw quotient deflation
`ContinuousCohomology.deflation · N` commutes with the Tate connecting map `tateδ`
in every degree `m ≤ -1`.  This is `ContinuousCohomology.tateδ_comp_deflation`
specialised to the genuine SES `S` — no `Rep.res π` specialisation. -/
-- blueprint.tex profinite-cohom:tate-les (δ vs deflation)
theorem genuineDeflation_tateδ_naturality {N : Subgroup Γ'} [N.Normal] [Finite N]
    {S : ShortComplex (Rep ℤ Γ')} (hS : S.ShortExact)
    (hSfix : (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) N)).ShortExact)
    (m : ℤ) (hm : m ≤ -1) :
    TateCohomology.δ hS m ≫ ContinuousCohomology.deflation S.X₁ N (m + 1) (by omega)
      = ContinuousCohomology.deflation S.X₃ N m (by omega) ≫ TateCohomology.δ hSfix m :=
  ContinuousCohomology.tateδ_comp_deflation hS N hSfix m hm

-- Declared upstream seam: `tateδ hSfix` lives on `(S.map (quotientToInvariantsFunctor N)).Xᵢ`, the
-- compatible-pair isos on `Sᵢ.quotientToInvariants N`; matching them unfolds Mathlib's
-- `Rep.quotientToInvariantsFunctor` (dashboard/annotations.json).
-- `Rep.quotientToInvariantsFunctor` is `@[implicit_reducible]` upstream (Mathlib v4.36); seal
-- retired.
/-- **Transported genuine-deflation ↔ `tateδ` commutation (deliverable (2)).**  The
genuine analogue of `deflationTransport_tateδ_naturality`
(`CFT/ClassFormations/FiniteHeartADeflationDelta.lean`), keeping the coefficient
GENUINE.  For:

* a group isomorphism `e : (Γ' ⧸ N) ≃* Γ` (e.g. `kerQuotEquiv π hπ`);
* a genuine short exact sequence `S` of `Γ'`-modules (e.g. `ihomShiftUpSES
  (res π A) D`), short exact on `N`-invariants (`hSfix`);
* a base-side short exact sequence `T` of `Γ`-modules (e.g. the `Hom(-, C)`
  dimension-shift SES over `Γ`), and component compatible-coefficient isos
  `φⱼ : Rep.res e (T.Xⱼ) ≅ Rep.quotientToInvariants (S.Xⱼ) N` intertwining the maps of `T` and
  `S` on `N`-invariants (`h₁₂`, `h₂₃`);

and every degree `m ≤ -1`, the genuine deflation
`deflation (S.Xⱼ) N · ≫ (tateCohomologyIsoOfCompatiblePair e φⱼ ·).inv`
(the shape of `finiteHeartHomDeflationGenuine`) commutes with `tateδ`:

    (defl S.X₃ ≫ φ₃.inv) ≫ tateδ_T = tateδ_S ≫ (defl S.X₁ ≫ φ₁.inv).

Assembled from the deflation leg `tateδ_comp_deflation` and the compatible-pair
transport leg `tateCohomologyIsoOfCompatiblePair_δ_naturality`. -/
-- blueprint.tex tn:nakayama-tate (dual form); profinite-cohom:tate-les; eq:finrec-infl-cup
theorem genuineDeflationTransport_tateδ_naturality
    {N : Subgroup Γ'} [N.Normal] [Finite N] (e : (Γ' ⧸ N) ≃* Γ)
    {S : ShortComplex (Rep ℤ Γ')} {T : ShortComplex (Rep ℤ Γ)}
    (hS : S.ShortExact)
    (hSfix : (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) N)).ShortExact)
    (hT : T.ShortExact)
    (φ₁ : Rep.res e.toMonoidHom T.X₁ ≅ Rep.quotientToInvariants S.X₁ N)
    (φ₂ : Rep.res e.toMonoidHom T.X₂ ≅ Rep.quotientToInvariants S.X₂ N)
    (φ₃ : Rep.res e.toMonoidHom T.X₃ ≅ Rep.quotientToInvariants S.X₃ N)
    (h₁₂ : (Rep.resFunctor e.toMonoidHom).map T.f ≫ φ₂.hom
      = φ₁.hom ≫ (Rep.quotientToInvariantsFunctor (k := ℤ) N).map S.f)
    (h₂₃ : (Rep.resFunctor e.toMonoidHom).map T.g ≫ φ₃.hom
      = φ₂.hom ≫ (Rep.quotientToInvariantsFunctor (k := ℤ) N).map S.g)
    (m : ℤ) (hm : m ≤ -1) :
    (ContinuousCohomology.deflation S.X₃ N m (by omega)
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ₃ m).inv)
        ≫ TateCohomology.δ hT m
      = TateCohomology.δ hS m ≫
        (ContinuousCohomology.deflation S.X₁ N (m + 1) (by omega)
          ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ₁ (m + 1)).inv) := by
  -- Deflation leg over `Γ'` (normal subgroup `N`).
  have hdefl :
      TateCohomology.δ hS m ≫ ContinuousCohomology.deflation S.X₁ N (m + 1) (by omega)
        = ContinuousCohomology.deflation S.X₃ N m (by omega) ≫ TateCohomology.δ hSfix m :=
    ContinuousCohomology.tateδ_comp_deflation hS N hSfix m hm
  -- Transport leg: compatible-pair δ-naturality of `(e, φ)`.
  have key : (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ₃ m).hom
        ≫ TateCohomology.δ hSfix m
      = TateCohomology.δ hT m
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ₁ (m + 1)).hom :=
    TateCohomology.tateCohomologyIsoOfCompatiblePair_δ_naturality e hSfix hT
      φ₁ φ₂ φ₃ h₁₂ h₂₃ m
  -- Rearrange the transport leg into inverse form.
  have htrans' :
      (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ₃ m).inv ≫ TateCohomology.δ hT m
        = TateCohomology.δ hSfix m
          ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ₁ (m + 1)).inv :=
    calc (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ₃ m).inv ≫ TateCohomology.δ hT m
        = (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ₃ m).inv
            ≫ (TateCohomology.δ hT m
                ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ₁ (m + 1)).hom)
            ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ₁ (m + 1)).inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ₃ m).inv
            ≫ ((TateCohomology.tateCohomologyIsoOfCompatiblePair e φ₃ m).hom
                ≫ TateCohomology.δ hSfix m)
            ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ₁ (m + 1)).inv := by
          rw [← key]
      _ = TateCohomology.δ hSfix m
            ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ₁ (m + 1)).inv := by
          simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  -- Assemble.
  rw [Category.assoc, htrans', ← Category.assoc, ← hdefl, Category.assoc]

end GenuineDeflationDelta

end ClassFieldTheory
