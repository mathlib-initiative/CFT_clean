/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.FiniteLayerHomTN

/-!
# Plain-normal-subgroup Hom / fixed-points interchange (`genuineHomFixedRepIso`)

Prerequisite for the GENUINE coefficient descent `φ`
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-6-1`, Deliverable 2, and the
`-3-3-5` primitive).  The landed `homFixedRepIso`
(`FiniteLayerHomTN.lean`) provides the trivial-`U`-action Hom/fixed-points
identification `Hom(A,C)^U ≅ Hom(A^U, C^U)` but is stated for `U :
OpenNormalSubgroup G` of a *profinite* `G`.  The genuine descent `φ` needs the
same identification at `U = (kerQuotEquiv q̄ hq̄).ker`, a **plain normal
subgroup** of the *finite* residual quotient `Q_V` (which carries no
`OpenNormalSubgroup` structure).  This module states the identical iso for an
arbitrary group `G` and a plain normal subgroup `U`:

  `Rep.quotientToInvariants (ihom(A) C) U ≅`
    `ihom(Rep.quotientToInvariants A U, Rep.quotientToInvariants C U)`
  (when `U` acts trivially on `A`).

This is exactly the reconciliation `Rep.quotientToInvariants (ihom(res π A) D) K ≅ ihom(A,
Rep.quotientToInvariants D K)` named in the `-3-3-5` genuine-primitive module doc
(`FiniteNakayamaTatePontryaginNatDeflGenuine.lean`, "the `ihom`/fixed-points
reconciliation") as one of the two pieces `φ` is assembled from — the A-slot
being inflated through `q̄`, `ker q̄` acts trivially on `res q̄ A^W`, so `htriv`
holds.

The construction and proof are the plain-`Subgroup` transcription of
`homFixedRepIso`; the mathematics is identical (`U`-equivariance of a `U`-fixed
`Hom(A,C)` forces its image into `C^U`, and the trivial-`U`-action extension of a
`Hom(A^U,C^U)` is `U`-fixed).

CONSTRAINTS.  Compile with `lake build`; no new axioms; `ClassFormations`-local
(no `CFT/Duality/` import).
-/

open CategoryTheory Rep
open Representation (invariants linHom)

namespace CFT.ClassFormations

universe u

variable {k : Type} [CommRing k] {H : Type} [Group H]

-- BUMP (bump-final-green-16): `rw [LinearMap.comp_apply] at hxa` no longer fires on elements of
-- the `↑((Rep.ihom A).obj C)` carrier (BUMP.md A.1 `ihom` row, translation 5).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Plain-normal-subgroup Hom / fixed-points interchange.**  For any group `H`,
a normal subgroup `U ⊴ H` acting *trivially* on `A` (`htriv`), the `U`-fixed
internal hom `Hom(A,C)^U` is identified, as a `Rep k (H ⧸ U)`, with the internal
hom of the fixed layers `Hom(A^U, C^U)`:

  `Rep.quotientToInvariants (ihom(A) C) U ≅`
    `ihom(Rep.quotientToInvariants A U, Rep.quotientToInvariants C U)`.

The plain-`Subgroup` transcription of `homFixedRepIso` (which is stated only for
`U : OpenNormalSubgroup` of a profinite group); needed at `U = (kerQuotEquiv
q̄).ker` (a plain normal subgroup of the finite residual quotient) for the genuine
coefficient descent `φ`. -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form; coefficient identification at a
-- trivial-action normal subgroup) + cf:nakayama-tate-profinite (dual form) — φ interchange
noncomputable def genuineHomFixedRepIso (A C : Rep k H) (U : Subgroup H) [U.Normal]
    (htriv : ∀ (u : U) (a : A), A.ρ (u : H) a = a) :
    Rep.quotientToInvariants ((Rep.ihom A).obj C) U ≅
      (Rep.ihom (Rep.quotientToInvariants A U)).obj (Rep.quotientToInvariants C U) := by
  refine Rep.mkIso (Representation.Equiv.mk ?_ ?_)
  · -- underlying `k`-linear equivalence `Hom(A,C)^U ≃ₗ Hom(A^U, C^U)`
    exact
      { toFun := fun x =>
          LinearMap.codRestrict (invariants (C.ρ.comp U.subtype))
            (x.1 ∘ₗ (invariants (A.ρ.comp U.subtype)).subtype)
            (fun a s => by
              have ha : A.ρ ((s : H))⁻¹ a.1 = a.1 :=
                a.2 ⟨(s : H)⁻¹, U.inv_mem s.2⟩
              have hxlin :
                  C.ρ (s : H) ∘ₗ (x.1 : ↑A.V →ₗ[k] ↑C.V) ∘ₗ A.ρ ((s : H))⁻¹ =
                    (x.1 : ↑A.V →ₗ[k] ↑C.V) := x.2 s
              have hxa := LinearMap.congr_fun hxlin a.1
              rw [LinearMap.comp_apply, LinearMap.comp_apply, ha] at hxa
              exact hxa)
        map_add' := fun x y => by ext a; rfl
        map_smul' := fun c x => by ext a; rfl
        invFun := fun φ =>
          ⟨(invariants (C.ρ.comp U.subtype)).subtype ∘ₗ φ ∘ₗ
              LinearMap.id.codRestrict (invariants (A.ρ.comp U.subtype))
                (fun a s => htriv s a),
            fun s => by
              set F := (invariants (C.ρ.comp U.subtype)).subtype ∘ₗ φ ∘ₗ
                LinearMap.id.codRestrict (invariants (A.ρ.comp U.subtype))
                  (fun a s => htriv s a) with hF
              refine LinearMap.ext fun a => ?_
              have ha : A.ρ ((s : H))⁻¹ a = a :=
                htriv ⟨(s : H)⁻¹, U.inv_mem s.2⟩ a
              change C.ρ (s : H) (F (A.ρ ((s : H))⁻¹ a)) = F a
              rw [ha]
              exact (φ (LinearMap.id.codRestrict
                (invariants (A.ρ.comp U.subtype))
                (fun a s => htriv s a) a)).2 s⟩
        left_inv := fun x => Subtype.ext (LinearMap.ext fun a => rfl)
        right_inv := fun φ => LinearMap.ext fun a => rfl }
  · -- `H ⧸ U`-equivariance of the identification
    intro g
    refine QuotientGroup.induction_on g fun a => ?_
    refine LinearMap.ext fun x => LinearMap.ext fun b => ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Representation.linHom_apply, Representation.ofQuotient_coe_apply,
      Representation.subrepresentation_apply, LinearMap.coe_restrict_apply,
      ← QuotientGroup.mk_inv]
    rfl

/-- **Underlying-vector action of `genuineHomFixedRepIso` (forward).**  On the
underlying `C^U` output, the interchange sends `x` (a `U`-fixed `Hom(A,C)`)
applied at `a : A^U` to `x.1 a.1` (identity on vectors, corestricted). -/
@[simp]
lemma genuineHomFixedRepIso_hom_hom_apply_coe (A C : Rep k H) (U : Subgroup H)
    [U.Normal] (htriv : ∀ (u : U) (a : A), A.ρ (u : H) a = a)
    (x : (Rep.quotientToInvariants ((Rep.ihom A).obj C) U).V)
    (a : (Rep.quotientToInvariants A U).V) :
    ((show (Rep.quotientToInvariants A U).V →ₗ[k] (Rep.quotientToInvariants C U).V from
        (genuineHomFixedRepIso A C U htriv).hom.hom x) a).1
      = (show A.V →ₗ[k] C.V from x.1) a.1 := rfl

/-- **Underlying-vector action of `genuineHomFixedRepIso` (inverse).**  On the
underlying `Hom(A,C)` output, the inverse sends `φ` (a `Hom(A^U,C^U)`) to the map
`b ↦ (φ ⟨b, _⟩).1` (extend by the trivial `U`-fixing witness). -/
@[simp]
lemma genuineHomFixedRepIso_inv_hom_apply_coe (A C : Rep k H) (U : Subgroup H)
    [U.Normal] (htriv : ∀ (u : U) (a : A), A.ρ (u : H) a = a)
    (φ : ((Rep.ihom (Rep.quotientToInvariants A U)).obj (Rep.quotientToInvariants C U)).V)
    (b : A.V) :
    (show A.V →ₗ[k] C.V from ((genuineHomFixedRepIso A C U htriv).inv.hom φ).1) b
      = ((show (Rep.quotientToInvariants A U).V →ₗ[k] (Rep.quotientToInvariants C U).V from φ)
          (⟨b, fun s => htriv s b⟩ : (Rep.quotientToInvariants A U).V)).1 := rfl

end CFT.ClassFormations
