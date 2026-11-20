/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerHomTN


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

The construction is `homFixedRepIsoOfSubgroup` (`FiniteLayerHomTN.lean`), the
plain-`Subgroup` construction of which `homFixedRepIso` is itself an instance
(`U`-equivariance of a `U`-fixed `Hom(A,C)` forces its image into `C^U`, and the
trivial-`U`-action extension of a `Hom(A^U,C^U)` is `U`-fixed).

CONSTRAINTS.  Compile with `lake build`; no new axioms; `ClassFormations`-local
(no `CFT/Duality/` import).
-/

@[expose] public section

open CategoryTheory Rep
open Representation (invariants linHom)

namespace ClassFieldTheory

universe u

variable {k : Type} [CommRing k] {H : Type} [Group H]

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
-- `@[implicit_reducible]`: a transparent wrapper (an alias of `homFixedRepIsoOfSubgroup`).
@[implicit_reducible]
noncomputable def genuineHomFixedRepIso (A C : Rep k H) (U : Subgroup H) [U.Normal]
    (htriv : ∀ (u : U) (a : A), A.ρ (u : H) a = a) :
    Rep.quotientToInvariants ((Rep.ihom A).obj C) U ≅
      (Rep.ihom (Rep.quotientToInvariants A U)).obj (Rep.quotientToInvariants C U) :=
  homFixedRepIsoOfSubgroup A C U htriv

/-- **Underlying-vector action of `genuineHomFixedRepIso` (forward).**  On the
underlying `C^U` output, the interchange sends `x` (a `U`-fixed `Hom(A,C)`)
applied at `a : A^U` to `x.1 a.1` (identity on vectors, corestricted). -/
@[simp]
lemma genuineHomFixedRepIso_hom_hom_apply_coe (A C : Rep k H) (U : Subgroup H)
    [U.Normal] (htriv : ∀ (u : U) (a : A), A.ρ (u : H) a = a)
    (x : (Rep.quotientToInvariants ((Rep.ihom A).obj C) U).V)
    (a : (Rep.quotientToInvariants A U).V) :
    ((show (Rep.quotientToInvariants A U).V →ₗ[k] (Rep.quotientToInvariants C U).V from
        (genuineHomFixedRepIso A C U htriv).hom.hom x) a).val
      = (show A.V →ₗ[k] C.V from x.val) a.val := rfl

/-- **Underlying-vector action of `genuineHomFixedRepIso` (inverse).**  On the
underlying `Hom(A,C)` output, the inverse sends `φ` (a `Hom(A^U,C^U)`) to the map
`b ↦ (φ ⟨b, _⟩).1` (extend by the trivial `U`-fixing witness). -/
@[simp]
lemma genuineHomFixedRepIso_inv_hom_apply_coe (A C : Rep k H) (U : Subgroup H)
    [U.Normal] (htriv : ∀ (u : U) (a : A), A.ρ (u : H) a = a)
    (φ : ((Rep.ihom (Rep.quotientToInvariants A U)).obj (Rep.quotientToInvariants C U)).V)
    (b : A.V) :
    (show A.V →ₗ[k] C.V from ((genuineHomFixedRepIso A C U htriv).inv.hom φ).val) b
      = ((show (Rep.quotientToInvariants A U).V →ₗ[k] (Rep.quotientToInvariants C U).V from φ)
          (⟨b, fun s => htriv s b⟩ : (Rep.quotientToInvariants A U).V)).val := rfl

end ClassFieldTheory
