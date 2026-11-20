/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerHomTN

public import CFT.RepresentationTheory.Homological.ContCohomology.DeflationCompatiblePair

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerShortExact


/-!
# Nonpos Hom-side MID deflation-coefficient reconciliation (`D_L ↔ D_R`)
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-1-1-1-2-1`)

This is the MID clause of the STEP-B reduction for
`ClassFieldTheory.cofinalNonposHomSideLayerResidualPrimalMatch`
(`CofinalLayerHomTNNonposResidualPrimalMatch.lean`).

## The two central deflations

After STEP A of the parent primal match, its STEP-B goal contains two **same-group**
(`G/W`), **same-layer** (`S = quotOfQuot W V ⊆ G/W`) Tate deflations differing only
in their coefficient `Rep (G/W)`:

* `D_L = deflation (Rep.quotientToInvariants ((Rep.ihom A).obj C) W) (quotOfQuot W V) i hi`
  (coefficient the *global* internal hom `Hom(A,C)` fixed at `W`);
* `D_R = deflation ((Rep.ihom (Rep.quotientToInvariants A W)).obj`
  `(Rep.quotientToInvariants C W)) (quotOfQuot W V) i hi`
  (coefficient the internal hom of the two fixed reps `A^W`, `C^W`).

The reconciling coefficient iso is the trivial-action identification
`ψ = homFixedRepIso A C W htrivW : Hom(A,C)^W ≅ Hom(A^W, C^W)` (`FiniteLayerHomTN.lean`),
where `htrivW` says `W` acts trivially on `A` — it does, because `W ≤ V`
(`hVW`) and `A` is `V`-fixed (`hfixA`), so `hfixA.mono hVW`.

## Deliverables

* `nonposHomMidCollapseCoeffIso` — the compatible coefficient iso
  `Rep.res (MulEquiv.refl (G/W)) (Rep.quotientToInvariants (ihom A C) W) ≅ (ihom (A^W)).obj (C^W)`,
  namely `ψ` read through the definitional identity `Rep.res (MulEquiv.refl _) X = X`
  (`Ce_id`'s coefficient);
* `nonposHomMidQuotEquiv` — the identity quotient relabel
  `((G/W) ⧸ S) ≃* ((G/W) ⧸ S)` (`= MulEquiv.refl _`, `S = quotOfQuot W V`);
* `nonposHomMidLayerCompatIso` — the induced `φQ` on the `S`-fixed layer,
  `(quotientToInvariantsFunctor S).mapIso ψ` (`CeQ_id`'s coefficient);
* `nonposHomMidDeflationRecon` — the reconciliation
    `D_L = Ce_id.hom ≫ D_R ≫ CeQ_id.inv`,
  where
    `Ce_id  = tateCohomologyIsoOfCompatiblePair (MulEquiv.refl _) nonposHomMidCollapseCoeffIso i`,
    `CeQ_id = tateCohomologyIsoOfCompatiblePair nonposHomMidQuotEquiv nonposHomMidLayerCompatIso i`,
  proved from `deflation_compatiblePair_naturality_general` at
  `e = MulEquiv.refl (G/W)`, `S = S' = quotOfQuot W V`, `hS = rfl`, plus
  `Iso.hom_inv_id`/`Category.assoc` (mirroring STEP A of the parent).

This is genuine (non-`rfl`) lossy content: it discharges the deflation-transport
relabel between the two coefficients `Hom(A,C)^W` and `Hom(A^W, C^W)` at the layer
`S = quotOfQuot W V` over `G/W`.

CONSTRAINTS.  `ClassFormations`-local (no `CFT/Duality/` import); compiles with
`lake build`; no new axioms; watch the elaboration budget (ELABORATION.md).
-/

@[expose] public section

open CategoryTheory Rep ContinuousCohomology

namespace ClassFieldTheory

universe u

/-- **Underlying-vector action of `(quotientToInvariantsFunctor S).mapIso psi`.**
The `S`-invariants functor's `mapIso` acts on an invariants vector by applying the
underlying map of `psi` to the underlying vector (`.1`).  Reusable characterization
for the MID/residual layer coefficient isos. -/
lemma quotientToInvariantsFunctor_mapIso_hom_hom_apply {k : Type} [CommRing k]
    {H : Type} [Group H] (S : Subgroup H) [S.Normal] {X Y : Rep k H} (psi : X ≅ Y)
    (y : ((Rep.quotientToInvariantsFunctor (k := k) S).obj X).V) :
    (((Rep.quotientToInvariantsFunctor (k := k) S).mapIso psi).hom.hom y).val
      = psi.hom.hom y.val := rfl

/-- Inverse-leg analogue of `quotientToInvariantsFunctor_mapIso_hom_hom_apply`. -/
lemma quotientToInvariantsFunctor_mapIso_inv_hom_apply {k : Type} [CommRing k]
    {H : Type} [Group H] (S : Subgroup H) [S.Normal] {X Y : Rep k H} (psi : X ≅ Y)
    (y : ((Rep.quotientToInvariantsFunctor (k := k) S).obj Y).V) :
    (((Rep.quotientToInvariantsFunctor (k := k) S).mapIso psi).inv.hom y).val
      = psi.inv.hom y.val := rfl

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- Pin the coefficient reps to universe `0` (`G : Type`), matching the parent
-- primal-match module (ELABORATION.md technique 6).
variable (A C : Rep.{0, 0, 0} ℤ G)

/-- **MID collapse coefficient iso** (`Ce_id`'s coefficient `φ`).  The trivial-action
identification `ψ = homFixedRepIso A C W htrivW : Hom(A,C)^W ≅ Hom(A^W, C^W)`, read as
the `φ`-argument `Rep.res (MulEquiv.refl (G/W)) A_coef ≅ B_coef` of the general
deflation transport lemma at `e = MulEquiv.refl (G/W)` (using the definitional
identity `Rep.res (MulEquiv.refl _) X = X`).  `htrivW` = `W` acts trivially on `A`
(`hfixA.mono hVW`, since `W ≤ V` and `A` is `V`-fixed). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); tn:nakayama-tate (dual form)
-- nonpos Hom-side MID collapse coeff iso (D_L ↔ D_R)
noncomputable def nonposHomMidCollapseCoeffIso (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    letI : (W : Subgroup G).Normal := W.isNormal'
    Rep.res (MulEquiv.refl (G ⧸ (W : Subgroup G))).toMonoidHom
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (W : Subgroup G)) ≅
      (Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
        (Rep.quotientToInvariants C (W : Subgroup G)) :=
  letI : (W : Subgroup G).Normal := W.isNormal'
  homFixedRepIso A C W (fun u a => (hfixA.mono hVW) a (u : G) u.property)

set_option linter.unusedVariables false in
/-- **MID quotient relabel** (`eQ`).  The identity relabel of the layer quotient
`((G/W) ⧸ S) ≃* ((G/W) ⧸ S)` with `S = quotOfQuot W V`; both `D_L` and `D_R`
already live over `G/W` at the same layer `S`, so the relabel is the identity. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — nonpos Hom-side MID quotient relabel
noncomputable def nonposHomMidQuotEquiv (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    ((G ⧸ (W : Subgroup G)) ⧸
        TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G)) ≃*
      ((G ⧸ (W : Subgroup G)) ⧸
        TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G)) :=
  MulEquiv.refl _

-- Transparent wrapper (`MulEquiv.refl _`): consumers' proofs read through it.
attribute [implicit_reducible] nonposHomMidQuotEquiv

/-- **MID residual layer coefficient iso** (`CeQ_id`'s coefficient `φQ`).  The
identity-relabel `φQ` on the `S`-fixed layer (`S = quotOfQuot W V`): the image of
`ψ = nonposHomMidCollapseCoeffIso` under the `S`-invariants functor
`quotientToInvariantsFunctor S`, read through `Rep.res (MulEquiv.refl _) X = X`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — nonpos Hom-side MID layer coeff iso
noncomputable def nonposHomMidLayerCompatIso (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    Rep.res (nonposHomMidQuotEquiv V W hVW).toMonoidHom
        (Rep.quotientToInvariants (Rep.quotientToInvariants ((Rep.ihom A).obj C) (W : Subgroup G))
          (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))) ≅
      Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
          (Rep.quotientToInvariants C (W : Subgroup G)))
        (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G)) :=
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  (Rep.quotientToInvariantsFunctor (k := ℤ)
      (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))).mapIso
    (nonposHomMidCollapseCoeffIso A C V W hVW hfixA)

-- Transparent wrapper (`(quotientToInvariantsFunctor S).mapIso ψ`): consumers read through it.
attribute [implicit_reducible] nonposHomMidLayerCompatIso

omit [TotallyDisconnectedSpace G] in
/-- **MID deflation-coefficient reconciliation** (`D_L = Ce_id.hom ≫ D_R ≫ CeQ_id.inv`).

The two central deflations of the parent STEP-B goal are reconciled by the
identity-relabel compatible pair `(Ce_id, CeQ_id)` whose coefficient iso is
`ψ = homFixedRepIso A C W htrivW`:

    deflation (Rep.quotientToInvariants ((Rep.ihom A).obj C) W) (quotOfQuot W V) i hi         -- D_L
      = Ce_id.hom
          ≫ deflation ((Rep.ihom (Rep.quotientToInvariants A W)).obj
              (Rep.quotientToInvariants C W)) (quotOfQuot W V) i hi  -- D_R
          ≫ CeQ_id.inv,

with
  `Ce_id  = tateCohomologyIsoOfCompatiblePair (MulEquiv.refl _) nonposHomMidCollapseCoeffIso i`,
  `CeQ_id = tateCohomologyIsoOfCompatiblePair nonposHomMidQuotEquiv nonposHomMidLayerCompatIso i`.

Proved from `deflation_compatiblePair_naturality_general` at
`e = MulEquiv.refl (G/W)`, coefficients `A = Rep.quotientToInvariants (ihom A C) W`,
`B = (ihom (A^W)).obj (C^W)`, `S = S' = quotOfQuot W V`, `hS = rfl`,
`hcompatG = rfl`, `hcompatφ = rfl` (the identity relabel and `ψ` on underlying
vectors), yielding `D_L ≫ CeQ_id.hom = Ce_id.hom ≫ D_R`; the stated form follows by
`Iso.hom_inv_id`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); tn:nakayama-tate (dual form)
-- nonpos Hom-side MID deflation-coefficient reconciliation (D_L ↔ D_R)
theorem nonposHomMidDeflationRecon (i : ℤ) (hi : i ≤ 0)
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    ContinuousCohomology.deflation (Rep.quotientToInvariants ((Rep.ihom A).obj C) (W : Subgroup G))
        (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G)) i hi
      = (TateCohomology.tateCohomologyIsoOfCompatiblePair (MulEquiv.refl _)
            (nonposHomMidCollapseCoeffIso A C V W hVW hfixA) i).hom
        ≫ ContinuousCohomology.deflation
            ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
              (Rep.quotientToInvariants C (W : Subgroup G)))
            (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G)) i hi
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (nonposHomMidQuotEquiv V W hVW)
            (nonposHomMidLayerCompatIso A C V W hVW hfixA) i).inv := by
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  -- The general deflation transport at the identity relabel `e = MulEquiv.refl (G/W)`,
  -- `A = Rep.quotientToInvariants (ihom A C) W`, `B = (ihom (A^W)).obj (C^W)`,
  -- `S = S' = quotOfQuot W V`.
  have hgen := deflation_compatiblePair_naturality_general
    (MulEquiv.refl (G ⧸ (W : Subgroup G)))
    (Rep.quotientToInvariants ((Rep.ihom A).obj C) (W : Subgroup G))
    ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
      (Rep.quotientToInvariants C (W : Subgroup G)))
    (nonposHomMidCollapseCoeffIso A C V W hVW hfixA)
    (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))
    (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))
    (by ext g; rfl)
    (nonposHomMidQuotEquiv V W hVW)
    (nonposHomMidLayerCompatIso A C V W hVW hfixA)
    (by ext g; rfl)
    (fun _ => rfl)
    i hi
  -- `hgen : D_L ≫ CeQ_id.hom = Ce_id.hom ≫ D_R`.  Rearrange to the stated form.
  rw [← Category.assoc, ← hgen, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end ClassFieldTheory
