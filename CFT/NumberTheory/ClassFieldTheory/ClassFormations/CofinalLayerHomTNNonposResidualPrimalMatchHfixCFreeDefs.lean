/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatch

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposCoeffTransportMor


/-!
# Honest (hfixC-free) collapse-coeff / layer-compat MORPHISMS for the nonpos deflation match
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-1-1-1`)

DEFINITIONS layer of the honest hfixC-free nonpos primal deflation match (parent
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-1-1`).  It supplies the honest,
`IsFixedBy C`-free MORPHISM analogues of the Route-1 collapse/layer-compat
coefficient ISOs `residualNonposHomCollapseCoeffIso` /
`residualNonposHomLayerCompatIso`
(`CFT/ClassFormations/CofinalLayerHomTNNonposResidualPrimalMatch.lean`), carrying
ONLY `hfixA = IsFixedBy A (V : Subgroup G)`.

## Direction (correction of the parent deliverable-1 stated type)

The Route-1 collapse ISO's C-slot factor is `cofinalNonposCoeffTransport` (needs
`hfixC`; its `.hom` runs `ihom(A^W-par)(C^W-par) → ihom(res q̄ A^V-par)(res q̄ C^V-par)`).
The honest replacement is `nonposCoeffTransportMor`
(`CofinalLayerHomTNNonposCoeffTransportMor.lean`), whose C-leg is the honest
invariant-submodule inclusion `residualCoeffReconMorphismC C V W hVW : res q̄ (C^V-par)
⟶ C^W-par` (the inclusion `C^V ↪ C^W`, `W ≤ V`; needs no `IsFixedBy C`).  This
inclusion runs `V-par → W-par`, i.e. **opposite** to the `hfixC`-carrying iso's
`.hom`, so `nonposCoeffTransportMor` has type
`ihom(res q̄ A^V-par)(res q̄ C^V-par) ⟶ ihom(A^W-par)(C^W-par)` — it is the honest
analogue of `residualNonposHomCoeffRecon.inv`.

Consequently the honest collapse-coeff MORPHISM built from it necessarily runs in
the **reverse** direction to the Route-1 iso's `.hom`, namely

  `residualNonposHomCollapseCoeffMor : res q̄ (ihom A^V-par C^V-par) ⟶ res e (ihom A^W C^W)`

(the honest analogue of `residualNonposHomCollapseCoeffIso.inv`).  The parent
deliverable-1 text lists the type as `res e (…) ⟶ res q̄ (…)`; that direction is
**not honestly buildable** — it would require a C-slot morphism `C^W ↠ C^V-par`
(the projection direction, invertible only under `hfixC`, which the parent's
DIRECTION CORRECTION already refuted).  The buildable, honest direction is the one
below; the layer-compat morphism inherits the flip.

## Contents

* `layerCompatMorOfTrivial` — generic morphism analogue of
  `layerCompatIsoOfTrivial` (takes `φ : D ⟶ res e B`, needs only `htriv₂`; no
  inverse, no `htriv₁`).
* `residualNonposHomCollapseCoeffMor` — honest hfixC-free collapse-coeff morphism.
* `residualNonposHomCollapseCoeffMor_hom_apply_coe` — its underlying-vector action.
* `residualNonposHomLayerCompatMor` — honest hfixC-free layer-compat morphism.

CONSTRAINTS.  Compile with `lake build`; no new axioms; no `IsFixedBy C` /
`residualCoeffReconIsoC` / `cofinalNonposCoeffTransport(Tate)` consumption;
`ClassFormations`-local (no `CFT/Duality/` import); `[Module.Finite ℤ A]`,
`[Module.Free ℤ A]`.  Coeff reps pinned to universe `0` (ELABORATION.md technique 6).
Reuses `residualNonposHomKer_eq_comap`, `residualNonposHomQuotEquiv`,
`residualNonposHomIhomTrivial` from the Route-1 module unchanged (C-independent).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep ContinuousCohomology

namespace ClassFieldTheory

universe u v w


variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Generic trivial-layer collapse coefficient MORPHISM** (morphism analogue of
`layerCompatIsoOfTrivial`).  For a group iso `e : H₁ ≃* H₂` with a compatible
coefficient *morphism* `φ : D ⟶ Rep.res e.toMonoidHom B` (only a morphism, not an
iso), normal subgroups `S₂ ⊴ H₂`, `S₁ ⊴ H₁`, and a descended quotient relabel
`eQ : (H₁/S₁) ≃* (H₂/S₂)` compatible with `e` (`hcompat`), if the *image* of `φ`
lands in the `S₂`-fixed layer of `B` (`hfix`, on the `S₁`-fixed layer of `D`), then
`φ` restricts to a morphism of the fixed layers

  `Rep.quotientToInvariants D S₁ ⟶ Rep.res eQ.toMonoidHom (Rep.quotientToInvariants B S₂)`.

Unlike the iso version this needs NO inverse and NO `htriv₁`.  Crucially the
target-side triviality hypothesis is the *image* condition `hfix` (`φ.hom x.1` is
`S₂`-fixed) rather than global `S₂`-triviality of `B`: for the honest hfixC-free
nonpos deflation, `S₂ = quotOfQuot W V` does NOT act trivially on `ihom(A^W)(C^W)`
(that needs `hfixC`), but the honest collapse morphism's image still lands in the
fixed layer because its C-slot factors through the invariant submodule `C^V ↪ C^W`.
Equivariance descends from `φ`'s intertwining via `hcompat`.  Stated generically
over `k` (as `layerCompatIsoOfTrivial`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic trivial-layer collapse coeff morphism
noncomputable def layerCompatMorOfTrivial {k : Type} [CommRing k]
    {H₁ H₂ : Type} [Group H₁] [Group H₂] (e : H₁ ≃* H₂)
    {B : Rep k H₂} {D : Rep k H₁} (φ : D ⟶ Rep.res e.toMonoidHom B)
    (S₂ : Subgroup H₂) [S₂.Normal] (S₁ : Subgroup H₁) [S₁.Normal]
    (eQ : (H₁ ⧸ S₁) ≃* (H₂ ⧸ S₂))
    (hcompat : ∀ z : H₁, eQ (QuotientGroup.mk z) = QuotientGroup.mk (e z))
    (hfix : ∀ (x : (Rep.quotientToInvariants D S₁).V) (s : H₂), s ∈ S₂ →
      B.ρ s (φ.hom x.val) = φ.hom x.val) :
    Rep.quotientToInvariants D S₁ ⟶ Rep.res eQ.toMonoidHom (Rep.quotientToInvariants B S₂) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ({ toFun := fun x => ⟨φ.hom x.val, fun s => hfix x (s : H₂) s.property⟩
       map_add' := fun x y => Subtype.ext (map_add φ.hom x.val y.val)
       map_smul' := fun c x => Subtype.ext (map_smul φ.hom c x.val) } :
      (Rep.quotientToInvariants D S₁).V →ₗ[k] (Rep.res eQ.toMonoidHom
          (Rep.quotientToInvariants B S₂)).V) <| by
    intro g x
    refine QuotientGroup.induction_on g fun z => ?_
    apply Subtype.ext
    have hc := Rep.hom_comm_apply φ z x.val
    -- `hc : φ.hom (D.ρ z x.1) = (res e B).ρ z (φ.hom x.1) = B.ρ (e z) (φ.hom x.1)`
    change φ.hom ((Rep.quotientToInvariants D S₁).ρ (QuotientGroup.mk z) x).val
        = ((Rep.quotientToInvariants B S₂).ρ (eQ.toMonoidHom (QuotientGroup.mk z))
            ⟨φ.hom x.val, fun s => hfix x (s : H₂) s.property⟩ : (Rep.quotientToInvariants B
                S₂).V).val
    rw [show eQ.toMonoidHom (QuotientGroup.mk z) = QuotientGroup.mk (e z) from hcompat z]
    exact hc

/-- Underlying-vector action of `layerCompatMorOfTrivial`: it applies `φ`'s
underlying map to `x.1` (mirrors `layerCompatIsoOfTrivial_hom_hom_apply_coe`). -/
lemma layerCompatMorOfTrivial_hom_apply_coe {k : Type} [CommRing k]
    {H₁ H₂ : Type} [Group H₁] [Group H₂] (e : H₁ ≃* H₂)
    {B : Rep k H₂} {D : Rep k H₁} (φ : D ⟶ Rep.res e.toMonoidHom B)
    (S₂ : Subgroup H₂) [S₂.Normal] (S₁ : Subgroup H₁) [S₁.Normal]
    (eQ : (H₁ ⧸ S₁) ≃* (H₂ ⧸ S₂))
    (hcompat : ∀ z : H₁, eQ (QuotientGroup.mk z) = QuotientGroup.mk (e z))
    (hfix : ∀ (x : (Rep.quotientToInvariants D S₁).V) (s : H₂), s ∈ S₂ →
      B.ρ s (φ.hom x.val) = φ.hom x.val)
    (x : (Rep.quotientToInvariants D S₁).V) :
    (((layerCompatMorOfTrivial e φ S₂ S₁ eQ hcompat hfix).hom x :
      (Rep.quotientToInvariants B S₂).V) : B.V)
      = φ.hom x.val := rfl

-- Pin the coefficient reps to universe `0` (`G : Type`) to avoid the ihom-carrier
-- `max`-universe blowup (ELABORATION.md technique 6), as in the Route-1 module.
variable (A C : Rep.{0, 0, 0} ℤ G)

set_option backward.isDefEq.respectTransparency false in
/-- **Honest (hfixC-free) nonpos Hom-side residual collapse coefficient MORPHISM**,
the honest analogue of `residualNonposHomCollapseCoeffIso.inv`.  Runs

  `res q̄ (ihom A^V-par C^V-par)  ⟶  res e (ihom A^W C^W)`

with `e = cofinalResidualQuotientEquiv W : Q_W ≃* G/W`,
`q̄ = cofinalNonposReducedQuot V W hVW : Q_W ↠ Q_V`, `☆-par = fix(fix ☆^V) N_V`.

Built by the Route-1 `≪≫` chain read *in reverse* with the `hfixC`-carrying
coefficient iso `cofinalNonposCoeffTransport` replaced by the honest morphism
`nonposCoeffTransportMor` (whose C-leg is the invariant-submodule inclusion
`residualCoeffReconMorphismC`, needing no `IsFixedBy C`):

  `(resIhomIso q̄ …).hom  ≫  nonposCoeffTransportMor A C V W hVW hfixA
     ≫ (ihom A^W-par).mapIso (collapse C W).hom
     ≫ (ihomPreIso (collapse A W) _).inv  ≫  (resIhomIso e …).inv`.

The only non-iso leg is `nonposCoeffTransportMor` (its C-slot inclusion), so the
composite is a morphism, not an iso, without `hfixC`.  This is the honest `φ` input
(deflation *input* side) that the assembly child `-1-3` feeds through the
compatible-pair deflation transport. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); tn:nakayama-tate (dual form)
-- honest hfixC-free nonpos Hom-side residual collapse coeff morphism
noncomputable def residualNonposHomCollapseCoeffMor (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (cofinalNonposReducedQuot V W hVW)
        ((Rep.ihom
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
            ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))) ⟶
      Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
        ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj (Rep.quotientToInvariants C
            (W : Subgroup G))) :=
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  -- peel `res q̄` inside the internal hom
  (resIhomIso (cofinalNonposReducedQuot V W hVW)
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).hom ≫
    -- honest coefficient reconciliation `ihom (res q̄ ☆^V-par) ⟶ ihom ☆^W-par`
    nonposCoeffTransportMor A C V W hVW hfixA ≫
    -- undo the C-side collapse (covariant): `C^W-par → res e C^W`
    ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G))
          ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))).mapIso
        (cofinalResidualLayerCollapseIso C W)).hom ≫
    -- undo the A-side collapse (contravariant): back to `res e A^W`
    (ihomPreIso (cofinalResidualLayerCollapseIso A W)
        (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
          (Rep.quotientToInvariants C (W : Subgroup G)))).inv ≫
    -- re-assemble the internal hom under `res e`
    (resIhomIso (cofinalResidualQuotientEquiv W).toMonoidHom
        (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants C
            (W : Subgroup G))).inv

set_option backward.isDefEq.respectTransparency false in
/-- **`W`-fixed → `V`-par reindexing of an `A`-vector.**  For `A` fixed by `V ⊇ W`
(`hfixA`), a `W`-fixed vector `a : A^W.V` is (on the same underlying `A`-vector) a
`V`-par vector `A^V-par.V = fix(fix A^V) N_V`: `V`-fixedness comes from `hfixA`, and
`N_V = V.map (mk' V) = ⊥` acts trivially.  Shared by the collapse-coeff apply lemma
and the layer-compat image-fixedness proof so both reference the *same* term (no
diamond-tripping reconstruction). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — W-fixed to V-par reindexing of an A-vector
noncomputable def collapseReindexA (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) (a : (Rep.quotientToInvariants A (W : Subgroup G)).V) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V :=
  -- `hVW` is kept for `port-source`'s signature (rule 5); the reindexing only uses `hfixA`.
  have _ := hVW
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  ⟨⟨a.val, fun g => hfixA a.val (g : G) g.property⟩,
    fun t => by
      apply Subtype.ext
      obtain ⟨u', hu', hval'⟩ := t.property
      have hval'' : (((V : Subgroup G).map
          (QuotientGroup.mk' (V : Subgroup G))).subtype) t = 1 := by
        rw [show (((V : Subgroup G).map
              (QuotientGroup.mk' (V : Subgroup G))).subtype) t = (t : G ⧸ (V : Subgroup G))
            from rfl, ← hval', QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact hu'
      simp only [MonoidHom.comp_apply, hval'', map_one, one_apply_eq_self]⟩

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Underlying-vector action of `collapseReindexA`: the reindexed `V`-par vector has the
same underlying `A`-vector as `a`.  The API consumers use instead of unfolding the
definition (`PORT_STANDARD.md` §3 rule 3). -/
lemma collapseReindexA_coe_coe (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) (a : (Rep.quotientToInvariants A (W : Subgroup G)).V) :
    ((collapseReindexA A V W hVW hfixA a).val.val : A.V) = a.val :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Underlying-vector action of `residualNonposHomCollapseCoeffMor`.**  For an
internal-hom vector `x1 : Hom(A^V-par, C^V-par)` and a `W`-fixed underlying vector
`a : (Rep.quotientToInvariants A W).V`, the morphism's `.hom` applied to `x1` and evaluated at `a`
acts — on underlying `C.V` vectors — as `x1` applied to the `V`-par reindexing of
`a` (valid because `A` is fixed by `V ⊇ W`, so on underlying vectors every leg is
the vector-identity inclusion).

Analogue of `residualNonposHomCollapseCoeffIso_hom_hom_apply_coe` for the honest
reversed morphism: the C-slot inclusion `residualCoeffReconMorphismC` is the
identity on underlying `C.V` vectors, so after unfolding
`nonposCoeffTransportMor` via `nonposCoeffTransportMor_eq_ihomCongrMor` and
`ihomCongrMor_hom_apply`, the whole chain collapses to `x1` on the reindexed
vector, closed by `rfl` (subtype proof-irrelevance absorbs the differing
fixing witnesses). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); tn:nakayama-tate (dual form)
-- underlying-vector action of the honest nonpos Hom-side residual collapse coeff morphism
lemma residualNonposHomCollapseCoeffMor_hom_apply_coe
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G))
    (x1 : (letI : (V : Subgroup G).Normal := V.isNormal'
           letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
             Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
           ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
               ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
             (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
               ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).V))
    (a : (Rep.quotientToInvariants A (W : Subgroup G)).V) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : Module ℤ (↑(Rep.quotientToInvariants A (W : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants A (W : Subgroup G)).hV2
    letI : Module ℤ (↑(Rep.quotientToInvariants C (W : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants C (W : Subgroup G)).hV2
    letI : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
    letI : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
    (((show (Rep.quotientToInvariants A (W : Subgroup G)).V →ₗ[ℤ] (Rep.quotientToInvariants C
        (W : Subgroup G)).V
          from (residualNonposHomCollapseCoeffMor A C V W hVW hfixA).hom x1) a).val)
      = (((show (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V →ₗ[ℤ]
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V
            from x1)
          (collapseReindexA A V W hVW hfixA a)).val).val :=
  rfl

/-- `(Rep.quotientToInvariants M S).ρ (mk' S g)` acts as `M.ρ g` on underlying `M`-vectors (`rfl`;
local copy of `fixedRep_ρ_mk_coe`, whose module is not imported here). -/
private lemma fixedRepρMk'Coe {H : Type} [Group H] (M : Rep ℤ H)
    (S : Subgroup H) [S.Normal] (g : H) (x : (Rep.quotientToInvariants M S).V) :
    (((Rep.quotientToInvariants M S).ρ
        (QuotientGroup.mk' S g) x : (Rep.quotientToInvariants M S).V) : M) = M.ρ g (x : M) :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`W`-layer fixedness of the honest collapse morphism's image.**  For `u ∈ V`,
the class `mk' W u ∈ quotOfQuot W V` fixes the internal-hom vector
`(residualNonposHomCollapseCoeffMor …).hom x1` applied at `a`, because that image's
underlying `C`-vector is `V`-fixed (it factors through `C^V ↪ C^W`), so `C.ρ u`
fixes it.  Phrased with statement-position `→ₗ` casts so the ihom carrier is
applicable; feeds the `hfix` hypothesis of `layerCompatMorOfTrivial`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — W-layer fixedness of the collapse image
lemma residualNonposHomCollapseCoeffMor_image_Wfixed
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G))
    (x1 : (letI : (V : Subgroup G).Normal := V.isNormal'
           letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
             Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
           ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
               ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
             (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
               ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).V))
    (a : (Rep.quotientToInvariants A (W : Subgroup G)).V) (u : G) (hu : u ∈ (V : Subgroup G)) :
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : Module ℤ (↑(Rep.quotientToInvariants A (W : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants A (W : Subgroup G)).hV2
    letI : Module ℤ (↑(Rep.quotientToInvariants C (W : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants C (W : Subgroup G)).hV2
    (Rep.quotientToInvariants C (W : Subgroup G)).ρ (QuotientGroup.mk' (W : Subgroup G) u)
        ((show (Rep.quotientToInvariants A (W : Subgroup G)).V →ₗ[ℤ] (Rep.quotientToInvariants C
            (W : Subgroup G)).V
          from (residualNonposHomCollapseCoeffMor A C V W hVW hfixA).hom x1) a)
      = ((show (Rep.quotientToInvariants A (W : Subgroup G)).V →ₗ[ℤ] (Rep.quotientToInvariants C
          (W : Subgroup G)).V
          from (residualNonposHomCollapseCoeffMor A C V W hVW hfixA).hom x1) a) := by
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
  let : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
    (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
  apply Subtype.ext
  rw [fixedRepρMk'Coe C (W : Subgroup G) u,
    residualNonposHomCollapseCoeffMor_hom_apply_coe A C V W hVW hfixA x1 a]
  exact ((show (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V →ₗ[ℤ]
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V
          from x1) (collapseReindexA A V W hVW hfixA a)).val.property ⟨u, hu⟩

/-- `s ∈ quotOfQuot W V` acts as the identity on the fixed layer `A^W` when `A` is
fixed by `V ⊇ W` (generic `k`, avoids the `k = ℤ` fixed-layer module diamond;
copy of the Route-1 private `fixedRep_apply_eq_one_of_fixedBy`, unavailable here). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — fixed-layer triviality
private theorem fixedRepTrivOfFixedBy {k H : Type} [CommRing k] [Group H]
    (A : Rep k H) {W V : Subgroup H} [W.Normal]
    (hfix : IsFixedBy A V) (s : H ⧸ W) (hs : s ∈ TateCohomology.quotOfQuot W V) :
    (Rep.quotientToInvariants A W).ρ s = 1 := by
  obtain ⟨u, hu, hval⟩ := hs
  refine LinearMap.ext fun x => ?_
  change (Rep.quotientToInvariants A W).ρ s x = x
  apply Subtype.ext
  rw [show s = QuotientGroup.mk' W u from hval.symm]
  change A.ρ u (x : A.V) = (x : A.V)
  exact hfix (x : A.V) u hu

/-- **Image-fixedness ⇒ internal-hom fixedness (generic `k`).**  If `g` acts as the
identity on `X` and the *image* of `f : X ⟶ Y` under `Y.ρ g` is fixed pointwise,
then `g` fixes `f` in `ihom X Y`.  This is the honest hfixC-free replacement for
`ihom_apply_eq_self_of_apply_eq_one` (which needs BOTH factors trivial): here only
`X.ρ g = 1` is assumed, plus the image-fixedness of `f`.  Routed through
`linHom.mem_invariants_iff_comm` on a generic `CommRing k` to elaborate the ext on
the linear-map carrier away from the `k = ℤ` diamond (ELABORATION.md 10/12). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — ihom fixedness from image-fixedness
private theorem ihomFixedOfImageFixed {k : Type u} {H : Type v} [CommRing k]
    [Group H] {X Y : Rep.{w} k H} (f : X.V →ₗ[k] Y.V) (g : H) (hX : X.ρ g = 1)
    (hcomm : ∀ a, Y.ρ g (f a) = f a) :
    ((Rep.ihom X).obj Y).ρ g f = f := by
  change (Representation.linHom X.ρ Y.ρ) g f = f
  refine (Representation.linHom.mem_invariants_iff_comm (X := X) (Y := Y) f g).2 ?_
  rw [hX]
  simp only [Module.End.one_eq_id, LinearMap.comp_id]
  ext a
  exact (hcomm a).symm

/-- **Honest (hfixC-free) nonpos Hom-side residual layer coefficient MORPHISM**
(`φQ` input to the honest deflation transport), the honest analogue of
`residualNonposHomLayerCompatIso` built by the morphism-level
`layerCompatMorOfTrivial` at the residual collapse
`e = cofinalResidualQuotientEquiv W`, `φ = residualNonposHomCollapseCoeffMor`.

Because the honest collapse-coeff `φ` runs `res q̄ (…) ⟶ res e (…)` (reversed from
Route-1, see the module doc), the layer-compat morphism runs the reversed direction
too:

  `Rep.quotientToInvariants (res q̄ (ihom A^V-par C^V-par)) q̄.ker
      ⟶ res eQ (Rep.quotientToInvariants (ihom A^W C^W) (quotOfQuot W V))`,

with `eQ = residualNonposHomQuotEquiv`, `S₂ = quotOfQuot W V`.

Key (hfixC-free) point: `S₂ = quotOfQuot W V` does NOT act trivially on
`ihom(A^W)(C^W)` (that would need `hfixC`), so `layerCompatMorOfTrivial` is fed the
*image*-fixedness hypothesis instead: the honest collapse morphism's C-slot factors
through the invariant submodule `C^V ↪ C^W`, so `φ.hom x.1` (image, `A`-fixed by
`hfixA`) IS fixed by `S₂`, established via the underlying-vector apply lemma. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — honest nonpos Hom-side residual layer coeff mor
noncomputable def residualNonposHomLayerCompatMor (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.quotientToInvariants
        (Rep.res (cofinalNonposReducedQuot V W hVW)
          ((Rep.ihom
              (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))))
        (cofinalNonposReducedQuot V W hVW).ker ⟶
      Rep.res (residualNonposHomQuotEquiv V W hVW).toMonoidHom
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
            (Rep.quotientToInvariants C (W : Subgroup G)))
          (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))) :=
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  layerCompatMorOfTrivial (cofinalResidualQuotientEquiv W)
    (residualNonposHomCollapseCoeffMor A C V W hVW hfixA)
    (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))
    (cofinalNonposReducedQuot V W hVW).ker
    (residualNonposHomQuotEquiv V W hVW)
    (fun z => rfl)
    (fun x s hs => by
      -- The honest collapse morphism's image lands in the `quotOfQuot W V`-fixed layer
      -- of `ihom(A^W)(C^W)` — NOT because that group acts trivially on the whole
      -- internal hom (it does not, without `hfixC`), but because the C-slot of the
      -- honest morphism factors through the invariant submodule `C^V ↪ C^W`.
      obtain ⟨u, hu, hval⟩ := hs
      -- `A^W.ρ s = 1` (needs only `hfixA`) and the C-image is `V`-fixed, so the honest
      -- `φ.hom x.1` is `s`-fixed in `ihom(A^W)(C^W)` (generic-`k` routing, no `hfixC`).
      refine ihomFixedOfImageFixed
        ((residualNonposHomCollapseCoeffMor A C V W hVW hfixA).hom x.val) s
        (fixedRepTrivOfFixedBy A hfixA s ⟨u, hu, hval⟩) (fun a => ?_)
      -- goal: `(Rep.quotientToInvariants C W).ρ s (φ.hom x.1 a) = φ.hom x.1 a`; `s = mk' W u`, `u
      -- ∈ V`
      rw [show s = QuotientGroup.mk' (W : Subgroup G) u from hval.symm]
      exact residualNonposHomCollapseCoeffMor_image_Wfixed A C V W hVW hfixA x.val a u hu)

-- Transparent wrapper (`PORT_STANDARD.md` §5): `layerCompatMorOfTrivial` at fixed arguments
-- (four `letI` normality instances, the compatibility witness `rfl` and the image-fixedness
-- proof), so a consumer may read it as that generic morphism.  See
-- `dashboard/definitions/ClassFieldTheory.residualNonposHomLayerCompatMor.json`.
attribute [implicit_reducible] residualNonposHomLayerCompatMor

end ClassFieldTheory
