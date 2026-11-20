/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GenuineCoeffDescent

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposResidualNTRecon


/-!
# Honest residual C-slot collapse + specialised genuine coefficient descent
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-6-1`)

Deliverable 1 (the honest, `IsFixedBy`-free iterated-fixed C-slot collapse) and
Deliverable 2 (the reusable specialised `φ`) of the genuine coefficient descent.

## `genuineCSlotCollapse` — the honest C-slot collapse `(C^V)^{ker q̄} ≅ C^W`

For a transition `hVW : V ≤ W` of the cofinal residual system (so `V` is the finer
layer), with reduced quotient surjection

  `q̄ := cofinalNonposReducedQuot W V hVW : Q_V ↠ Q_W`,

`Q_V = (G ⧸ V) ⧸ N_V`, `Q_W = (G ⧸ W) ⧸ N_W`, `N_U = U.map (mk' U)` (`= ⊥`), this
is the honest relabelled iterated-fixed-points iso

  `Rep.res (kerQuotEquiv q̄ hq̄).toMonoidHom C^W-par ≅ Rep.quotientToInvariants C^V-par q̄.ker`,

i.e. `C^W ≅ (C^V)^{ker q̄}` relabelled through `kerQuotEquiv q̄ : (Q_V ⧸ ker q̄) ≃*
Q_W`.  This is the `hcoll` input consumed by the reusable generic descent
`genuineCoeffDescent`.

It is **UNCONDITIONAL** in `IsFixedBy` (unlike the landed `cofinalNonposResCoeffIso`,
whose `invFun` uses `hfix : IsFixedBy C V`, false for the genuine class module `C` on
the trivialising-`A` subsystem).  The honest content: an element of `Q_V = (G ⧸ V) ⧸
N_V` lies in `ker q̄` iff (any representative) `g ∈ W` (because `q̄ [[g]] = [[g]]_W`
and `N_W = ⊥`, so `q̄ [[g]] = 1 ⟺ g ∈ W`).  Hence being fixed by `ker q̄`
(on top of being `V`-fixed) is exactly being `W`-fixed — no triviality of `C`
required.  On underlying `C`-vectors the iso is the identity, and the two group
actions agree because both act as `C.ρ g` on representatives.

## `cofinalNonposGenuineCoeffDescent` — the specialised `φ`

The one-line specialisation of `genuineCoeffDescent` at the residual data, feeding
`genuineCSlotCollapse` as the honest C-slot input.  Its type matches the `φ` binder
of `finiteHeartHomDeflationGenuineMul` / `-3-3-5`'s
`nakayamaTatePontryaginEquiv_deflationGenuine_naturality` EXACTLY, so the parent
genuine coefficient clause `-3-3-6` (and the grandparent glue `-3-3`) name the
identical `φ`.

CONSTRAINTS.  Compile with `lake build`; no new axioms; `ClassFormations`-local
(no `CFT/Duality/` import).

Source anchors: `blueprint.tex cf:nakayama-tate-profinite` (i ≤ 0, dual form),
`foundations:inf-res` (Prop. 1.29), `cf:inv-map` (ii).
-/

@[expose] public section

open CategoryTheory Rep TateCohomology
open ContinuousCohomology (IsFixedBy)

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

section CSlot

variable {k : Type} [CommRing k] (C : Rep k G) (V W : OpenNormalSubgroup G)
  (hVW : (V : Subgroup G) ≤ (W : Subgroup G))

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Underlying action of `C^V-par` on a double coset.**  On the innermost
`C`-vector, `(C^V)^{N_V}`'s representation of `[[g]]` acts as `C.ρ g` (isolated as
its own `rfl` lemma to keep the collapse iso's elaboration under budget). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — underlying action of the fine residual layer
lemma genuineCVpar_action_coe (g : G)
    (x : letI : (V : Subgroup G).Normal := V.isNormal'
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    (((Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).ρ
        (QuotientGroup.mk (QuotientGroup.mk g)) x).val.val : C.V)
      = C.ρ g (x.val.val : C.V) := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Membership in `ker q̄` from `W`-membership.**  For `w ∈ W`, the double coset
`[[w]] : Q_V` lies in `ker (cofinalNonposReducedQuot W V hVW)`, because
`q̄ [[w]] = [[w]]_W` and `w ∈ W ⇒ [w]_W = 1`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — ker q̄ contains the image of W
lemma mem_ker_cofinalNonposReducedQuot_of_mem_W
    (w : G) (hw : w ∈ (W : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
    (QuotientGroup.mk (QuotientGroup.mk w) :
        (G ⧸ (V : Subgroup G)) ⧸ ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
      ∈ (cofinalNonposReducedQuot W V hVW).ker := by
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
  rw [MonoidHom.mem_ker]
  change cofinalNonposReducedQuot W V hVW (QuotientGroup.mk (QuotientGroup.mk w)) = 1
  rw [cofinalNonposReducedQuot, homReducedQuot, QuotientGroup.map_mk, homReducedBase_mk,
    QuotientGroup.eq_one_iff]
  -- goal : `(QuotientGroup.mk w : G ⧸ W) ∈ W.map (mk' W) = ⊥`
  rw [QuotientGroup.map_mk'_self]
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff w).mpr hw)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`W`-membership from `ker q̄`-membership of a representative.**  If
`[[g]] : Q_V` lies in `ker q̄`, then `g ∈ W` (`q̄ [[g]] = [[g]]_W = 1 ⟺ g ∈ W`,
since `N_W = ⊥`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — ker q̄ representatives lie in W
lemma mem_W_of_mk_mk_mem_ker_cofinalNonposReducedQuot (g : G)
    (hg : letI : (V : Subgroup G).Normal := V.isNormal'
      letI : (W : Subgroup G).Normal := W.isNormal'
      letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
        Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
      letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
        Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
      (QuotientGroup.mk (QuotientGroup.mk g) :
          (G ⧸ (V : Subgroup G)) ⧸ ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
        ∈ (cofinalNonposReducedQuot W V hVW).ker) :
    g ∈ (W : Subgroup G) := by
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
  rw [MonoidHom.mem_ker] at hg
  rw [cofinalNonposReducedQuot, homReducedQuot, QuotientGroup.map_mk, homReducedBase_mk,
    QuotientGroup.eq_one_iff, QuotientGroup.map_mk'_self, Subgroup.mem_bot,
    QuotientGroup.eq_one_iff] at hg
  exact hg

/-- **Honest residual C-slot collapse** `(C^V)^{ker q̄} ≅ C^W` (Deliverable 1).

For the reduced quotient surjection `q̄ = cofinalNonposReducedQuot W V hVW : Q_V ↠
Q_W` of the cofinal residual system (`hVW : V ≤ W`, `V` finer), this identifies the
pulled-back coarse residual layer `C^W-par` (over `Q_V ⧸ ker q̄`, via `kerQuotEquiv
q̄`) with the `ker q̄`-fixed points of the fine residual layer `C^V-par`:

  `Rep.res (kerQuotEquiv q̄ hq̄).toMonoidHom C^W-par ≅ Rep.quotientToInvariants C^V-par q̄.ker`.

UNCONDITIONAL in `IsFixedBy` (contrast `cofinalNonposResCoeffIso`, which needs
`hfix : IsFixedBy C V`).  On underlying `C`-vectors the iso is the identity; the
honest content is that an element `[[g]] : Q_V` fixes `ker q̄` on top of being
`V`-fixed iff `g ∈ W` (`mem_ker_…`/`mem_W_…`), i.e. `(C^V)^{ker q̄} = C^W`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, dual form); foundations:inf-res (Prop. 1.29)
-- honest iterated-fixed C-slot collapse (C^V)^{ker q̄} ≅ C^W (no IsFixedBy)
noncomputable def genuineCSlotCollapse :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (kerQuotEquiv (cofinalNonposReducedQuot W V hVW)
          (cofinalNonposReducedQuot_surjective W V hVW)).toMonoidHom
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
          ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) ≅
      Rep.quotientToInvariants
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
        (cofinalNonposReducedQuot W V hVW).ker := by
  -- Length (rule 6, 67 lines): necessary? yes — the data is the identity on `C`-vectors, the
  -- length is the four invariance proofs of a triply nested invariant-subtype carrier plus
  -- equivariance through three quotient inductions. General lemma? the reusable facts are
  -- already extracted (`mem_ker_cofinalNonposReducedQuot_of_mem_W`,
  -- `mem_W_of_mk_mk_mem_ker_cofinalNonposReducedQuot`, `genuineCVpar_action_coe`); a generic
  -- `(A^V)^{N} ≅ A^W` iso for iterated `Rep.quotientToInvariants` would subsume the rest, but
  -- has a single consumer here. Strategy: direct, not circular.
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
  refine Rep.mkIso (Representation.Equiv.mk
    { toFun := fun x =>
        ⟨⟨⟨(x.val.val : C.V), fun v => x.val.property ⟨v.val, hVW v.property⟩⟩,
            fun n => by
              obtain ⟨v, hv, hvn⟩ := Subgroup.mem_map.1 n.property
              apply Subtype.ext
              change ((Rep.quotientToInvariants C (V : Subgroup G)).ρ (n : G ⧸ (V : Subgroup G))
                ⟨(x.val.val : C.V), _⟩ : C.V) = (x.val.val : C.V)
              rw [show (n : G ⧸ (V : Subgroup G)) = QuotientGroup.mk v from hvn.symm]
              change C.ρ v (x.val.val : C.V) = (x.val.val : C.V)
              exact x.val.property ⟨v, hVW hv⟩⟩,
          fun t => by
            obtain ⟨g, hg⟩ : ∃ g : G, (t : (G ⧸ (V : Subgroup G)) ⧸
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) =
                QuotientGroup.mk (QuotientGroup.mk g) := by
              obtain ⟨q0, hq0⟩ := QuotientGroup.mk'_surjective _ (t : (G ⧸ (V : Subgroup G)) ⧸
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
              obtain ⟨g, hgq⟩ := QuotientGroup.mk'_surjective _ q0
              exact ⟨g, by rw [← hq0, ← hgq]; rfl⟩
            have hgW : g ∈ (W : Subgroup G) :=
              mem_W_of_mk_mk_mem_ker_cofinalNonposReducedQuot V W hVW g (hg ▸ t.property)
            apply Subtype.ext
            apply Subtype.ext
            change ((Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).ρ
              (t : (G ⧸ (V : Subgroup G)) ⧸
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
              ⟨⟨(x.val.val : C.V), _⟩, _⟩).val.val = (x.val.val : C.V)
            rw [hg]
            exact (genuineCVpar_action_coe C V g _).trans (x.val.property ⟨g, hgW⟩)⟩
      map_add' := fun x y => rfl
      map_smul' := fun r x => rfl
      invFun := fun z =>
        ⟨⟨(z.val.val.val : C.V), fun w => by
              have hmem := mem_ker_cofinalNonposReducedQuot_of_mem_W V W hVW w.val w.property
              exact (genuineCVpar_action_coe C V w.val z.val).symm.trans
                (congrArg (fun u => (u.val.val : C.V))
                  (z.property ⟨QuotientGroup.mk (QuotientGroup.mk w.val), hmem⟩))⟩,
          fun n => by
            obtain ⟨w, hw, hwn⟩ := Subgroup.mem_map.1 n.property
            apply Subtype.ext
            change ((Rep.quotientToInvariants C (W : Subgroup G)).ρ (n : G ⧸ (W : Subgroup G))
              ⟨(z.val.val.val : C.V), _⟩ : C.V) = (z.val.val.val : C.V)
            rw [show (n : G ⧸ (W : Subgroup G)) = QuotientGroup.mk w from hwn.symm]
            have hmem := mem_ker_cofinalNonposReducedQuot_of_mem_W V W hVW w hw
            exact (genuineCVpar_action_coe C V w z.val).symm.trans
              (congrArg (fun u => (u.val.val : C.V))
                (z.property ⟨QuotientGroup.mk (QuotientGroup.mk w), hmem⟩))⟩
      left_inv := fun x => rfl
      right_inv := fun z => rfl } ?_)
  -- equivariance across `kerQuotEquiv q̄`: on underlying `C`-vectors both actions are `C.ρ g`.
  intro s
  refine QuotientGroup.induction_on s fun t => ?_
  refine QuotientGroup.induction_on t fun q => ?_
  refine QuotientGroup.induction_on q fun g => ?_
  refine LinearMap.ext fun x => ?_
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  change C.ρ g (x.val.val : C.V) = C.ρ g (x.val.val : C.V)
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Underlying-`C`-vector action of `genuineCSlotCollapse.hom`: the honest
inclusion `C^W ↪ C^V` is the identity on `C`-vectors. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0) — collapse is identity on C-vectors
@[simp]
lemma genuineCSlotCollapse_hom_apply_coe
    (x : letI : (V : Subgroup G).Normal := V.isNormal'
      letI : (W : Subgroup G).Normal := W.isNormal'
      (Rep.res (kerQuotEquiv (cofinalNonposReducedQuot W V hVW)
            (cofinalNonposReducedQuot_surjective W V hVW)).toMonoidHom
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
            ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))).V) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    (((genuineCSlotCollapse C V W hVW).hom.hom x).val.val.val : C.V) = (x.val.val : C.V) :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Underlying-`C`-vector action of `genuineCSlotCollapse.inv`: the honest
collapse `(C^V)^{ker q̄} → C^W` is the identity on `C`-vectors. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0) — collapse inverse is identity on C-vectors
@[simp]
lemma genuineCSlotCollapse_inv_apply_coe
    (z : letI : (V : Subgroup G).Normal := V.isNormal'
      letI : (W : Subgroup G).Normal := W.isNormal'
      (Rep.quotientToInvariants
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
        (cofinalNonposReducedQuot W V hVW).ker).V) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    (((genuineCSlotCollapse C V W hVW).inv.hom z).val.val : C.V) = (z.val.val.val : C.V) :=
  rfl

end CSlot

section Descent

/-- **Specialised genuine coefficient descent `φ`** (Deliverable 2).

The one-line specialisation of the reusable generic `genuineCoeffDescent` at the
cofinal residual data (`hVW : V ≤ W`, `q̄ = cofinalNonposReducedQuot W V hVW : Q_V ↠
Q_W`), feeding the honest C-slot collapse `genuineCSlotCollapse` as the `hcoll`
input.  Its type matches the `φ` binder of `finiteHeartHomDeflationGenuineMul` /
`-3-3-5`'s `nakayamaTatePontryaginEquiv_deflationGenuine_naturality` EXACTLY at
`A = A^W-par`, `C = C^W-par`, `D = C^V-par` (the double-fixed "par" residual reps
over `Q_W`/`Q_V`), so the parent genuine coefficient clause `-3-3-6` (and the
grandparent glue `-3-3`) name the identical `φ`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, dual form); foundations:inf-res (Prop. 1.29)
-- + cf:inv-map (ii) — specialised genuine coefficient descent φ for the residual clause
-- `@[implicit_reducible]`: a transparent wrapper (one application of the tagged
-- `genuineCoeffDescent` under local `Normal`/`Fintype`/`DecidableEq` instances); consumers
-- (`cofinalNonposRelativeNTFactor_naturality`) feed `genuineCoeffDescent_eq_genuinePhiOfPsi` as
-- its `hφψ`, which must hold at `.implicit` (PORT_STANDARD.md rule 2).
@[implicit_reducible]
noncomputable def cofinalNonposGenuineCoeffDescent (A C : Rep ℤ G)
    (V W : OpenNormalSubgroup G) (hVW : (V : Subgroup G) ≤ (W : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (kerQuotEquiv (cofinalNonposReducedQuot W V hVW)
          (cofinalNonposReducedQuot_surjective W V hVW)).toMonoidHom
        ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G))
            ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
            ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))) ≅
      Rep.quotientToInvariants ((Rep.ihom (Rep.res (cofinalNonposReducedQuot W V hVW)
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G))
              ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))))).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
            ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))
        (cofinalNonposReducedQuot W V hVW).ker := by
  classical
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
  haveI : Finite (G ⧸ (V : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (V : Subgroup G) V.isOpen
  haveI : Finite (G ⧸ (W : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (W : Subgroup G) W.isOpen
  letI : Fintype ((G ⧸ (V : Subgroup G)) ⧸
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Fintype.ofFinite _
  letI : Fintype ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
  letI : DecidableEq ((G ⧸ (V : Subgroup G)) ⧸
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Classical.decEq _
  letI : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
  exact genuineCoeffDescent (cofinalNonposReducedQuot W V hVW)
    (cofinalNonposReducedQuot_surjective W V hVW)
    (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G))
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
    (genuineCSlotCollapse C V W hVW)

end Descent

end ClassFieldTheory
