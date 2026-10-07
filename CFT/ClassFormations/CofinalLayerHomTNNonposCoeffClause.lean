/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.NakayamaTateNonposLayerNatural
import CFT.ClassFormations.CofinalLayerHomTNNonposCoeffTransportMor
import CFT.ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatchHfixCFree

/-!
# Honest (hfixC-free) nonpos coefficient clause, Route 2 (transposed form)

Task `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-1` (Route 2, hfixC-free).

The landed Route-1 nonpos coefficient clause
`cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationMul`
(`NakayamaTateNonposLayerNatural.lean`) carries an explicit hypothesis
`hfixC : IsFixedBy C W.obj` and applies the coefficient-transport **iso**
`T_V = cofinalNonposCoeffTransportTate … hfixC` on the deflation *input* side, in the
forward `eL_W (tau1 x) = homDefl (T_V (eL_V x))` shape.  On the cofinal
`trivializingProperty A` subsystem only `A` is trivialized, so `hfixC` is FALSE /
unavailable and the glue `-3-3` (`cofinalNonposRelativeNTFactor_naturality`) cannot
supply it.

## The direction correction (see the task `notes:` for the full refutation)

`finiteHeartHomDeflationMul` maps `Ĥⁱ(ihom(res q̄ A^W-par)(res q̄ C^W-par)) →
Ĥⁱ(ihom(A^W-par)(C^W-par))` (deflation over `q̄ : Q_V ↠ Q_W`).  Its *input* lives on
`ihom(res q̄ A^W-par)(res q̄ C^W-par)`, so an honest coefficient-transport morphism to
that slot would have to supply a covariant C-map `C^V → res q̄ C^W = C^W`.  For
`V.obj ≤ W.obj` one has `C^W ⊆ C^V`, so the only honest invariant-layer C-morphism is
the INCLUSION `res q̄ C^W → C^V` (the reverse); `C^V → C^W` does not exist for a
genuine class module.  Hence the prescribed forward shape
`homDefl (Tmor (eL_V x))` is not honestly realizable (the Route-1 iso worked only
because `hfixC` collapses `C^V = C^W`).

The honest, hfixC-free morphism is `nonposCoeffTransportTateMor` (`ψ_tate`,
`CofinalLayerHomTNNonposCoeffTransportMor.lean`), whose C-slot is exactly the honest
inclusion.  Its type is `Ĥⁱ(ihom(res q̄ A^W-par)(res q̄ C^W-par)) ⟶
Ĥⁱ(ihom(A^V-par)(C^V-par))`, i.e. it lands on the *V-native* coefficient, so it must
sit on the deflation INPUT and be **precomposed** with the `eL`-conjugated deflation
transition, not applied forward to `eL_V x`.  Concretely the honest clause reads

    finiteHeartHomDeflationMul C^W-par q̄ hq̄ A^W-par i hi z
      = eL_W (tau1 f (eL_V.symm (ψ_tate z)))

(`z ∈ Ĥⁱ(ihom(res q̄ A^W-par)(res q̄ C^W-par))`), the transpose of the Route-1
primal-match `T_V.hom ≫ homDefl = eL-conjugated tau1`: since `ψ` is the honest
replacement of `T.inv` (same C-inclusion C-slot, no `hfixC`), precomposing the
deflation transition by `ψ` recovers `finiteHeartHomDeflationMul` on the input side.

The glue `-3-3`'s SESSION-1 chain (which assumed the impossible forward
`homDefl (Tmor (eL_V x))` shape) must be re-derived from this transposed clause.

## Status

The honest statement is landed and compiles; the deep morphism-level content — the
hfixC-free analogue of `cofinalNonposHomSideLayerResidualPrimalMatch` (the primal
deflation match with the C-iso factor replaced by the honest C-inclusion morphism) —
remains as `sorry -- proof: class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-1` (the
continuation of this task; see its `notes:` for the proof route).

`ClassFormations`-local (no `CFT/Duality/` import).  No new axioms.
-/

open CategoryTheory CategoryTheory.Limits Rep Opposite CFT.ProfiniteCohomology

namespace CFT.ClassFormations

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
  {C : Rep ℤ G}

/-- **Honest (hfixC-free) nonpos coefficient clause, transposed form**
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-1`).

The `i ≤ 0` mirror of the accepted pos-degree Route-2 coefficient clause
`cofinalHomSidePosLayerReducedHomTransition_coeffClause`, carrying **only** the
A-trivialization `W.property : IsFixedBy A W.obj` (no `IsFixedBy C`) and routing the
C-side through the honest coefficient-transport morphism `nonposCoeffTransportTateMor`
(`ψ_tate`).

Because deflation forces the coefficient transport onto the deflation *input* side —
where the honest C-morphism direction (inclusion `C^W ↪ C^V`) is the reverse of what
a forward `homDefl (Tmor (eL_V x))` shape would need — the honest clause is the
TRANSPOSE of the Route-1 form: for `z ∈ Ĥⁱ(ihom(res q̄ A^W-par)(res q̄ C^W-par))`,

    finiteHeartHomDeflationMul C^W-par q̄ hq̄ A^W-par i hi z
      = eL_W (tau1 f (eL_V.symm (ψ_tate z))).

Proof: consume the hfixC-free primal deflation match (`-3-3-1-1`, the analogue of
`cofinalNonposHomSideLayerResidualPrimalMatch` with the C-iso reconciliation replaced
by the honest inclusion morphism), then commute the `eL`/`f1`/Mul-packaging exactly as
Route-1's `cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationMul`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, Route 2, hfixC-free coeff clause);
-- tn:nakayama-tate (dual form); foundations:inf-res (Prop. 1.29)
theorem cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationMul_hfixCFree
    (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W)
    (hVW : (V.obj : Subgroup G) ≤ (W.obj : Subgroup G))
    (z : letI : (V.obj : Subgroup G).Normal := V.obj.isNormal'
      letI : (W.obj : Subgroup G).Normal := W.obj.isNormal'
      letI : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
        Subgroup.Normal.map V.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
      letI : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
        Subgroup.Normal.map W.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
      Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        ((Rep.ihom (Rep.res (cofinalNonposReducedQuot W.obj V.obj hVW)
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
              ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))))).obj
          (Rep.res (cofinalNonposReducedQuot W.obj V.obj hVW)
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (W.obj : Subgroup G))
              ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))))))) :
    letI : (V.obj : Subgroup G).Normal := V.obj.isNormal'
    letI : (W.obj : Subgroup G).Normal := W.obj.isNormal'
    letI : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map V.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map W.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : Finite (G ⧸ (V.obj : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (V.obj : Subgroup G) V.obj.isOpen
    haveI : Finite (G ⧸ (W.obj : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (W.obj : Subgroup G) W.obj.isOpen
    letI : Fintype ((G ⧸ (V.obj : Subgroup G)) ⧸
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) :=
      Fintype.ofFinite _
    letI : Fintype ((G ⧸ (W.obj : Subgroup G)) ⧸
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) :=
      Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (V.obj : Subgroup G)) ⧸
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) :=
      Classical.decEq _
    letI : DecidableEq ((G ⧸ (W.obj : Subgroup G)) ⧸
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) :=
      Classical.decEq _
    finiteHeartHomDeflationMul
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (W.obj : Subgroup G))
            ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))
          (cofinalNonposReducedQuot W.obj V.obj hVW)
          (cofinalNonposReducedQuot_surjective W.obj V.obj hVW)
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
            ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) i hi z
      = cofinalNonposEL A i W
          (cofinalNonposReducedHomTransition A i hi f
            ((cofinalNonposEL A i V).symm
              (Multiplicative.ofAdd
                ((nonposCoeffTransportTateMor A C W.obj V.obj hVW W.property i).hom
                  (Multiplicative.toAdd z))))) := by
  -- Honest transpose of the Route-1 primal deflation match.  This thin element
  -- wrapper (child `-3-3-1-2`) consumes the honest hfixC-free MORPHISM-level primal
  -- match (child `-3-3-1-1`, the TARGET EQUATION
  -- `map(resIhomIso).inv ≫ finiteHeartHomDeflation = ψ_tate ≫ Mconj`) via the
  -- `congrArg`/`toAdd.injective`/`simp`/`convert` packaging peel mirroring the
  -- Route-1 wrapper `cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationMul`.
  -- Primal-match convention: V = larger, so instantiate primal-V := W.obj,
  -- primal-W := V.obj, hfixA := W.property.
  have key := cofinalNonposHomSideLayerResidualPrimalMatchHfixCFree A C i hi
    W.obj V.obj hVW W.property
  have happ := congrArg
    (fun m => (ModuleCat.Hom.hom m) (Multiplicative.toAdd z)) key
  refine Multiplicative.toAdd.injective ?_
  simp only [cofinalNonposEL, cofinalLayerCoeffEquiv_eq_mapIso,
    cofinalNonposReducedHomTransition, cofinalNonposReductionFactor,
    cofinalNonposHomTransition, nonposCoeffTransportTateMor,
    finiteHeartHomDeflationMul] at happ ⊢
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AddEquiv.toMultiplicative_apply_apply, AddEquiv.toMultiplicative_apply_symm_apply,
    AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.toMultiplicative_apply_apply,
    AddMonoidHom.coe_coe, AddEquiv.coe_mk, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
    LinearEquiv.invFun_eq_symm, Equiv.coe_fn_mk, toAdd_ofAdd, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_addEquiv_apply, LinearMap.toAddMonoidHom_coe,
    CategoryTheory.Iso.toLinearMap_toLinearEquiv, CategoryTheory.Iso.toLinearEquiv_apply,
    CategoryTheory.Iso.toLinearEquiv_symm, Functor.mapIso_hom, Iso.trans_hom,
    Iso.symm_hom, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at happ ⊢
  convert happ using 2 <;> rfl

end CFT.ClassFormations
