/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatchHfixCFreeDefs


/-!
# `Rep.quotientToInvariants`↔`res` descent bridge iso + reconciliation for the honest deflation core
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-1-1-3-B-1`)

Structural PREREQUISITE for the honest hfixC-free deflation-core reconciliation
`nonposHomHfixCFreeDeflCoreRecon` (parent `…-3-B`).  It supplies the two pieces the
parent's machine-checked reduction needs to combine STEP-A, PURE
(`deflation_compatiblePair_naturality_general` at `φ = Iso.refl`) and POST:

* `residualNonposHomBridgeIso` — the `φ = refl` descent iso
  `res (residualNonposHomQuotEquiv) (Rep.quotientToInvariants M (quotOfQuot W V))
      ≅ Rep.quotientToInvariants (res e M) q̄.ker`
  (`M = ihom(A^W)(C^W)`, `e = cofinalResidualQuotientEquiv W`,
  `q̄ = cofinalNonposReducedQuot V W hVW`), identity on underlying `M`-vectors.
  It is the honest `φQ` argument for PURE.

* `nonposHomHfixCFreeDeflBridge` — the Tate-cohomology bridge lemma reconciling
  `map (residualNonposHomLayerCompatMor)` with
  `map (quotToInv q̄.ker |>.map collapse) ≫ CP(eQ, bridge).inv ≫ CP(eQ, refl).hom`.

## Why a *direct* build (not a `fixedRepCompatIso` transport)

`fixedRepCompatIso (cofinalResidualQuotientEquiv W) (quotOfQuot W V)
  (Iso.refl (res e M))` is typed with the group iso `quotRelabelEquiv e (quotOfQuot W V)`
(source subgroup `(quotOfQuot W V).comap e`) and target subgroup
`(quotOfQuot W V).comap e`, which are only *propositionally* equal to
`residualNonposHomQuotEquiv V W hVW` and `q̄.ker` (`residualNonposHomKer_eq_comap`).
Transporting the ISO across those two dependent identifications is more painful than
building the `φ = refl` descent directly, so we expose a small generic helper
`fixedRepReflBridgeIso` that takes `eQ`, its group-descent `hcompat`, and the kernel
identification `hker` explicitly and constructs the identity-on-vectors iso.

CONSTRAINTS.  Compile with `lake build`; no new axioms; no `IsFixedBy C`; coeff reps
pinned to `Rep.{0,0,0} ℤ G`; `ClassFormations`-local (no `CFT/Duality/` import).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep ContinuousCohomology

namespace ClassFieldTheory

universe u v w

open TateCohomology (tateCohomologyIsoOfCompatiblePair)

section GenericReflBridge

variable {k : Type u} [CommRing k]
  {K₁ K₂ : Type u} [Group K₁] [Group K₂] (e : K₁ ≃* K₂) (M : Rep k K₂)
  (S₂ : Subgroup K₂) [S₂.Normal] (S₁ : Subgroup K₁) [S₁.Normal]
  (eQ : (K₁ ⧸ S₁) ≃* (K₂ ⧸ S₂))
  (hcompat : ∀ z : K₁, eQ (QuotientGroup.mk z) = QuotientGroup.mk (e z))
  (hker : S₁ = S₂.comap e.toMonoidHom)

/-- The underlying identity linear equivalence of `fixedRepReflBridgeIso`: the
`S₂`-fixed layer of `M` and the `S₁`-fixed layer of `Rep.res e M` are the *same*
submodule of `M.V` (`S₁ = e⁻¹(S₂)`, `e` onto), identified by the identity on `M`. -/
noncomputable def fixedRepReflBridgeLinearEquiv :
    (Rep.res eQ.toMonoidHom (Rep.quotientToInvariants M S₂)).V ≃ₗ[k]
      (Rep.quotientToInvariants (Rep.res e.toMonoidHom M) S₁).V where
  toFun x := ⟨x.1, fun t => by
    have h1 : (t : K₁) ∈ S₂.comap e.toMonoidHom := hker ▸ t.2
    have ht : e (t : K₁) ∈ S₂ := Subgroup.mem_comap.mp h1
    exact x.2 ⟨e (t : K₁), ht⟩⟩
  invFun y := ⟨y.1, fun s => by
    obtain ⟨t, ht⟩ := e.surjective (s : K₂)
    have htS : (t : K₁) ∈ S₁ := by
      rw [hker]
      refine Subgroup.mem_comap.mpr ?_
      simp only [MulEquiv.coe_toMonoidHom, ht]; exact s.2
    have hy := y.2 ⟨t, htS⟩
    change M.ρ (s : K₂) (y : (Rep.quotientToInvariants (Rep.res e.toMonoidHom M) S₁).V).1 = _
    rw [← ht]
    exact hy⟩
  map_add' x y := Subtype.ext rfl
  map_smul' c x := Subtype.ext rfl
  left_inv x := Subtype.ext rfl
  right_inv y := Subtype.ext rfl

/-- **Generic `φ = refl` fixed-layer descent iso.**  For a group iso `e : K₁ ≃* K₂`,
a `K₂`-rep `M`, normal subgroups `S₂ ⊴ K₂`, `S₁ ⊴ K₁` with `S₁ = S₂.comap e`
(`hker`), and a compatible descended relabel `eQ : (K₁ ⧸ S₁) ≃* (K₂ ⧸ S₂)`
(`hcompat : eQ (mk z) = mk (e z)`), the pulled-back `S₂`-fixed layer of `M` is
identified with the `S₁`-fixed layer of `Rep.res e M`:

  `Rep.res eQ (Rep.quotientToInvariants M S₂) ≅ Rep.quotientToInvariants (Rep.res e M) S₁`,

by the identity on underlying `M`-vectors.  This is the `φ = refl` analogue of
`fixedRepCompatIso`, stated with `eQ`/`S₁` supplied explicitly so the honest
deflation core can instantiate it at `residualNonposHomQuotEquiv`/`q̄.ker`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — φ = refl descent of the coefficient iso to layers
noncomputable def fixedRepReflBridgeIso :
    Rep.res eQ.toMonoidHom (Rep.quotientToInvariants M
        S₂) ≅ Rep.quotientToInvariants (Rep.res e.toMonoidHom M) S₁ :=
  Rep.mkIso <| Representation.Equiv.mk
    (fixedRepReflBridgeLinearEquiv e M S₂ S₁ eQ hker) <| by
    intro g
    refine QuotientGroup.induction_on g fun a => ?_
    refine LinearMap.ext fun x => ?_
    apply Subtype.ext
    have hkey : eQ.toMonoidHom (QuotientGroup.mk a) = QuotientGroup.mk (e a) := hcompat a
    change ((Rep.quotientToInvariants M S₂).ρ (eQ.toMonoidHom (QuotientGroup.mk a)) x :
        (Rep.quotientToInvariants M S₂).V).1 = M.ρ (e a) ((x : (Rep.quotientToInvariants M S₂).V).1)
    rw [hkey]
    rfl

-- Transparent wrapper (`PORT_STANDARD.md` §5): `Rep.mkIso` of the known linear equivalence
-- `fixedRepReflBridgeLinearEquiv` (an iso relabel).  See
-- `dashboard/definitions/ClassFieldTheory.fixedRepReflBridgeIso.json`.
attribute [implicit_reducible] fixedRepReflBridgeIso

/-- Underlying-vector action of `fixedRepReflBridgeIso.hom`: the identity on `M`. -/
@[simp]
lemma fixedRepReflBridgeIso_hom_apply_coe
    (x : (Rep.res eQ.toMonoidHom (Rep.quotientToInvariants M S₂)).V) :
    (((fixedRepReflBridgeIso e M S₂ S₁ eQ hcompat hker).hom.hom x :
        (Rep.quotientToInvariants (Rep.res e.toMonoidHom M) S₁).V) : M) = (x : M) :=
  rfl

/-- Underlying-vector action of `fixedRepReflBridgeIso.inv`: the identity on `M`. -/
@[simp]
lemma fixedRepReflBridgeIso_inv_apply_coe
    (y : (Rep.quotientToInvariants (Rep.res e.toMonoidHom M) S₁).V) :
    (((fixedRepReflBridgeIso e M S₂ S₁ eQ hcompat hker).inv.hom y :
        (Rep.res eQ.toMonoidHom (Rep.quotientToInvariants M S₂)).V) : M) = (y : M) :=
  rfl

end GenericReflBridge

section CPRefl

/-- Canonical `Fintype` enumeration of a `Finite` group, for the Tate complexes of
`tateCP_inv_comp_refl_hom` (whose statement binds `[Finite H₁] [Finite H₂]`). -/
noncomputable local instance instFintypeOfFiniteHfixCFreeBridge (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

set_option backward.isDefEq.respectTransparency.types false in
/-- **`CP(e,φ).inv ≫ CP(e,refl).hom = map φ.inv`.**  For a fixed group iso `e` and
*any* coefficient iso `φ : res e B ≅ A`, composing the compatible-pair Tate iso's
inverse with the `φ = refl` compatible-pair Tate iso's forward map cancels the common
group-relabel leg and leaves the coefficient functoriality image of `φ.inv`.  Both
compatible-pair isos share the same relabel `relabelTateIso e B`, so it cancels; the
`refl` coefficient leg is the identity. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — CP(e,φ).inv ≫ CP(e,refl).hom = map φ.inv
lemma tateCP_inv_comp_refl_hom {k : Type u} [CommRing k]
    {H₁ H₂ : Type u} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (n : ℤ) :
    (tateCohomologyIsoOfCompatiblePair e φ n).inv
      ≫ (tateCohomologyIsoOfCompatiblePair e
          (Iso.refl (Rep.res e.toMonoidHom B)) n).hom
      = (_root_.tateCohomologyFunctor n).map φ.inv := by
  -- It suffices to show `CP(e,refl).hom = CP(e,φ).hom ≫ map φ.inv`, which is the
  -- coefficient-naturality square at `g = 𝟙 B`, `f_A = φ.inv` (`hcomp = φ.hom_inv_id`).
  rw [Iso.inv_comp_eq]
  have hnat := TateCohomology.tateCohomologyIsoOfCompatiblePair_naturality e φ
    (Iso.refl (Rep.res e.toMonoidHom B)) (𝟙 B) φ.inv
    (by rw [(Rep.resFunctor e.toMonoidHom).map_id]; simp) n
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at hnat
  exact hnat

end CPRefl

section Residual

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep.{0, 0, 0} ℤ G)

/-- **Honest (hfixC-free) `φ = refl` nonpos Hom-side residual bridge iso** (`φQ`
input to PURE `deflation_compatiblePair_naturality_general`).  For
`M = (ihom A^W).obj C^W`, `e = cofinalResidualQuotientEquiv W`,
`q̄ = cofinalNonposReducedQuot V W hVW`, it identifies the pulled-back
`quotOfQuot W V`-fixed layer of `M` with the `q̄.ker`-fixed layer of `res e M`:

  `res (residualNonposHomQuotEquiv V W hVW) (Rep.quotientToInvariants M (quotOfQuot W V))
      ≅ Rep.quotientToInvariants (res e M) q̄.ker`,

identity on underlying `M`-vectors.  Built by the generic `fixedRepReflBridgeIso`
at `eQ = residualNonposHomQuotEquiv` (group-descent `fun _ => rfl`) and the kernel
identification `residualNonposHomKer_eq_comap`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:inf-res (Prop. 1.29)
-- honest φ = refl nonpos Hom-side residual bridge iso
noncomputable def residualNonposHomBridgeIso (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    Rep.res (residualNonposHomQuotEquiv V W hVW).toMonoidHom
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
            (Rep.quotientToInvariants C (W : Subgroup G)))
          (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))) ≅
      Rep.quotientToInvariants (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
          ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
              (Rep.quotientToInvariants C (W : Subgroup G))))
        (cofinalNonposReducedQuot V W hVW).ker :=
  -- `hfixA` is part of port-source's interface (the honest STEP-B inputs); the bridge
  -- itself does not need it.
  have _ := hfixA
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  fixedRepReflBridgeIso (cofinalResidualQuotientEquiv W)
    ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
        (Rep.quotientToInvariants C (W : Subgroup G)))
    (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))
    (cofinalNonposReducedQuot V W hVW).ker
    (residualNonposHomQuotEquiv V W hVW)
    (fun _ => rfl)
    (residualNonposHomKer_eq_comap V W hVW)

-- Transparent wrapper (`PORT_STANDARD.md` §5): the generic `fixedRepReflBridgeIso` at fixed
-- arguments (two `letI` normality instances, the descent witness `rfl` and the kernel
-- identification).  See
-- `dashboard/definitions/ClassFieldTheory.residualNonposHomBridgeIso.json`.
attribute [implicit_reducible] residualNonposHomBridgeIso

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Underlying-vector action of `residualNonposHomBridgeIso.hom`: identity on `M`. -/
@[simp]
lemma residualNonposHomBridgeIso_hom_apply_coe (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G))
    (x : letI : (V : Subgroup G).Normal := V.isNormal'
         letI : (W : Subgroup G).Normal := W.isNormal'
         (Rep.res (residualNonposHomQuotEquiv V W hVW).toMonoidHom
           (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
               (Rep.quotientToInvariants C (W : Subgroup G)))
             (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G)))).V) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    ((((residualNonposHomBridgeIso A C V W hVW hfixA).hom.hom x :
        (Rep.quotientToInvariants (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
            ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
                (Rep.quotientToInvariants C (W : Subgroup G))))
          (cofinalNonposReducedQuot V W hVW).ker).V) :
        ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
            (Rep.quotientToInvariants C (W : Subgroup G))))) =
      (x : ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
          (Rep.quotientToInvariants C (W : Subgroup G)))) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Structural bridge lemma** reconciling `map (residualNonposHomLayerCompatMor)` with
`map (quotToInv q̄.ker |>.map collapse) ≫ CP(eQ, bridge).inv ≫ CP(eQ, refl).hom`, so the
honest deflation-core assembly (parent `…-3-B`) can consume PURE + POST.  Purely
structural: all underlying maps act as `collapse.hom` on the underlying `ihom`-vector
(the two CP legs act as identity-on-vectors, cancelled by `tateCP_inv_comp_refl_hom`
to `map bridge.inv`, whose vector action is the identity), so it reduces to the
`map`-functoriality identity `layerCompatMor = qk ≫ bridge.inv`, closed elementwise
(explicit-`hV2` ext) by `layerCompatMorOfTrivial_hom_apply_coe` and
`fixedRepReflBridgeIso_inv_apply_coe`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — honest nonpos Hom-side layer-compat bridge
theorem nonposHomHfixCFreeDeflBridge (i : ℤ) (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : Fintype ((G ⧸ (W : Subgroup G)) ⧸
        TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G)) := Fintype.ofFinite _
    letI : Fintype (((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) ⧸
          (cofinalNonposReducedQuot V W hVW).ker) := Fintype.ofFinite _
    (_root_.tateCohomologyFunctor i).map (residualNonposHomLayerCompatMor A C V W hVW hfixA)
      = (_root_.tateCohomologyFunctor i).map
            ((Rep.quotientToInvariantsFunctor (k := ℤ) (cofinalNonposReducedQuot V W hVW).ker).map
              (residualNonposHomCollapseCoeffMor A C V W hVW hfixA))
        ≫ (tateCohomologyIsoOfCompatiblePair (residualNonposHomQuotEquiv V W hVW)
            (residualNonposHomBridgeIso A C V W hVW hfixA) i).inv
        ≫ (tateCohomologyIsoOfCompatiblePair (residualNonposHomQuotEquiv V W hVW)
            (Iso.refl (Rep.res (residualNonposHomQuotEquiv V W hVW).toMonoidHom
              (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A
                  (W : Subgroup G))).obj (Rep.quotientToInvariants C (W : Subgroup G)))
                (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))))) i).hom := by
  have hcp := tateCP_inv_comp_refl_hom (residualNonposHomQuotEquiv V W hVW)
    (residualNonposHomBridgeIso A C V W hVW hfixA) i
  have hmor : residualNonposHomLayerCompatMor A C V W hVW hfixA
      = (Rep.quotientToInvariantsFunctor (k := ℤ) (cofinalNonposReducedQuot V W hVW).ker).map
          (residualNonposHomCollapseCoeffMor A C V W hVW hfixA)
        ≫ (residualNonposHomBridgeIso A C V W hVW hfixA).inv := by
    refine Rep.hom_ext (@Representation.IntertwiningMap.ext ℤ _ _ _ _ _ _ _
      (Rep.hV2 _) (Rep.hV2 _) _ _ _ _ ?_)
    refine @LinearMap.ext ℤ ℤ _ _ _ _ _ _ (Rep.hV2 _) (Rep.hV2 _) _ _ _ fun x => Subtype.ext ?_
    let : (V : Subgroup G).Normal := V.isNormal'
    let : (W : Subgroup G).Normal := W.isNormal'
    refine (layerCompatMorOfTrivial_hom_apply_coe _ _ _ _ _ _ _ x).trans ?_
    exact (fixedRepReflBridgeIso_inv_apply_coe (cofinalResidualQuotientEquiv W)
      ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
        (Rep.quotientToInvariants C (W : Subgroup G)))
      (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))
      (cofinalNonposReducedQuot V W hVW).ker (residualNonposHomQuotEquiv V W hVW)
      (fun _ => rfl) (residualNonposHomKer_eq_comap V W hVW)
      (((Rep.quotientToInvariantsFunctor (k := ℤ) (cofinalNonposReducedQuot V W hVW).ker).map
        (residualNonposHomCollapseCoeffMor A C V W hVW hfixA)).hom x)).symm
  rw [hmor]
  refine (CategoryTheory.Functor.map_comp _ _ _).trans ?_
  exact congrArg _ hcp.symm

end Residual

end ClassFieldTheory
