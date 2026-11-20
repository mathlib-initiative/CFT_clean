/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomLayerReducedInflation


/-!
# Reconciliation infrastructure for the residual clause `-3-3` (surjectivity of `q̄`)

The residual clause of the cofinal Hom-side positive-degree naturality square
(`class-formations-…-3-3`) applies
`ClassFieldTheory.nakayamaTatePontryaginEquiv_inflation_naturality` at the
reduced quotient surjection `q̄`.  That tool requires `hπ : Function.Surjective π`.

This module supplies the specialised surjectivity of the reduced quotient
`q̄ = homReducedQuot U K WU WK hUK hWUK`
(`ClassFieldTheory.HomLayerReducedInflation`).

## Main result

* `ClassFieldTheory.homReducedBase_surjective` — the base quotient surjection
  `G ⧸ W_K ↠ G ⧸ W_U` is surjective.
* `ClassFieldTheory.homReducedQuot_surjective` — the reduced quotient
  surjection `q̄ : Γ_K/N_K ↠ Γ_U/N_U` is surjective.
* `ClassFieldTheory.residualCoeffReconIso` — the (C) coefficient reconciliation
  iso `Rep.res q̄ ((M^U)^{N_U}) ≅ (M^K)^{N_K}`
  (`Rep.quotientToInvariants`) for a
  coefficient module `M` fixed by `U` (`IsFixedBy M U`), with the two named
  specialisations `residualCoeffReconIsoC` (C-side) and `residualCoeffReconIsoA`
  (A-side), plus the vector-identity compat lemma `residualCoeffReconIso_hom_coe`.

Because `homReducedBase` is `QuotientGroup.map (MonoidHom.id G)` — which sends
`mk a` to `mk a` and so is surjective — and `homReducedQuot` is the induced
`quotMap` of that base along the `N`-inclusion, surjectivity descends coordinate
by coordinate through the two quotient projections.
-/

@[expose] public section

open CategoryTheory Rep

namespace ClassFieldTheory

open ContinuousCohomology (IsDiscrete IsFixedBy)
open TateCohomology (quotMap quotInvariantsChange)

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Surjectivity of the base quotient map** `G ⧸ W_K ↠ G ⧸ W_U`.  The base map
`homReducedBase` sends `mk a` to `mk a`, so it hits every class in the target
`G ⧸ W_U` (whose classes are all of the form `mk a`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — surjectivity of the base quotient map
lemma homReducedBase_surjective (WU WK : OpenNormalSubgroup G)
    (hWUK : (WK : Subgroup G) ≤ (WU : Subgroup G)) :
    letI : (WU : Subgroup G).Normal := WU.isNormal'
    letI : (WK : Subgroup G).Normal := WK.isNormal'
    Function.Surjective (homReducedBase WU WK hWUK) := by
  let : (WU : Subgroup G).Normal := WU.isNormal'
  let : (WK : Subgroup G).Normal := WK.isNormal'
  intro y
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨QuotientGroup.mk a, rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Surjectivity of the reduced quotient surjection** `q̄ : Γ_K/N_K ↠ Γ_U/N_U`.

The tool `nakayamaTatePontryaginEquiv_inflation_naturality` (`-4-1-2`) requires the
change-of-quotient map to be surjective; this is that hypothesis for the reduced
quotient `q̄ = homReducedQuot U K WU WK hUK hWUK` used by the residual clause. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — surjectivity of the reduced quotient q̄
lemma homReducedQuot_surjective (U K WU WK : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (hWUK : (WK : Subgroup G) ≤ (WU : Subgroup G)) :
    letI : (WU : Subgroup G).Normal := WU.isNormal'
    letI : (WK : Subgroup G).Normal := WK.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    Function.Surjective (homReducedQuot U K WU WK hUK hWUK) := by
  let : (WU : Subgroup G).Normal := WU.isNormal'
  let : (WK : Subgroup G).Normal := WK.isNormal'
  let : ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))).Normal :=
    Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
  intro z
  -- `z` is `mk w` for some `w : G ⧸ W_U`, and `w` is `mk a` for some `a : G`.
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective w
  -- The class of `mk (mk a) : Γ_K/N_K` maps to `mk (mk a) : Γ_U/N_U` on the nose.
  exact ⟨QuotientGroup.mk (QuotientGroup.mk a), rfl⟩

/-!
## (C) Coefficient reconciliation isos over `Q_K = (G ⧸ K) ⧸ N_K`

With the cofinal reduction groups `W_U = U`, `W_K = K`, the residual subgroups are
`N_U = U.map (mk' U) = ⊥` and `N_K = K.map (mk' K) = ⊥` (the image of a subgroup
under its own quotient map is trivial: `mk' W w = 1` for `w ∈ W`).  Hence the outer
`quotientToInvariants`-layer over `N_U` / `N_K` is trivial (every vector is fixed).

Moreover, when the coefficient module `M` is **fixed by `U`** (`IsFixedBy M U`,
which holds in the residual clause because the reduction group trivialises the
action — this is exactly the hypothesis `homReducedCoeffStep` carries), we have
`M^U = M^K = M` as invariant submodules, so `Rep.res q̄` of the U-side residual
layer identifies with the K-side residual layer.  This is the (C) coefficient
reconciliation iso.

**Faithfulness note (route finding).**  Without the hypothesis `IsFixedBy M U`
the stated iso is *false*: in general `M^U ⊊ M^K` (since `K ≤ U`), and
`Rep.res q̄` never changes the underlying module, so the two sides have different
underlying modules `M^U` vs `M^K`.  The `IsFixedBy M U` hypothesis (present for
every coefficient of the residual clause, cf. `homReducedCoeffStep`'s `hfixU`) is
what makes both collapse to `M` and the iso hold. -/

section ResidualCoeffRecon

variable {k : Type} [CommRing k] {H : Type} [Group H]

/-- Every vector of `M^W` is fixed by `N = W.map (mk' W)`: `N = ⊥` because
`mk' W w = 1` for `w ∈ W`, so the induced `G ⧸ W`-action of any `n ∈ N` is the
identity. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — residual subgroup N = W.map(mk' W) is trivial
lemma mem_invariants_mapMk' (M : Rep k H) (W : Subgroup H) [W.Normal]
    (y : (Rep.quotientToInvariants M W)) :
    y ∈ Representation.invariants
      ((Rep.quotientToInvariants M W).ρ.comp ((W.map (QuotientGroup.mk' W)).subtype)) := by
  intro s
  obtain ⟨w, hw, hwv⟩ := s.property
  have hs1 : (s.val : H ⧸ W) = 1 := by
    rw [← hwv, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hw
  change (Rep.quotientToInvariants M W).ρ s.val y = y
  rw [hs1, map_one]; rfl

/-- The underlying linear identification of the (C) coefficient reconciliation:
`(M^U)^{N_U} ≃ₗ (M^K)^{N_K}` (identity on underlying vectors of `M`), for `K ≤ U`
and `M` fixed by `U`.  Stated generically over the ground ring `k` (as with
`resFixedTrivIso`/`resIhomIso`) to keep the `Rep k` module instances unambiguous
and avoid the `AddCommGroup.toIntModule`-vs-`LinearMap.module` diamond at `k = ℤ`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — residual coefficient linear identification
noncomputable def residualCoeffReconLinearEquiv (M : Rep k H) (U K : Subgroup H)
    [U.Normal] [K.Normal] (hUK : K ≤ U) (hfix : IsFixedBy M U) :
    Representation.invariants
        ((Rep.quotientToInvariants M U).ρ.comp ((U.map (QuotientGroup.mk' U)).subtype)) ≃ₗ[k]
      Representation.invariants
        ((Rep.quotientToInvariants M K).ρ.comp ((K.map (QuotientGroup.mk' K)).subtype)) where
  toFun x := ⟨⟨x.val.val, fun s => x.val.property ⟨s.val, hUK s.property⟩⟩,
    mem_invariants_mapMk' M K ⟨x.val.val, fun s => x.val.property ⟨s.val, hUK s.property⟩⟩⟩
  invFun y := ⟨⟨y.val.val, fun s => hfix y.val.val s.val s.property⟩,
    mem_invariants_mapMk' M U ⟨y.val.val, fun s => hfix y.val.val s.val s.property⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- The underlying **forward** linear map of the (C) coefficient reconciliation:
the invariant-submodule inclusion `(M^U)^{N_U} → (M^K)^{N_K}` (identity on
underlying vectors of `M`), for `K ≤ U`.  This is the `toFun` half of
`residualCoeffReconLinearEquiv`, which needs **only** `K ≤ U` and no
`IsFixedBy M U` hypothesis: for `K ≤ U` one has `M^U ⊆ M^K`, so a vector fixed
by `U` is a fortiori fixed by `K`, and the residual `N`-invariance is automatic
(`mem_invariants_mapMk'`).  The inverse direction genuinely needs `IsFixedBy M U`
(it does not exist when `M^U ⊊ M^K`), which is why the honest object is a
morphism, not an iso. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — forward residual coefficient inclusion
noncomputable def residualCoeffReconLinearMap (M : Rep k H) (U K : Subgroup H)
    [U.Normal] [K.Normal] (hUK : K ≤ U) :
    Representation.invariants
        ((Rep.quotientToInvariants M U).ρ.comp ((U.map (QuotientGroup.mk' U)).subtype)) →ₗ[k]
      Representation.invariants
        ((Rep.quotientToInvariants M K).ρ.comp ((K.map (QuotientGroup.mk' K)).subtype)) where
  toFun x := ⟨⟨x.val.val, fun s => x.val.property ⟨s.val, hUK s.property⟩⟩,
    mem_invariants_mapMk' M K ⟨x.val.val, fun s => x.val.property ⟨s.val, hUK s.property⟩⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end ResidualCoeffRecon

/-- **(C) coefficient reconciliation iso** over `Q_K = (G ⧸ K) ⧸ N_K`.

For a coefficient module `M` fixed by `U` (`IsFixedBy M U`), the `Rep.res` along
the reduced quotient `q̄ = homReducedQuot U K U K hUK hUK` of the U-side residual
layer `(M^U)^{N_U}` is isomorphic to the K-side residual layer `(M^K)^{N_K}`,
with `N_U = U.map (mk' U)`, `N_K = K.map (mk' K)`.

The underlying linear map is `residualCoeffReconLinearEquiv` (identity on vectors
of `M`); equivariance over `Q_K` reduces, via `q̄ (⟦⟦a⟧⟧) = ⟦⟦a⟧⟧` and
`ofQuotient_coe_apply`, to `M.ρ a = M.ρ a` at the bottom `M.V` level. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); tn:nakayama-tate (Hom form)
-- residual coefficient reconciliation iso
noncomputable def residualCoeffReconIso {k : Type} [CommRing k] (M : Rep k G)
    (U K : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G)) (hfix : IsFixedBy M (U : Subgroup G)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (homReducedQuot U K U K hUK hUK)
        (Rep.quotientToInvariants (Rep.quotientToInvariants M (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) ≅
      Rep.quotientToInvariants (Rep.quotientToInvariants M (K : Subgroup G))
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))) :=
  letI : (U : Subgroup G).Normal := U.isNormal'
  letI : (K : Subgroup G).Normal := K.isNormal'
  letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
    Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
  Rep.mkIso <| Representation.Equiv.mk
    (residualCoeffReconLinearEquiv M (U : Subgroup G) (K : Subgroup G) hUK hfix) <| by
    intro g
    refine LinearMap.ext fun x => ?_
    refine QuotientGroup.induction_on g fun h => ?_
    refine QuotientGroup.induction_on h fun a => ?_
    apply Subtype.ext
    apply Subtype.ext
    rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Compat / naturality lemma** pinning the `.hom` of the (C) reconciliation iso
to the underlying-vector identity, matching the coefficient morphisms
`homReducedCoeffMap` / `quotInvariantsChange` (which are also the identity on
underlying vectors of `M`).  This is the identification `-3-3-3` transports the
`-4-1-2` conclusion along: the `Rep.res q̄` residual layer maps to the K-native
residual layer by the identity on vectors of `M`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — residual coeff recon iso is vector-identity
@[simp] lemma residualCoeffReconIso_hom_coe {k : Type} [CommRing k] (M : Rep k G)
    (U K : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G)) (hfix : IsFixedBy M (U : Subgroup G))
    (x : (letI : (U : Subgroup G).Normal := U.isNormal'
          letI : (K : Subgroup G).Normal := K.isNormal'
          letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
            Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
          Rep.res (homReducedQuot U K U K hUK hUK)
            (Rep.quotientToInvariants (Rep.quotientToInvariants M (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    ((((residualCoeffReconIso M U K hUK hfix).hom.hom x).val
        : (Rep.quotientToInvariants M (K : Subgroup G))).val : M)
      = ((x.val : (Rep.quotientToInvariants M (U : Subgroup G))).val : M) :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Compat lemma (inverse)** pinning the `.inv` of the (C) reconciliation iso to the
underlying-vector identity, the inverse counterpart of `residualCoeffReconIso_hom_coe`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — residual coeff recon iso inverse: vector-id
lemma residualCoeffReconIso_inv_coe {k : Type} [CommRing k] (M : Rep k G)
    (U K : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G)) (hfix : IsFixedBy M (U : Subgroup G))
    (y : (letI : (K : Subgroup G).Normal := K.isNormal'
          letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
            Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
          Rep.quotientToInvariants (Rep.quotientToInvariants M (K : Subgroup G))
            ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    ((((residualCoeffReconIso M U K hUK hfix).inv.hom y).val
        : (Rep.quotientToInvariants M (U : Subgroup G))).val : M)
      = ((y.val : (Rep.quotientToInvariants M (K : Subgroup G))).val : M) :=
  rfl

/-- **(C-side) coefficient reconciliation iso** for the class module `C`:
`Rep.res q̄ ((C^U)^{N_U}) ≅ (C^K)^{N_K}`
  (`Rep.quotientToInvariants`). -/
-- blueprint.tex tn:nakayama-tate (Hom form) — C-side residual coefficient reconciliation
-- `@[implicit_reducible]`: a transparent wrapper (an alias of `residualCoeffReconIso`), so
-- consumers see through it at `.implicit` (PORT_STANDARD rule 3).
@[implicit_reducible]
noncomputable def residualCoeffReconIsoC (C : Rep ℤ G) (U K : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G)) (hfix : IsFixedBy C (U : Subgroup G)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (homReducedQuot U K U K hUK hUK)
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) ≅
      Rep.quotientToInvariants (Rep.quotientToInvariants C (K : Subgroup G))
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))) :=
  residualCoeffReconIso C U K hUK hfix

/-- **Forward (C) coefficient reconciliation MORPHISM** over `Q_K = (G ⁄ K) ⁄ N_K`.

The honest, `IsFixedBy`-free counterpart of `residualCoeffReconIso`: for `K ≤ U`
(only), the `Rep.res` along the reduced quotient `q̄ = homReducedQuot U K U K hUK hUK`
of the U-side residual layer `(M^U)^{N_U}` maps to the K-side residual layer
`(M^K)^{N_K}` by the invariant-submodule **inclusion** `M^U ↪ M^K` (identity on
vectors of `M`).  Unlike the iso this needs no `IsFixedBy M U`: for `K ≤ U` one has
`M^U ⊆ M^K`, and `Rep.res q̄` never changes underlying modules, so the forward
map is well defined and equivariant.  (There is no honest inverse in general, since
`M^U ⊊ M^K` for a genuine class module.)

The underlying linear map is `residualCoeffReconLinearMap`; equivariance over `Q_K`
reduces, via `q̄ (⟦⟦a⟧⟧) = ⟦⟦a⟧⟧` and `ofQuotient_coe_apply`, to `M.ρ a = M.ρ a` at
the bottom `M.V` level, exactly as for the iso. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); tn:nakayama-tate (Hom form)
-- honest forward residual coefficient reconciliation morphism (only K ≤ U, no hfix)
noncomputable def residualCoeffReconMorphism {k : Type} [CommRing k] (M : Rep k G)
    (U K : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (homReducedQuot U K U K hUK hUK)
        (Rep.quotientToInvariants (Rep.quotientToInvariants M (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) ⟶
      Rep.quotientToInvariants (Rep.quotientToInvariants M (K : Subgroup G))
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))) :=
  letI : (U : Subgroup G).Normal := U.isNormal'
  letI : (K : Subgroup G).Normal := K.isNormal'
  letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
    Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (residualCoeffReconLinearMap M (U : Subgroup G) (K : Subgroup G) hUK) <| by
    intro g x
    refine QuotientGroup.induction_on g fun h => ?_
    refine QuotientGroup.induction_on h fun a => ?_
    apply Subtype.ext
    apply Subtype.ext
    rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Compat lemma** pinning the `.hom` of the forward (C) reconciliation morphism
to the underlying-vector identity, mirroring `residualCoeffReconIso_hom_coe`: the
residual layer maps to the K-native residual layer by the identity on vectors of
`M`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
-- forward residual coeff recon morphism is vector-identity
@[simp] lemma residualCoeffReconMorphism_hom_coe {k : Type} [CommRing k] (M : Rep k G)
    (U K : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (x : (letI : (U : Subgroup G).Normal := U.isNormal'
          letI : (K : Subgroup G).Normal := K.isNormal'
          letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
            Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
          Rep.res (homReducedQuot U K U K hUK hUK)
            (Rep.quotientToInvariants (Rep.quotientToInvariants M (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    ((((residualCoeffReconMorphism M U K hUK).hom x).val
        : (Rep.quotientToInvariants M (K : Subgroup G))).val : M)
      = ((x.val : (Rep.quotientToInvariants M (U : Subgroup G))).val : M) :=
  rfl

/-- **(C-side) forward coefficient reconciliation MORPHISM** for the class module `C`:
`Rep.res q̄ ((C^U)^{N_U}) ⟶ (C^K)^{N_K}`
  (`Rep.quotientToInvariants`), carrying
**only** `K ≤ U` (no `IsFixedBy C U`).  This is the honest replacement for
`residualCoeffReconIsoC`, whose invertibility is false for a genuine class module
`C` (where `C^U ⊊ C^K`). -/
-- blueprint.tex tn:nakayama-tate (Hom form) — C-side honest forward residual coefficient morphism
noncomputable def residualCoeffReconMorphismC (C : Rep ℤ G) (U K : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (homReducedQuot U K U K hUK hUK)
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) ⟶
      Rep.quotientToInvariants (Rep.quotientToInvariants C (K : Subgroup G))
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))) :=
  residualCoeffReconMorphism C U K hUK

-- Transparent wrapper: tagged so consumers see through it at `.implicit` transparency
-- (PORT_STANDARD.md §3 rule 3).
attribute [implicit_reducible] residualCoeffReconMorphismC

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Compat lemma** for the C-side forward reconciliation morphism, pinning its
`.hom` to the underlying-vector identity (mirrors `residualCoeffReconIso_hom_coe`
and `residualCoeffReconMorphism_hom_coe`). -/
-- blueprint.tex tn:nakayama-tate (Hom form)
-- C-side forward residual coeff morphism is vector-identity
@[simp] lemma residualCoeffReconMorphismC_hom_coe (C : Rep ℤ G)
    (U K : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (x : (letI : (U : Subgroup G).Normal := U.isNormal'
          letI : (K : Subgroup G).Normal := K.isNormal'
          letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
            Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
          Rep.res (homReducedQuot U K U K hUK hUK)
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    ((((residualCoeffReconMorphismC C U K hUK).hom x).val
        : (Rep.quotientToInvariants C (K : Subgroup G))).val : C)
      = ((x.val : (Rep.quotientToInvariants C (U : Subgroup G))).val : C) :=
  rfl

/-- **(A-side) coefficient reconciliation iso** for the class module `A`:
`Rep.res q̄ ((A^U)^{N_U}) ≅ (A^K)^{N_K}`
  (`Rep.quotientToInvariants`). -/
-- blueprint.tex tn:nakayama-tate (dual form) — A-side residual coefficient reconciliation
@[implicit_reducible]
noncomputable def residualCoeffReconIsoA (A : Rep ℤ G) (U K : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G)) (hfix : IsFixedBy A (U : Subgroup G)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (homReducedQuot U K U K hUK hUK)
        (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) ≅
      Rep.quotientToInvariants (Rep.quotientToInvariants A (K : Subgroup G))
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))) :=
  residualCoeffReconIso A U K hUK hfix

end ClassFieldTheory
