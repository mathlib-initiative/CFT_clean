/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposResidualNTRecon

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNatDefl


/-!
# Coefficient transport for the nonpos cofinal Hom-side deflation clause `-3-1`

This module supplies **deliverable 2** (the coefficient transport iso `T`) of task
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-1-1`, the reconciliation prerequisite
of the nonpos cofinal coefficient clause `-3-1`
(`NakayamaTateNonposLayerNatural.lean`).

Deliverable 1 (the reduced-quotient surjection `q̄ : Q_V ↠ Q_W`) is already on
`main` as `cofinalNonposReducedQuot` / `cofinalNonposReducedQuot_surjective`
(`NakayamaTateNonposResidualNTRecon.lean`), obtained for `f : V ⟶ W`
(`V.obj ≤ W.obj`) by *swapping* the two subgroup arguments
(`cofinalNonposReducedQuot W.obj V.obj hVW : Q_{V.obj} ↠ Q_{W.obj}`).

The **fixed-representation** reconciliation isos
`res q̄ (Rep.quotientToInvariants (Rep.quotientToInvariants A W) N_W) ≅
Rep.quotientToInvariants (Rep.quotientToInvariants A V) N_V` (and likewise
for `C`) are exactly the landed positive-analogue isos `residualCoeffReconIsoA` /
`residualCoeffReconIsoC` (`CofinalLayerHomTNPosResidualNTRecon.lean`), specialised
to the cofinal reduction groups `U := W`, `K := V`.  What is genuinely new here is
lifting them to the **internal-hom** coefficient `ihom(-,-)` through the
`res`/`ihom` reconciliation `resIhomIso`.

## Main results

* `ClassFieldTheory.ihomPreIso` — for an iso `e : X ≅ Y` in a monoidal-closed
  category, the induced iso `(ihom Y).obj Z ≅ (ihom X).obj Z` from
  `MonoidalClosed.pre` (contravariance of the internal hom in its first argument).
* `ClassFieldTheory.cofinalNonposCoeffTransport` (`T`) — the `Rep ℤ Q_V`-iso
  `ihom (Rep.quotientToInvariants A^V N_V) (Rep.quotientToInvariants C^V N_V) ≅
     ihom (res q̄ (Rep.quotientToInvariants A^W N_W)) (res q̄ (Rep.quotientToInvariants C^W N_W))`,
  built from `residualCoeffReconIsoA`/`residualCoeffReconIsoC` and the internal-hom
  functoriality.
* `ClassFieldTheory.cofinalNonposCoeffTransportTate` (`T_V`) — the Tate-layer
  transport `(tateCohomologyFunctor i).mapIso T` of `T`, an iso of `Ĥⁱ`-layers over
  `Q_V`; the coefficient-transport factor the deliverable-3 reconciliation and the
  `-3-1` clause commute through.

Deliverable 3 (the underlying-morphism reconciliation lemma equating the
`tateProfiniteTransition` Hom-side deflation with `finiteHeartHomDeflation` over
`q̄`) REMAINS OPEN on task `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-1-1`; its
faithful *statement* is currently blocked by a `whnf` elaboration wall on the
ascribed `Rep.res (cofinalNonposReducedQuot …)` coefficient types (see the note on
`cofinalNonposCoeffTransportTate` below and the task `notes:`).  This session
exposes the Tate-layer transport `T_V` (`cofinalNonposCoeffTransportTate`) that the
reconciliation and `-3-1` consume.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Rep

namespace ClassFieldTheory

open ContinuousCohomology (IsFixedBy)

/-- **Contravariant internal-hom transport of an iso.** For an iso `e : X ≅ Y` in
a monoidal-closed category, `MonoidalClosed.pre` provides the natural map
`ihom Y ⟶ ihom X`; because `e` is an iso this assembles into an iso of internal
homs at any fixed second argument `Z`.  This is the `.symm`-free packaging used to
transport the internal-hom coefficient along the first-argument reconciliation. -/
-- `@[implicit_reducible]`: transparent wrapper, the iso of the two known maps
-- `(MonoidalClosed.pre e.hom).app Z` / `(MonoidalClosed.pre e.inv).app Z`
-- (PORT_STANDARD.md rule 2).
@[implicit_reducible] noncomputable def ihomPreIso {C : Type*} [Category C] [MonoidalCategory C]
    [MonoidalClosed C] {X Y : C} (e : X ≅ Y) (Z : C) :
    (ihom Y).obj Z ≅ (ihom X).obj Z where
  hom := (MonoidalClosed.pre e.hom).app Z
  inv := (MonoidalClosed.pre e.inv).app Z
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.inv_hom_id,
      MonoidalClosed.pre_id]
    rfl
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.hom_inv_id,
      MonoidalClosed.pre_id]
    rfl

section IhomActionLemmas

variable {k : Type} [CommRing k] {G0 : Type} [Group G0]

/-- **Action of `MonoidalClosed.pre` on a `Rep` internal-hom vector.**  For
`f : B ⟶ A` in `Rep k G0`, the precomposition natural transformation
`MonoidalClosed.pre f` acts on an internal-hom vector `g : A →ₗ[k] X` at the
second argument `X` by *precomposition* with the underlying map of `f`:
`((pre f).app X) g = g ∘ₗ f`.  Proved from the abstract counit compatibility
`id_tensor_pre_app_comp_ev` evaluated at `b ⊗ₜ g`, which reads exactly
`((pre f).app X g) b = g (f b)`.  This is the missing characterization lemma for
the first-argument (contravariant) internal-hom transport used throughout the
nonpos Hom-side residual layer. -/
-- blueprint.tex tn:nakayama-tate (Hom form) — action of MonoidalClosed.pre on ihom vectors
lemma pre_app_hom_apply {A B X : Rep k G0} (f : B ⟶ A)
    (g : A.V →ₗ[k] X.V) (b : B.V) :
    (show B.V →ₗ[k] X.V from ((MonoidalClosed.pre f).app X).hom g) b
      = g (f.hom.toLinearMap b) := by
  have key := MonoidalClosed.id_tensor_pre_app_comp_ev f X
  have h2 := ConcreteCategory.congr_hom key (b ⊗ₜ[k] (show ((ihom A).obj X).V from g))
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Rep.hom_whiskerLeft, Rep.hom_whiskerRight] at h2
  exact h2

/-- **Action of `ihomPreIso` on a vector** (pointwise): the contravariant
internal-hom transport `ihomPreIso e Z` (built from `MonoidalClosed.pre e.hom`)
precomposes with `e.hom`. -/
-- blueprint.tex tn:nakayama-tate (Hom form) — ihomPreIso action on vectors
lemma ihomPreIso_hom_hom_apply {X Y : Rep k G0} (e : X ≅ Y) (Z : Rep k G0)
    (g : Y.V →ₗ[k] Z.V) (x : X.V) :
    (show X.V →ₗ[k] Z.V from (ihomPreIso e Z).hom.hom g) x
      = g (e.hom.hom.toLinearMap x) :=
  pre_app_hom_apply e.hom g x

/-- `ihomPreIso_hom_hom_apply` stated at the goal spelling consumers meet: the source vector lives
in the `Rep.ihom`-spelled carrier, and no `show … from` cast, so plain `rw` matches where the
`CategoryTheory.ihom`-spelled form needs `erw`. -/
-- blueprint.tex tn:nakayama-tate (Hom form) — ihomPreIso action on vectors
lemma ihomPreIso_hom_hom_apply_ihom {X Y : Rep k G0} (e : X ≅ Y) (Z : Rep k G0)
    (g : ((Rep.ihom Y).obj Z).V) (x : X.V) :
    DFunLike.coe (F := X.V →ₗ[k] Z.V)
        (Rep.Hom.hom (A := (Rep.ihom Y).obj Z) (B := (ihom X).obj Z) (ihomPreIso e Z).hom g) x
      = DFunLike.coe (F := Y.V →ₗ[k] Z.V) g (e.hom.hom.toLinearMap x) :=
  ihomPreIso_hom_hom_apply e Z g x

/-- **Action of `(Rep.ihom X).mapIso` on a vector** (pointwise): the covariant
internal-hom transport postcomposes with `g.hom`.  Definitional (`Rep.ihom.map` is
`LinearMap.llcomp`). -/
-- blueprint.tex tn:nakayama-tate (Hom form) — Rep.ihom.mapIso action on vectors
lemma ihom_mapIso_hom_hom_apply {X Y Z : Rep k G0} (g : Y ≅ Z)
    (h : X.V →ₗ[k] Y.V) (x : X.V) :
    (show X.V →ₗ[k] Z.V from ((Rep.ihom X).mapIso g).hom.hom h) x
      = g.hom.hom.toLinearMap (h x) :=
  rfl

/-- **Junction between Mathlib's two internal-hom spellings on `Rep`.**  The bundled
`Rep.ihom X` is, by the `MonoidalClosed (Rep k G0)` instance, the right adjoint
`ihom X`; rewriting with this lemma moves a `Rep.ihom`-spelled goal onto the
`CategoryTheory.ihom` carrier where `MonoidalClosed.pre_naturality` and
`Functor.map_comp` are stated, so plain `rw`/`simp` traverse the gap. -/
-- blueprint.tex tn:nakayama-tate (Hom form) — the internal hom of `Rep` (spelling junction)
lemma rep_ihom_eq_ihom (X : Rep k G0) : Rep.ihom X = ihom X :=
  rfl

end IhomActionLemmas

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Deliverable 2: the coefficient transport iso `T`.**

For trivializing layers `V ≤ W` (`hVW : (V : Subgroup G) ≤ (W : Subgroup G)`) with
`A` and `C` both fixed by `W` (`hfixA : IsFixedBy A W`, `hfixC : IsFixedBy C W`),
the internal-hom coefficient over `Q_V = (G ⧸ V) ⧸ N_V` built from the `V`-native
residual fixed reps is isomorphic, over the *same* group `Q_V`, to the `Rep.res q̄`
of the `W`-native internal-hom coefficient, where `q̄ = cofinalNonposReducedQuot W V
hVW : Q_V ↠ Q_W`.

It is assembled from the fixed-rep reconciliations `residualCoeffReconIsoA` (A-side,
used contravariantly through `ihomPreIso`) and `residualCoeffReconIsoC` (C-side,
used covariantly through `(ihom _).mapIso`).  Both reconciliations are the identity
on underlying vectors of `A`/`C`, so `T` is the internal-hom conjugation by those
identities — the deflation analogue of the positive `residualCoeffReconIso` lifted
to `ihom`, cousin of `resIhomIso`. -/
-- blueprint.tex tn:nakayama-tate (Hom form); foundations:inf-res (Prop. 1.29)
-- coefficient transport iso T over Q_V for the nonpos cofinal deflation clause
-- `@[implicit_reducible]`: a transparent wrapper (a `≪≫` composite of `mapIso` and `ihomPreIso`),
-- so consumers see through it at `.implicit` (PORT_STANDARD rule 3).
@[implicit_reducible]
noncomputable def cofinalNonposCoeffTransport (A C : Rep ℤ G)
    (V W : OpenNormalSubgroup G)
    (hVW : (V : Subgroup G) ≤ (W : Subgroup G))
    (hfixA : IsFixedBy A (W : Subgroup G)) (hfixC : IsFixedBy C (W : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
    (Rep.ihom
        (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) ≅
      (Rep.ihom
        (Rep.res (cofinalNonposReducedQuot W V hVW)
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G))
            ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))))).obj
        (Rep.res (cofinalNonposReducedQuot W V hVW)
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
            ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))) :=
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
  -- `reconA : res q̄ A^W ≅ A^V`, `reconC : res q̄ C^W ≅ C^V`
  ((Rep.ihom
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).mapIso
        (residualCoeffReconIsoC C W V hVW hfixC).symm) ≪≫
    ihomPreIso (residualCoeffReconIsoA A W V hVW hfixA)
      (Rep.res (cofinalNonposReducedQuot W V hVW)
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
          ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))))

/-- **Deliverable 2 (Tate-layer transport of `T`).**  The `Multiplicative`
cohomology-layer transport `(tateCohomologyFunctor i).mapIso T` of the coefficient
transport iso `cofinalNonposCoeffTransport`, packaged as a `MulEquiv` on the
`Multiplicative` Tate layers over `Q_V`.  This is the `T_V` factor the coefficient
clause `-3-1` (and the deliverable-3 reconciliation below) commutes through: it
sends the `V`-native internal-hom coefficient's Tate layer to the `res q̄`
(`W`-native) internal-hom coefficient's Tate layer, both over `Q_V`.

Parametrised for a morphism `f : V ⟶ W` of `(trivializingProperty A).FullSubcategory`
(so `hVW : V.obj ≤ W.obj`), with `q̄ = cofinalNonposReducedQuot W.obj V.obj hVW :
Q_V ↠ Q_W`; carries `hfixC : IsFixedBy C W.obj` (the trivial-action hypothesis of
the C-side reconciliation, supplied by the consumer exactly as in the pos analogue
`coeffTransportMulEquiv`).  Constructed exactly as `cofinalLayerCoeffEquiv`: the
`tateCohomologyFunctor i`-`mapIso` of a `Rep`-iso, read as an additive—hence
multiplicative—group isomorphism. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, Tate-layer coeff transport T_V)
-- NOTE (elaboration): the return type is intentionally left to be *inferred* from
-- the body.  Ascribing it explicitly (either as a `≅` or as a `MulEquiv` through
-- `.toLinearEquiv.toAddEquiv.toMultiplicative`) forces an ascribed-vs-inferred
-- `whnf` on the nested `Rep.res (cofinalNonposReducedQuot …)` coefficient objects
-- (`cofinalNonposReducedQuot` is a reducible `abbrev`), which times out even at
-- 800000 heartbeats (ELABORATION.md technique: drop the ascription so the type is
-- carried from the cheap elaboration of `mapIso` itself).  Its inferred type is
-- `(tateCohomologyFunctor i).obj (ihom A^V C^V) ≅ (tateCohomologyFunctor i).obj
-- (ihom (res q̄ A^W) (res q̄ C^W))` over `Q_V`; downstream (`-3-1`, deliverable 3)
-- consumes it through `.hom`/`.toLinearEquiv` (or `AddEquiv.toMultiplicative` of the
-- latter) as the `T_V` transport factor.
-- `@[implicit_reducible]`: a transparent wrapper (the `tateCohomologyFunctor i`-`mapIso` of
-- `cofinalNonposCoeffTransport`), unfolded by consumers' `simp only` sets (PORT_STANDARD rule 3).
@[implicit_reducible]
noncomputable def cofinalNonposCoeffTransportTate (A C : Rep ℤ G)
    (i : ℤ) (V W : OpenNormalSubgroup G)
    (hVW : (V : Subgroup G) ≤ (W : Subgroup G))
    (hfixA : IsFixedBy A (W : Subgroup G))
    (hfixC : IsFixedBy C (W : Subgroup G)) :=
  (_root_.tateCohomologyFunctor i).mapIso
    (cofinalNonposCoeffTransport A C V W hVW hfixA hfixC)

omit [TotallyDisconnectedSpace G] in
/-- `rfl`-unfolding of `cofinalNonposCoeffTransportTate` as the `(tateCohomologyFunctor i)`
`mapIso` of `cofinalNonposCoeffTransport`.  Lets the residual assembly rewrite the
def-form transport in its goal into the `mapIso` form consumed by the generic
`tateHomTransport_bridge` (so the two match syntactically, avoiding an expensive
def-vs-`mapIso` `whnf` in the final `exact`). -/
theorem cofinalNonposCoeffTransportTate_eq (A C : Rep ℤ G)
    (i : ℤ) (V W : OpenNormalSubgroup G)
    (hVW : (V : Subgroup G) ≤ (W : Subgroup G))
    (hfixA : IsFixedBy A (W : Subgroup G))
    (hfixC : IsFixedBy C (W : Subgroup G)) :
    cofinalNonposCoeffTransportTate A C i V W hVW hfixA hfixC
      = (_root_.tateCohomologyFunctor i).mapIso
          (cofinalNonposCoeffTransport A C V W hVW hfixA hfixC) := rfl

end ClassFieldTheory
