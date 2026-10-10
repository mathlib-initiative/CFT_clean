/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneShapiroReadOff



/-!
# Degree-`(-1)` Tate–Shapiro bridge: assembly of `shapiroNegOne_conj`

blueprint.tex `foundations:restr-complete` (Lemma 1.19), `foundations:tate-cor-res`
(Prop. 1.20).

This module discharges the degree-`(-1)` Shapiro/coind bridge lemma
`shapiroNegOne_conj`: the conjugated *inverse* of
`restrictedTateComplexHomologyIso A H (-1)` on the modified-homology presentation
`{}_{N}(-)/I(-)` equals the `Submodule.mapQ` induced by the Shapiro concentration
map `shapiroNegOneNormKer (Rep.res H.subtype A)`.

The proof is the **presentation-bridge** between the two ways the degree-`(-1)`
Tate–Shapiro map is presented:

* the abstract Tate side (`restrictedTateComplexHomologyIso = tateCohomologyCoindIso`,
  whose `.hom` factors as `homologyMap (coind bridge) ≫ homologyIsoOp ≫
  homologyMap (standard bridge)⁻¹` via `tateCohomologyCoindIso_hom_factors`), and
* the concrete Hom-complex read-off `shapiroNegOne_readOff`, which already
  identifies the conjugated `homologyMap (f.op)` — where `homologyMap (f.op) =
  homologyIsoOp.inv` (`homologyIsoOp_inv_eq_f`) — with the `mapQ`.

The two `modifiedHomologyZeroIsoTateNegOne` / `modifiedHomologyZeroIsoComplete…HomNegOne`
presentations differ exactly by the degree-`(-1)` homology maps of the two chain
bridges, recorded by `modifiedHomologyZeroIsoTateNegOne_comp_homologyMap`
(standard) and `modifiedHomologyZeroIsoTateNegOne_comp_homologyMap_coind`
(coinduced); substituting these turns the abstract goal into the concrete
read-off equation.

This declaration was moved out of `TateNegOneShapiro.lean` (which is upstream of
the read-off/comparison lemmas it needs) into this downstream module.
-/

@[expose] public section

open CategoryTheory Opposite
open TateCohomology


namespace ContinuousCohomology

universe u

variable {k : Type u} {G : Type u} [CommRing k] [Group G] [Finite G]
variable {H : Subgroup G} [Finite ↥H]

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/TateNormSnakeMorphism.lean`).
noncomputable local instance instFintypeOfFiniteShapiroConj (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

/-- **Generic `Iso`-algebra behind `shapiroNegOne_conj`** (seam-free, fully universally
quantified): if `tc = cc ≪≫ oo ≪≫ ss⁻¹`, `m1 ≪≫ ss = e1` and `mc ≪≫ cc = e2`, then the
conjugate `m1 ≪≫ tc⁻¹ ≪≫ mc⁻¹` is `e1 ≪≫ oo⁻¹ ≪≫ e2⁻¹`.  Performed on abstract isos so that no
defeq seam (`reshape`, `homologyFunctor.obj` vs `.homology`) between the transport iso and the
chain-bridge isos can block the `simp` normalisation; the consumer instantiates it at the
concrete isos, crossing the seam once by unification. -/
private lemma iso_conj_cancel_aux {P Q R T U V : ModuleCat.{u} k}
    (m1 : P ≅ Q) (mc : V ≅ R) (cc : R ≅ T) (oo : T ≅ U) (ss : Q ≅ U)
    (e1 : P ≅ U) (e2 : V ≅ T) (tc : R ≅ Q)
    (htc : tc = cc ≪≫ oo ≪≫ ss.symm) (he1 : m1 ≪≫ ss = e1) (he2 : mc ≪≫ cc = e2) :
    m1 ≪≫ tc.symm ≪≫ mc.symm = e1 ≪≫ oo.symm ≪≫ e2.symm := by
  subst htc he1 he2
  simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]

/-- **Degree-`(-1)` Shapiro/coind bridge lemma (conjugated `mapQ` form).**

The Shapiro / resolution-independence isomorphism `restrictedTateComplexHomologyIso
A H (-1)` (`= tateCohomologyCoindIso (Rep.res H.subtype A) (-1)`), read in the
*inverse* direction and conjugated through the modified-homology presentation
`modifiedHomologyZeroIsoTateNegOne`, is the `Submodule.mapQ` on the
norm-kernel / augmentation quotients induced by the concrete cycle-level Shapiro
concentration map `shapiroNegOneNormKer (Rep.res H.subtype A)`. -/
-- Length (~50 lines, half of them comments): necessary as an assembly — it names the five isos
-- (`S`, `C`, `O`, `fmap`, the Tate–Shapiro iso) and the three identities linking them, then does
-- the cancellation once.  The general part is already extracted (`iso_conj_cancel_aux`); what is
-- left is instantiation.  The strategy is not circular: it consumes `shapiroNegOne_readOff` and the
-- two presentation lemmas, all proved upstream.
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
theorem shapiroNegOne_conj (A : Rep k G) (H : Subgroup G) [Finite ↥H] :
    (modifiedHomologyZeroIsoTateNegOne (Rep.res H.subtype A)).hom ≫
        (restrictedTateComplexHomologyIso A H (-1)).inv ≫
        (modifiedHomologyZeroIsoTateNegOne
            (Rep.coind H.subtype (Rep.res H.subtype A))).inv =
      ModuleCat.ofHom (Submodule.mapQ
        ((Representation.Coinvariants.ker (Rep.res H.subtype A).ρ).comap
          (normKer (Rep.res H.subtype A)).subtype)
        ((Representation.Coinvariants.ker (Rep.coind H.subtype (Rep.res H.subtype A)).ρ).comap
          (normKer (Rep.coind H.subtype (Rep.res H.subtype A))).subtype)
        (shapiroNegOneNormKer (Rep.res H.subtype A))
        (shapiroNegOneNormKer_augmentation_le (Rep.res H.subtype A))) := by
  let : DecidableEq G := Classical.decEq G
  set B := Rep.res H.subtype A with hBdef
  -- The two presentation identities relating the abstract `modifiedHomologyZeroIsoTateNegOne`
  -- presentations to the concrete Hom-complex presentations, plus the concrete read-off.
  have hread := shapiroNegOne_readOff B
  -- The two presentation identities, coerced (by defeq) into the `homologyMapIso` shape whose
  -- endpoints use `HomologicalComplex.homology` — the *same* shape as the concrete presentations
  -- `M_CSH`/`M_CRH` and the read-off map `fmap`, so no `homologyFunctor.obj`-vs-`.homology` seam
  -- blocks the categorical cancellations below.
  set S := HomologicalComplex.homologyMapIso (tateComplexStandardHomIso B) (-1) with hS
  set C := HomologicalComplex.homologyMapIso (tateComplexCoindHomIso B) (-1) with hC
  have h1 : (modifiedHomologyZeroIsoTateNegOne B).hom ≫ S.hom
      = (modifiedHomologyZeroIsoCompleteStandardHomNegOne B).hom :=
    modifiedHomologyZeroIsoTateNegOne_comp_homologyMap B
  have h2 : (modifiedHomologyZeroIsoTateNegOne
        (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom ≫ C.hom
      = (modifiedHomologyZeroIsoCompleteRestrictedHomNegOne B).hom :=
    modifiedHomologyZeroIsoTateNegOne_comp_homologyMap_coind B
  set fmap := HomologicalComplex.homologyMap
      ((((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).map
        ((HomologicalComplex.opFunctor _ _).map (f (k := k) H).op)) (-1) with hfmap
  -- The abstract complete-resolution homology transport iso; `fmap = O.inv` (read-off direction).
  set O := CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
    (completeStandardResolutionRestricted (k := k) H) (completeStandardResolution k ↥H) (-1)
    with hO
  have hfmapO : fmap = O.inv := by rw [hfmap, hO]; exact homologyIsoOp_inv_eq_f (H := H) B
  -- The Tate–Shapiro iso is, *by definition* (`tateCohomologyCoindIso`), the threefold `Iso`
  -- composite `C ≪≫ O ≪≫ S.symm` (the `letI DecidableEq G := Classical.decEq G` matches the
  -- definition's, and `DecidableEq ↥H` is left to instance resolution on both sides).
  have htCCI : tateCohomologyCoindIso B (-1) = C ≪≫ O ≪≫ S.symm := by
    rw [hC, hO, hS]; rfl
  -- The two presentation identities, promoted to `Iso` equalities (so that all the categorical
  -- cancellations happen at the `Iso`-level, where the defeq seams between
  -- `(tateCohomologyFunctor _).obj` and `HomologicalComplex.homology` are confined inside the
  -- `Iso.trans` terms and never block a `rw`).
  have hiso1 : modifiedHomologyZeroIsoTateNegOne B ≪≫ S
      = modifiedHomologyZeroIsoCompleteStandardHomNegOne B := Iso.ext h1
  have hiso2 : (modifiedHomologyZeroIsoTateNegOne
        (Rep.coind H.subtype B : Rep.{u, u, u} k G)) ≪≫ C
      = modifiedHomologyZeroIsoCompleteRestrictedHomNegOne B := Iso.ext h2
  -- Instantiate at the concrete isos; the seam is crossed once here by unification.
  have hΦ := iso_conj_cancel_aux (modifiedHomologyZeroIsoTateNegOne B)
    (modifiedHomologyZeroIsoTateNegOne (Rep.coind H.subtype B : Rep.{u, u, u} k G)) C O S
    (modifiedHomologyZeroIsoCompleteStandardHomNegOne B)
    (modifiedHomologyZeroIsoCompleteRestrictedHomNegOne B)
    (tateCohomologyCoindIso B (-1)) htCCI hiso1 hiso2
  -- Extract the underlying morphism equality and assemble with the read-off.
  have heq := congrArg Iso.hom hΦ
  simp only [Iso.trans_hom, Iso.symm_hom] at heq
  rw [hfmapO] at hread
  exact heq.trans hread

end ContinuousCohomology
