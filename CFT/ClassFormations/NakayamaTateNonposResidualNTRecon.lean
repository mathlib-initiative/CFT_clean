/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.CofinalLayerHomTNPosResidualNTRecon
import CFT.ProfiniteCohomology.FiniteLayers
import CFT.ProfiniteCohomology.LayerShortExact
import CFT.ClassFormations.FiniteNakayamaTatePontryaginNatDefl

/-!
# Reconciliation infrastructure for the nonpos residual clause `-3-2` (`i ≤ 0`)

The residual clause of the cofinal Hom-side **nonpositive-degree** naturality
square (`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-2`) applies the landed nonpos
**deflation** tool
`CFT.ClassFormations.nakayamaTatePontryaginEquiv_deflation_naturality`
(`FiniteNakayamaTatePontryaginNatDefl.lean`) at the reduced quotient surjection
`q̄ : Q_W ↠ Q_V`.  That tool requires `hπ : Function.Surjective π`.

This module supplies the `i ≤ 0` mirror of the positive-degree infrastructure in
`CofinalLayerHomTNPosResidualNTRecon.lean` — deliverable **(A)** of task
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-2-1`.

Because the nonpositive residual quotient `q̄` is literally the same construction
as the positive one — the base map is `QuotientGroup.map (MonoidHom.id G)` and
`q̄` is its `quotMap` along the residual `N`-inclusion — the surjectivity of `q̄`
in the nonpos cofinal setting is a **direct instance** of the already-landed,
fully general `homReducedQuot_surjective`, specialised to the cofinal reduction
groups `W_V = V`, `W_W = W` (the reduction group of each trivializing layer is the
layer's own open normal subgroup).

## Main results

* `CFT.ClassFormations.cofinalNonposReducedQuot` — the reduced quotient surjection
  `q̄ : Q_W = (G ⧸ W) ⧸ N_W ↠ Q_V = (G ⧸ V) ⧸ N_V` used by the nonpos residual
  clause, namely `homReducedQuot V W V W hWV hWV` with `N_U = U.map (mk' U)`.
* `CFT.ClassFormations.cofinalNonposReducedQuot_surjective` — its surjectivity,
  the exact `hq̄` that `nakayamaTatePontryaginEquiv_deflation_naturality` needs at
  `π = q̄`.

Deliverable **(C)** — the degree-independent coefficient reconciliation isos
`Rep.res q̄ (fixedRep (fixedRep M V) N_V) ≅ fixedRep (fixedRep M W) N_W` — is
supplied by `cofinalNonposResCoeffIso` (with the C-side / A-side wrappers
`cofinalNonposResCCoeffIso` / `cofinalNonposResACoeffIso`); it is the work of
child `-3-2-1-2`.

## Deliverable (C): a note on the trivial-action hypothesis

The iso `Rep.res q̄ (fixedRep (fixedRep M V) N_V) ≅ fixedRep (fixedRep M W) N_W`
is **not** provable for an arbitrary coefficient `M`: on underlying vectors it is
the inclusion `M^V ↪ M^W` (which is an *equality* only when `V` — hence `W ≤ V` —
acts trivially), so it needs the hypothesis `hfix : IsFixedBy M V`.  This is
exactly the trivial-action hypothesis `hfixU : IsFixedBy A W_U` that the
coefficient morphism `homReducedCoeffStep` / `homReducedCoeffMap`
(`HomLayerReducedInflation.lean`) already carries, and which the cofinal
trivializing subsystem supplies at each layer (`CofinalTrivializingSubsystem.lean`),
so adding it is faithful to the reconciliation infrastructure rather than a
strengthening.  With it, `N_V = V.map (mk' V) = ⊥`, `N_W = W.map (mk' W) = ⊥`,
both `M^V` and `M^W` collapse to `M`, and the two residual actions agree
definitionally (`[g]` acts as `M.ρ g` on both sides), so the iso is the identity
on underlying vectors.

Deliverable (B) (`IsFundamentalClass` cocycle-transport reconciliation) of task
`-3-2-1` is filed as the child `-3-2-1-1`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology Rep
open CFT.Foundations CFT.TateNakayama CFT.FiniteReciprocity CFT.ProfiniteCohomology

open CFT.ProfiniteCohomology (IsFixedBy)

namespace CFT.ClassFormations

-- Finite refactor (p15-finite-refactor-1-1-1, FACT-1): uniform Fintype.ofFinite
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
private noncomputable local instance instFintypeOfFiniteNakayamaTateNonposResidualNTRecon
    (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Reduced quotient surjection** `q̄ : Q_W ↠ Q_V` for the nonpos residual clause.

In the cofinal trivializing subsystem, the reduction group of a layer is the
layer's own open normal subgroup, so the residual quotient at `V` is
`Q_V = (G ⧸ V) ⧸ N_V` with `N_V = V.map (mk' V)`.  For a transition with
`hWV : W ≤ V`, the reduced quotient surjection `q̄ : Q_W ↠ Q_V` is the general
`homReducedQuot` (`HomLayerReducedInflation.lean`) specialised to
`U = W_U = V`, `K = W_K = W`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — reduced quotient q̄ (i ≤ 0 cofinal layer)
noncomputable def cofinalNonposReducedQuot (V W : OpenNormalSubgroup G)
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    ((G ⧸ (W : Subgroup G)) ⧸ ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) →*
      ((G ⧸ (V : Subgroup G)) ⧸ ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) :=
  homReducedQuot V W V W hWV hWV

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Surjectivity of the reduced quotient surjection** `q̄ : Q_W ↠ Q_V`
(deliverable (A) of `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-2-1`).

This is the exact `hπ : Function.Surjective q̄` that the landed nonpos deflation
tool `nakayamaTatePontryaginEquiv_deflation_naturality` (`-4-1-3`) requires at
`π = q̄`.  It is a direct instance of the fully general `homReducedQuot_surjective`
(`CofinalLayerHomTNPosResidualNTRecon.lean`) with `U = W_U = V`, `K = W_K = W`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — surjectivity of q̄ (i ≤ 0 cofinal layer)
lemma cofinalNonposReducedQuot_surjective (V W : OpenNormalSubgroup G)
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
    Function.Surjective (cofinalNonposReducedQuot V W hWV) :=
  homReducedQuot_surjective V W V W hWV hWV

/-- **Coefficient reconciliation iso** (deliverable (C) of
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-2-1`), general form.

For a coefficient `M : Rep ℤ G` on which the layer `V` acts trivially
(`hfix : IsFixedBy M V`) and a transition `hWV : W ≤ V`, the `res`-`q̄` pullback of
the V-side residual layer identifies with the W-native residual layer:

  `Rep.res q̄ (fixedRep (fixedRep M V) N_V) ≅ fixedRep (fixedRep M W) N_W`,

with `N_U = U.map (mk' U)` and `q̄ = cofinalNonposReducedQuot V W hWV`.  This is
the reconciliation that the assembly `-3-2-3` uses to transport the `-4-1-3`
deflation conclusion (whose coefficient is `Rep.res q̄ (…^{N_V})`) onto the
W-native residual layers, mirroring `resFixedTrivIso`/`resIhomIso` of
`finiteHeartHomDeflationMul`/`finiteHeartAInflationCMH`.

Because `V` (hence `W`) acts trivially on `M`, `M^V = M^W = M`, `N_V = N_W = ⊥`,
and the two residual actions of `[g]` both act as `M.ρ g`; the underlying linear
equivalence is therefore the identity on `M`-vectors and equivariance is the
pointwise `M.ρ β` identity (mirroring `resFixedTrivIso`/`nestedInvariantsIso`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); tn:nakayama-tate (dual form) --
-- coefficient reconciliation res q̄ of the i ≤ 0 cofinal residual layers
noncomputable def cofinalNonposResCoeffIso {k : Type} [CommRing k]
    (M : Rep k G) (V W : OpenNormalSubgroup G)
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfix : IsFixedBy M (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (cofinalNonposReducedQuot V W hWV)
        (Rep.quotientToInvariants (Rep.quotientToInvariants M (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) ≅
      Rep.quotientToInvariants (Rep.quotientToInvariants M (W : Subgroup G))
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))) := by
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
  refine Rep.mkIso (Representation.Equiv.mk
    { toFun := fun x =>
        ⟨⟨(x.1.1 : M.V), fun g => x.1.2 ⟨g.1, hWV g.2⟩⟩,
          fun q => by
            obtain ⟨w, hw, hwq⟩ := Subgroup.mem_map.1 q.2
            apply Subtype.ext
            change ((Rep.quotientToInvariants M (W : Subgroup G)).ρ (q : G ⧸ (W : Subgroup G))
              ⟨(x.1.1 : M.V), _⟩ : M.V) = (x.1.1 : M.V)
            rw [show (q : G ⧸ (W : Subgroup G)) = QuotientGroup.mk w from hwq.symm]
            change M.ρ w (x.1.1 : M.V) = (x.1.1 : M.V)
            exact x.1.2 ⟨w, hWV hw⟩⟩
      map_add' := fun x y => rfl
      map_smul' := fun r x => rfl
      invFun := fun y =>
        ⟨⟨(y.1.1 : M.V), fun g => hfix _ g.1 g.2⟩,
          fun q => by
            obtain ⟨v, hv, hvq⟩ := Subgroup.mem_map.1 q.2
            apply Subtype.ext
            change ((Rep.quotientToInvariants M (V : Subgroup G)).ρ (q : G ⧸ (V : Subgroup G))
              ⟨(y.1.1 : M.V), _⟩ : M.V) = (y.1.1 : M.V)
            rw [show (q : G ⧸ (V : Subgroup G)) = QuotientGroup.mk v from hvq.symm]
            change M.ρ v (y.1.1 : M.V) = (y.1.1 : M.V)
            exact hfix _ v hv⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl } ?_)
  -- equivariance: on underlying vectors both sides are `M.ρ β`.
  intro g
  refine QuotientGroup.induction_on g fun b => ?_
  refine QuotientGroup.induction_on b fun β => ?_
  ext x
  -- `q̄ (mk (mk β)) = mk (mk β)` and both `ofQuotient` layers unfold, so on the
  -- underlying `M`-vector both sides are `M.ρ β (x.1.1)`.
  change M.ρ β (x.1.1 : M.V) = M.ρ β (x.1.1 : M.V)
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Carrier lemma pinning `(cofinalNonposResCoeffIso M V W hWV hfix).hom` on
underlying `M`-vectors to the identity: on the doubly-fixed layer the
reconciliation is the inclusion `M^V ↪ M^W`, which is the identity on `M.V`. -/
-- blueprint.tex tn:nakayama-tate (dual form) -- reconciliation iso is identity on M-vectors
@[simp]
lemma cofinalNonposResCoeffIso_hom_apply_coe {k : Type} [CommRing k]
    (M : Rep k G) (V W : OpenNormalSubgroup G)
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfix : IsFixedBy M (V : Subgroup G))
    (x : (Rep.res (cofinalNonposReducedQuot V W hWV)
        (Rep.quotientToInvariants (Rep.quotientToInvariants M (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).V) :
    ((((cofinalNonposResCoeffIso M V W hWV hfix).hom.hom x).1 :
        (Rep.quotientToInvariants M (W : Subgroup G)).V).1 : M.V) = (x.1.1 : M.V) :=
  rfl

/-- **C-side coefficient reconciliation iso** (deliverable (C), C-side): the
`cofinalNonposResCoeffIso` instance at the class module `C`, when the layer `V`
acts trivially on `C`. -/
-- blueprint.tex tn:nakayama-tate (dual form) -- C-side coefficient reconciliation (i ≤ 0)
noncomputable abbrev cofinalNonposResCCoeffIso (C : Rep ℤ G) (V W : OpenNormalSubgroup G)
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfix : IsFixedBy C (V : Subgroup G)) :=
  cofinalNonposResCoeffIso C V W hWV hfix

/-- **A-side coefficient reconciliation iso** (deliverable (C), A-side): the
`cofinalNonposResCoeffIso` instance at the module `A`, when the layer `V` acts
trivially on `A`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) -- A-side coefficient reconciliation (i ≤ 0)
noncomputable abbrev cofinalNonposResACoeffIso (A : Rep ℤ G) (V W : OpenNormalSubgroup G)
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfix : IsFixedBy A (V : Subgroup G)) :=
  cofinalNonposResCoeffIso A V W hWV hfix

/-! ## Deliverable (B): transport-naturality of `nakayamaTatePontryaginEquiv`
under a `Rep`-iso of the class module

The nonpos residual assembly `-3-2-3` applies the deflation tool
`nakayamaTatePontryaginEquiv_deflation_naturality` (`-4-1-3`) at `π = q̄`, whose
given cocycle `c'` lives on `Rep.res q̄ (fixedRep D N_V)`, while `residual_W` uses
the W-native canonical cocycle `c_W` on `fixedRep D N_W`.  The (C) coefficient iso
`φ : Rep.res q̄ (fixedRep D N_V) ≅ fixedRep D N_W` (`-3-2-1-2`) reconciles the two
class modules over the **same** finite group `Q_W`.  This section isolates the
precise transport statement `-3-2-3` chains: how `nakayamaTatePontryaginEquiv`
behaves under such a `Rep`-iso of the class module.

**Route (binding, carried from the pos analog `-1-1-1-3-3-1`).**  The literal
"any two fundamental cocycles yield the SAME `nakayamaTatePontryaginEquiv`" is
FALSE — two generators of `Ĥ²(Γ,D)` differ by a unit in `(ZMod #Γ)ˣ` and the
duality isos differ by that unit.  What is TRUE and needed is a transport-
naturality lemma: for a `Rep`-iso `φ : C₁ ≅ C₂` over the same finite group `Γ`
whose induced map on `Ĥ²` **carries the fundamental class of `c₁` to that of
`c₂`** (`hcompat`), the PD-iso for `(C₁, c₁)` equals the PD-iso for `(C₂, c₂)`
precomposed with the map induced by `φ` on the Hom-side Tate layer.  Because the
nonpos residual factor uses the CANONICAL `cofinalResidualCocycleLayer` at both
ends, `hcompat` will be discharged in `-3-2-3` from the canonical cocycle's
naturality (no `Classical.choose` unit to eliminate).

The reduction mirrors `nakayamaTateDualIso_deflation_naturality` exactly:

* `nakayamaTateDualIso_classModuleIso_zmodQZ_content` — the genuine `invTop` /
  `nakayamaPairing` transport content (naturality of the cup pairing in the class
  module + `invTop` compatibility under `hcompat`), left as a
  `sorry -- proof: <child>`;
* `nakayamaTateDualIso_classModuleIso_naturality` — the `CharacterModule`-level
  statement, PROVEN as glue by `nakayamaTateDualIso_toAddEquiv_apply` on both
  sides and `congrArg qModAddCircleEquiv` of the content lemma;
* `nakayamaTatePontryaginEquiv_classModuleIso_naturality` — the Pontryagin-form
  deliverable, PROVEN as glue (the target `PontryaginDual Ĥ²⁻ⁱ(Γ,A)` is class-
  module-independent, so — unlike the deflation tool — there is no
  `PontryaginDual.map` on the codomain). -/

variable {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]

/-- The Hom-side transport map induced by a `Rep`-iso `φ : C₁ ≅ C₂` of the class
module: `Ĥⁱ(Γ, Hom(A,C₁)) ⟶ Ĥⁱ(Γ, Hom(A,C₂))`, namely
`(tateCohomologyFunctor i).map ((Rep.ihom A).map φ.hom)`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — Hom-side class-module transport
noncomputable abbrev classModuleTateHomMap {C₁ C₂ : Rep ℤ Γ} (φ : C₁ ≅ C₂)
    (A : Rep ℤ Γ) (i : ℤ) :
    tateCohomology ((Rep.ihom A).obj C₁) i ⟶
      tateCohomology ((Rep.ihom A).obj C₂) i :=
  (tateCohomologyFunctor (R := ℤ) (G := Γ) i).map ((Rep.ihom A).map φ.hom)

omit [DecidableEq Γ] in
/-- **Naturality of the Nakayama cup pairing in the class module.**  For a
`Rep`-iso `φ : C₁ ≅ C₂` over the finite group `Γ`, transporting the Hom-side
class along `φ` (via `classModuleTateHomMap φ A i =
(tateCohomologyFunctor i).map ((Rep.ihom A).map φ.hom)`) intertwines the two
Nakayama cup pairings up to the degree-`i+(2-i)` map `(tateCohomologyFunctor
(i+(2-i))).map φ.hom`.  This is functoriality of the Tate cup product
(`CFT.Cup.IsTateCup.functorial`) applied to the coefficient square
`((Rep.ihom A).map φ.hom ⊗ 𝟙 A) ≫ evalPairing A C₂ = evalPairing A C₁ ≫ φ.hom`
(`evalPairing_map`, naturality of the evaluation pairing in the target). -/
-- blueprint.tex tn:nakayama-tate (dual form) — naturality of nakayamaPairing in C
lemma nakayamaPairing_classModuleIso_eq
    {C₁ C₂ : Rep ℤ Γ} (φ : C₁ ≅ C₂) (A : Rep ℤ Γ) (i : ℤ)
    (x : ↥(tateCohomology ((Rep.ihom A).obj C₁) i))
    (y : ↥(tateCohomology A (2 - i))) :
    (nakayamaPairing C₂ A i).hom ((classModuleTateHomMap φ A i).hom x ⊗ₜ[ℤ] y)
      = ((tateCohomologyFunctor (R := ℤ) (G := Γ) (i + (2 - i))).map φ.hom).hom
          ((nakayamaPairing C₁ A i).hom (x ⊗ₜ[ℤ] y)) := by
  have hfun := (CFT.Cup.tateCup_isTateCup (k := ℤ) (G := Γ)).functorial
    ((Rep.ihom A).map φ.hom) (𝟙 A) φ.hom (evalPairing A C₁) (evalPairing A C₂)
    (evalPairing_map A φ.hom) i (2 - i)
  rw [CategoryTheory.Functor.map_id] at hfun
  have happ := congrArg (fun m => m.hom (x ⊗ₜ[ℤ] y)) hfun
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at happ
  exact happ

/-- **Whole-group invariant `invTop` transport compatibility under `hcompat`.**
For a `Rep`-iso `φ : C₁ ≅ C₂` over the finite group `Γ` whose induced degree-`2`
map carries the fundamental class of `c₁` to that of `c₂` (`hcompat`), the
degree-`2` transport map `(tateCohomologyFunctor 2).map φ.hom` intertwines the two
whole-group invariant maps `invTop`.  Because the fundamental class generates
`Ĥ²(Γ,C₁)` (`hγ₁`) and both `invTop`s normalise it to `1` (`invTop_tateClass`),
there is NO unit ambiguity — unlike the inflation case `invTop_inf_eq`. -/
-- blueprint.tex tn:cup-delta-gamma (inv) — class-module transport of invTop
lemma invTop_classModuleIso_eq
    {C₁ C₂ : Rep ℤ Γ} (φ : C₁ ≅ C₂)
    (c₁ : cocycles₂ C₁) (c₂ : cocycles₂ C₂)
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁ (tateClassOfCocycle C₁ c₁))
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (hcompat : ((tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ.hom).hom
        (tateClassOfCocycle C₁ c₁) = tateClassOfCocycle C₂ c₂)
    (z : ↥(tateCohomology C₁ 2)) :
    invTop C₂ c₂ hC₂ hγ₂
        (((tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ.hom).hom z)
      = invTop C₁ c₁ hC₁ hγ₁ z := by
  have hz : z ∈ AddSubgroup.zmultiples (tateClassOfCocycle C₁ c₁) := by
    rw [hγ₁]; exact AddSubgroup.mem_top z
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  rw [map_zsmul, hcompat, map_zsmul (invTop C₂ c₂ hC₂ hγ₂),
    map_zsmul (invTop C₁ c₁ hC₁ hγ₁), invTop_tateClass, invTop_tateClass]

omit [DecidableEq Γ] in
/-- **`eqToHom`/degree-transport naturality of `(tateCohomologyFunctor -).map`.**
For `f : C₁ ⟶ C₂` and a degree equality `d = e`, the degree-`d` and degree-`e`
transport maps are intertwined by the `eqToHom` casts.  Immediate by `subst`. -/
private lemma tateFunctor_map_comm_eqToHom
    {C₁ C₂ : Rep ℤ Γ} (f : C₁ ⟶ C₂) {d e : ℤ} (hde : d = e)
    (w : ↥(tateCohomology C₁ d)) :
    (eqToHom (show tateCohomology C₂ d = tateCohomology C₂ e
          by rw [hde])).hom
        (((tateCohomologyFunctor (R := ℤ) (G := Γ) d).map f).hom w)
      = ((tateCohomologyFunctor (R := ℤ) (G := Γ) e).map f).hom
          ((eqToHom (show tateCohomology C₁ d = tateCohomology C₁ e
            by rw [hde])).hom w) := by
  subst hde
  simp

/-- **`invTop` / cup-pairing transport content of the class-module transport-
naturality of `nakayamaTateDualIso`** (deliverable (B) core, the genuine
mathematical obligation).  For a `Rep`-iso `φ : C₁ ≅ C₂` over the finite group `Γ`
whose induced degree-`2` map carries the fundamental class of `c₁` to that of
`c₂` (`hcompat`), the `zmodQZ ∘ invTop` invariant of the Nakayama cup pairing is
unchanged when transporting the Hom-side class along `φ`.

This is the class-module transport analogue of
`nakayamaTateDualIso_deflation_zmodQZ_content`: it packages naturality of
`nakayamaPairing` in the class module together with the `invTop` transport
compatibility implied by `hcompat`.  Proof deferred. -/
-- blueprint.tex tn:nakayama-tate (dual form) + tn:cup-delta-gamma (inv)
-- class-module transport content
theorem nakayamaTateDualIso_classModuleIso_zmodQZ_content
    {C₁ C₂ : Rep ℤ Γ} (φ : C₁ ≅ C₂)
    (c₁ : cocycles₂ C₁) (c₂ : cocycles₂ C₂)
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁ (tateClassOfCocycle C₁ c₁))
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (hcompat : ((tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ.hom).hom
        (tateClassOfCocycle C₁ c₁) = tateClassOfCocycle C₂ c₂)
    (A : Rep ℤ Γ) [Module.Free ℤ A] (i : ℤ)
    (x : ↥(tateCohomology ((Rep.ihom A).obj C₁) i))
    (y : ↥(tateCohomology A (2 - i))) :
    zmodQZ (G := Γ) (invTop C₂ c₂ hC₂ hγ₂
        ((eqToHom (show tateCohomology C₂ (i + (2 - i)) =
            tateCohomology C₂ 2 from by norm_num)).hom
          ((nakayamaPairing C₂ A i).hom
            ((classModuleTateHomMap φ A i).hom x ⊗ₜ[ℤ] y))))
      = zmodQZ (G := Γ) (invTop C₁ c₁ hC₁ hγ₁
        ((eqToHom (show tateCohomology C₁ (i + (2 - i)) =
            tateCohomology C₁ 2 from by norm_num)).hom
          ((nakayamaPairing C₁ A i).hom (x ⊗ₜ[ℤ] y)))) := by
  -- Ingredient (1): naturality of `nakayamaPairing` in the class module, combined
  -- with `eqToHom`/degree-transport naturality, rewrites the `invTop C₂` argument
  -- into the degree-`2` transport of the `invTop C₁` argument.
  have key :
      (eqToHom (show tateCohomology C₂ (i + (2 - i)) =
            tateCohomology C₂ 2 from by norm_num)).hom
          ((nakayamaPairing C₂ A i).hom
            ((classModuleTateHomMap φ A i).hom x ⊗ₜ[ℤ] y))
        = ((tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ.hom).hom
            ((eqToHom (show tateCohomology C₁ (i + (2 - i)) =
                tateCohomology C₁ 2 from by norm_num)).hom
              ((nakayamaPairing C₁ A i).hom (x ⊗ₜ[ℤ] y))) := by
    rw [nakayamaPairing_classModuleIso_eq φ A i x y]
    exact tateFunctor_map_comm_eqToHom φ.hom (show i + (2 - i) = 2 by ring)
      ((nakayamaPairing C₁ A i).hom (x ⊗ₜ[ℤ] y))
  rw [key, invTop_classModuleIso_eq φ c₁ c₂ hC₁ hγ₁ hC₂ hγ₂ hcompat]

/-- **CharacterModule-level class-module transport-naturality of
`nakayamaTateDualIso`** (deliverable (B)).  For a `Rep`-iso `φ : C₁ ≅ C₂` over the
finite group `Γ` carrying the fundamental class of `c₁` to that of `c₂`
(`hcompat`), the `CharacterModule`-form Nakayama–Tate duality iso for `(C₂, c₂)`
precomposed with the Hom-side transport `φ` equals the one for `(C₁, c₁)`.  PROVEN
as glue: `nakayamaTateDualIso_toAddEquiv_apply` on both sides reduces the
character values to `qModAddCircleEquiv ∘ zmodQZ ∘ invTop` of the cup pairing,
which agree by `nakayamaTateDualIso_classModuleIso_zmodQZ_content`. -/
-- blueprint.tex tn:nakayama-tate (dual form)
-- class-module transport-naturality (CharacterModule form)
theorem nakayamaTateDualIso_classModuleIso_naturality
    {C₁ C₂ : Rep ℤ Γ} (φ : C₁ ≅ C₂)
    (c₁ : cocycles₂ C₁) (c₂ : cocycles₂ C₂)
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁ (tateClassOfCocycle C₁ c₁))
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (hcompat : ((tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ.hom).hom
        (tateClassOfCocycle C₁ c₁) = tateClassOfCocycle C₂ c₂)
    (A : Rep ℤ Γ) [Module.Free ℤ A] (i : ℤ)
    (x : ↥(tateCohomology ((Rep.ihom A).obj C₁) i)) :
    (nakayamaTateDualIso C₂ c₂ hC₂ hγ₂ A i).toLinearEquiv.toAddEquiv
        ((classModuleTateHomMap φ A i).hom x)
      = (nakayamaTateDualIso C₁ c₁ hC₁ hγ₁ A i).toLinearEquiv.toAddEquiv x := by
  refine AddMonoidHom.ext fun y => ?_
  have hL := nakayamaTateDualIso_toAddEquiv_apply C₂ c₂ hC₂ hγ₂ A i
    ((classModuleTateHomMap φ A i).hom x) y
  have hR := nakayamaTateDualIso_toAddEquiv_apply C₁ c₁ hC₁ hγ₁ A i x y
  refine hL.trans ((congrArg qModAddCircleEquiv ?_).trans hR.symm)
  exact nakayamaTateDualIso_classModuleIso_zmodQZ_content φ c₁ c₂ hC₁ hγ₁ hC₂ hγ₂
    hcompat A i x y

/-- **Pontryagin-form class-module transport-naturality of
`nakayamaTatePontryaginEquiv`** (deliverable (B), the exact form `-3-2-3`
chains).  For a `Rep`-iso `φ : C₁ ≅ C₂` over the finite group `Γ` carrying the
fundamental class of `c₁` to that of `c₂` (`hcompat`) and a `ℤ`-free f.g. `A`, the
PD-iso for `(C₂, c₂)` applied to the `φ`-transport of `x` equals the PD-iso for
`(C₁, c₁)` applied to `x`.  Because the codomain `PontryaginDual Ĥ²⁻ⁱ(Γ,A)` does
not involve the class module, there is no `PontryaginDual.map` on the target
(contrast `nakayamaTatePontryaginEquiv_deflation_naturality`).  PROVEN as glue
from `nakayamaTateDualIso_classModuleIso_naturality`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — class-module transport-naturality (Pontryagin form)
theorem nakayamaTatePontryaginEquiv_classModuleIso_naturality
    {C₁ C₂ : Rep ℤ Γ} (φ : C₁ ≅ C₂)
    (c₁ : cocycles₂ C₁) (c₂ : cocycles₂ C₂)
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁ (tateClassOfCocycle C₁ c₁))
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (hcompat : ((tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ.hom).hom
        (tateClassOfCocycle C₁ c₁) = tateClassOfCocycle C₂ c₂)
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A] (i : ℤ)
    (x : Multiplicative ↥(tateCohomology ((Rep.ihom A).obj C₁) i)) :
    nakayamaTatePontryaginEquiv C₂ c₂ hC₂ hγ₂ A i
        (Multiplicative.ofAdd
          ((classModuleTateHomMap φ A i).hom (Multiplicative.toAdd x)))
      = nakayamaTatePontryaginEquiv C₁ c₁ hC₁ hγ₁ A i x := by
  classical
  have : Finite ↥(tateCohomology A (2 - i)) :=
    (tn_nakayama_tate_finite C₁ c₁ hC₁ hγ₁ A i).2
  rw [show nakayamaTatePontryaginEquiv C₂ c₂ hC₂ hγ₂ A i
        (Multiplicative.ofAdd
          ((classModuleTateHomMap φ A i).hom (Multiplicative.toAdd x)))
      = characterModulePontryaginDualEquiv _
          (Multiplicative.ofAdd
            ((nakayamaTateDualIso C₂ c₂ hC₂ hγ₂ A i).toLinearEquiv.toAddEquiv
              ((classModuleTateHomMap φ A i).hom (Multiplicative.toAdd x)))) from rfl,
    show nakayamaTatePontryaginEquiv C₁ c₁ hC₁ hγ₁ A i x
      = characterModulePontryaginDualEquiv _
          (Multiplicative.ofAdd
            ((nakayamaTateDualIso C₁ c₁ hC₁ hγ₁ A i).toLinearEquiv.toAddEquiv
              (Multiplicative.toAdd x))) from rfl]
  exact congrArg (characterModulePontryaginDualEquiv _)
    (congrArg Multiplicative.ofAdd
      (nakayamaTateDualIso_classModuleIso_naturality φ c₁ c₂ hC₁ hγ₁ hC₂ hγ₂
        hcompat A i (Multiplicative.toAdd x)))

/-! ## Deliverable (B'): transport-naturality of `nakayamaTatePontryaginEquiv`
under a (non-iso) `Rep`-**morphism** of the class module (route-2 core)

The iso chain above (deliverable (B)) assumes a `Rep`-**iso** `φ : C₁ ≅ C₂` of the
class module carrying the fundamental class of `c₁` **on the nose** to that of
`c₂`.  For a genuine class module the coefficient reconciliation of the profinite
assembly is NOT an iso — only the forward invariant-submodule inclusion
`C^U ↪ C^K` (`residualCoeffReconMorphismC`, `K ≤ U`) is available, and the
fundamental-class relation it induces carries a multiplicity factor
`inf(γ_U) = [U:K] · γ_K`.  This section supplies the honest MORPHISM analogue of
the (B) chain: a `Rep`-morphism `φ : C₁ ⟶ C₂` over the same finite group `Γ` with
the multiplicity fundamental-class relation
`φ_*(tateClassOfCocycle C₁ c₁) = n • tateClassOfCocycle C₂ c₂` (`n : ℕ`), and the
duality-naturality is `equal up to the factor n`, NOT on the nose.

**Faithfulness insight (carried from the task `notes:`).**  Over a FIXED group `Γ`
the `n` factor does NOT cancel: both `C₁` and `C₂` live over the same group, so
`zmodQZ` normalises by the same `#Γ` on both sides and there is no order change to
absorb `n` (contrast the inflation tool `invTop_inf_eq`, where the `#ker` factor
cancels only because `#Γ' = #Γ · #ker`).  Therefore the morphism duality-
naturality lemmas below are genuinely `= n • (…)`; the consumer must let this
`n = [U:K]` cancel against the inflation tool's `#ker = [U:K]` factor on the OTHER
side of the square.  A naive port keeping the iso lemma's on-the-nose equality
would be UNFAITHFUL. -/

/-- The Hom-side transport map induced by a `Rep`-**morphism** `φ : C₁ ⟶ C₂` of
the class module: `Ĥⁱ(Γ, Hom(A,C₁)) ⟶ Ĥⁱ(Γ, Hom(A,C₂))`, namely
`(tateCohomologyFunctor i).map ((Rep.ihom A).map φ)`.  The morphism analogue of
`classModuleTateHomMap` (which took the `.hom` of an iso). -/
-- blueprint.tex tn:nakayama-tate (dual form) — Hom-side class-module transport (morphism)
noncomputable abbrev classModuleTateHomMapMor {C₁ C₂ : Rep ℤ Γ} (φ : C₁ ⟶ C₂)
    (A : Rep ℤ Γ) (i : ℤ) :
    tateCohomology ((Rep.ihom A).obj C₁) i ⟶
      tateCohomology ((Rep.ihom A).obj C₂) i :=
  (tateCohomologyFunctor (R := ℤ) (G := Γ) i).map ((Rep.ihom A).map φ)

omit [DecidableEq Γ] in
/-- **Naturality of the Nakayama cup pairing in the class module (morphism form).**
The morphism analogue of `nakayamaPairing_classModuleIso_eq`: proof is identical —
`IsTateCup.functorial` / `evalPairing_map` hold for ANY `Rep` morphism, not just an
iso.  No multiplicity factor enters here. -/
-- blueprint.tex tn:nakayama-tate (dual form) — naturality of nakayamaPairing in C (morphism)
lemma nakayamaPairing_classModuleMor_eq
    {C₁ C₂ : Rep ℤ Γ} (φ : C₁ ⟶ C₂) (A : Rep ℤ Γ) (i : ℤ)
    (x : ↥(tateCohomology ((Rep.ihom A).obj C₁) i))
    (y : ↥(tateCohomology A (2 - i))) :
    (nakayamaPairing C₂ A i).hom ((classModuleTateHomMapMor φ A i).hom x ⊗ₜ[ℤ] y)
      = ((tateCohomologyFunctor (R := ℤ) (G := Γ) (i + (2 - i))).map φ).hom
          ((nakayamaPairing C₁ A i).hom (x ⊗ₜ[ℤ] y)) := by
  have hfun := (CFT.Cup.tateCup_isTateCup (k := ℤ) (G := Γ)).functorial
    ((Rep.ihom A).map φ) (𝟙 A) φ (evalPairing A C₁) (evalPairing A C₂)
    (evalPairing_map A φ) i (2 - i)
  rw [CategoryTheory.Functor.map_id] at hfun
  have happ := congrArg (fun m => m.hom (x ⊗ₜ[ℤ] y)) hfun
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at happ
  exact happ

/-- **Whole-group invariant `invTop` transport under a class-module morphism (up to
`n`).**  For a `Rep`-morphism `φ : C₁ ⟶ C₂` over the finite group `Γ` whose induced
degree-`2` map carries the fundamental class of `c₁` to `n •` that of `c₂`
(`hgamma`), the degree-`2` transport map intertwines the two whole-group invariant
maps `invTop` up to the factor `n`.  Unlike the iso case (`invTop_classModuleIso_eq`),
over the FIXED group `Γ` the `n` does NOT cancel. -/
-- blueprint.tex tn:cup-delta-gamma (inv) — class-module morphism transport of invTop (up to n)
lemma invTop_classModuleMor_eq
    {C₁ C₂ : Rep ℤ Γ} (φ : C₁ ⟶ C₂)
    (c₁ : cocycles₂ C₁) (c₂ : cocycles₂ C₂)
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁ (tateClassOfCocycle C₁ c₁))
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (n : ℕ)
    (hgamma : ((tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ).hom
        (tateClassOfCocycle C₁ c₁) = n • tateClassOfCocycle C₂ c₂)
    (z : ↥(tateCohomology C₁ 2)) :
    invTop C₂ c₂ hC₂ hγ₂
        (((tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ).hom z)
      = n • invTop C₁ c₁ hC₁ hγ₁ z := by
  have hz : z ∈ AddSubgroup.zmultiples (tateClassOfCocycle C₁ c₁) := by
    rw [hγ₁]; exact AddSubgroup.mem_top z
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  rw [map_zsmul, hgamma, map_zsmul (invTop C₂ c₂ hC₂ hγ₂),
    map_nsmul (invTop C₂ c₂ hC₂ hγ₂), invTop_tateClass,
    map_zsmul (invTop C₁ c₁ hC₁ hγ₁), invTop_tateClass]
  exact smul_comm m n (1 : ZMod (Nat.card Γ))

/-- **`invTop` / cup-pairing transport content of the class-module MORPHISM
transport-naturality of `nakayamaTateDualIso`** (route-2 core, up to `n`).  The
morphism analogue of `nakayamaTateDualIso_classModuleIso_zmodQZ_content`, carrying
the multiplicity factor `n` from `hgamma` through `invTop`.  Note `zmodQZ ∘ invTop`
of the transported pairing is `n •` (not equal to) the untransported one, because
over the FIXED group `Γ` the factor does not cancel. -/
-- blueprint.tex tn:nakayama-tate (dual form) + tn:cup-delta-gamma (inv)
-- class-module morphism transport content (up to n)
theorem nakayamaTateDualIso_classModuleMor_zmodQZ_content
    {C₁ C₂ : Rep ℤ Γ} (φ : C₁ ⟶ C₂)
    (c₁ : cocycles₂ C₁) (c₂ : cocycles₂ C₂)
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁ (tateClassOfCocycle C₁ c₁))
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (n : ℕ)
    (hgamma : ((tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ).hom
        (tateClassOfCocycle C₁ c₁) = n • tateClassOfCocycle C₂ c₂)
    (A : Rep ℤ Γ) [Module.Free ℤ A] (i : ℤ)
    (x : ↥(tateCohomology ((Rep.ihom A).obj C₁) i))
    (y : ↥(tateCohomology A (2 - i))) :
    zmodQZ (G := Γ) (invTop C₂ c₂ hC₂ hγ₂
        ((eqToHom (show tateCohomology C₂ (i + (2 - i)) =
            tateCohomology C₂ 2 from by norm_num)).hom
          ((nakayamaPairing C₂ A i).hom
            ((classModuleTateHomMapMor φ A i).hom x ⊗ₜ[ℤ] y))))
      = n • zmodQZ (G := Γ) (invTop C₁ c₁ hC₁ hγ₁
        ((eqToHom (show tateCohomology C₁ (i + (2 - i)) =
            tateCohomology C₁ 2 from by norm_num)).hom
          ((nakayamaPairing C₁ A i).hom (x ⊗ₜ[ℤ] y)))) := by
  have key :
      (eqToHom (show tateCohomology C₂ (i + (2 - i)) =
            tateCohomology C₂ 2 from by norm_num)).hom
          ((nakayamaPairing C₂ A i).hom
            ((classModuleTateHomMapMor φ A i).hom x ⊗ₜ[ℤ] y))
        = ((tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ).hom
            ((eqToHom (show tateCohomology C₁ (i + (2 - i)) =
                tateCohomology C₁ 2 from by norm_num)).hom
              ((nakayamaPairing C₁ A i).hom (x ⊗ₜ[ℤ] y))) := by
    rw [nakayamaPairing_classModuleMor_eq φ A i x y]
    exact tateFunctor_map_comm_eqToHom φ (show i + (2 - i) = 2 by ring)
      ((nakayamaPairing C₁ A i).hom (x ⊗ₜ[ℤ] y))
  rw [key, invTop_classModuleMor_eq φ c₁ c₂ hC₁ hγ₁ hC₂ hγ₂ n hgamma, map_nsmul]

/-- **CharacterModule-level class-module MORPHISM transport-naturality of
`nakayamaTateDualIso`** (route-2 core, up to `n`).  The morphism analogue of
`nakayamaTateDualIso_classModuleIso_naturality`: the `CharacterModule`-form duality
iso for `(C₂, c₂)` precomposed with the Hom-side morphism transport equals `n •` the
one for `(C₁, c₁)`.  PROVEN as glue: `nakayamaTateDualIso_toAddEquiv_apply` on both
sides + `map_nsmul` of `qModAddCircleEquiv` on the content lemma. -/
-- blueprint.tex tn:nakayama-tate (dual form)
-- class-module morphism transport-naturality (CharacterModule form, up to n)
theorem nakayamaTateDualIso_classModuleMor_naturality
    {C₁ C₂ : Rep ℤ Γ} (φ : C₁ ⟶ C₂)
    (c₁ : cocycles₂ C₁) (c₂ : cocycles₂ C₂)
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁ (tateClassOfCocycle C₁ c₁))
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (n : ℕ)
    (hgamma : ((tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ).hom
        (tateClassOfCocycle C₁ c₁) = n • tateClassOfCocycle C₂ c₂)
    (A : Rep ℤ Γ) [Module.Free ℤ A] (i : ℤ)
    (x : ↥(tateCohomology ((Rep.ihom A).obj C₁) i)) :
    (nakayamaTateDualIso C₂ c₂ hC₂ hγ₂ A i).toLinearEquiv.toAddEquiv
        ((classModuleTateHomMapMor φ A i).hom x)
      = n • (nakayamaTateDualIso C₁ c₁ hC₁ hγ₁ A i).toLinearEquiv.toAddEquiv x := by
  refine AddMonoidHom.ext fun y => ?_
  change (nakayamaTateDualIso C₂ c₂ hC₂ hγ₂ A i).toLinearEquiv.toAddEquiv
        ((classModuleTateHomMapMor φ A i).hom x) y
      = n • ((nakayamaTateDualIso C₁ c₁ hC₁ hγ₁ A i).toLinearEquiv.toAddEquiv x) y
  have hL := nakayamaTateDualIso_toAddEquiv_apply C₂ c₂ hC₂ hγ₂ A i
    ((classModuleTateHomMapMor φ A i).hom x) y
  have hR := nakayamaTateDualIso_toAddEquiv_apply C₁ c₁ hC₁ hγ₁ A i x y
  have hcontent := nakayamaTateDualIso_classModuleMor_zmodQZ_content φ c₁ c₂
    hC₁ hγ₁ hC₂ hγ₂ n hgamma A i x y
  rw [hL, hcontent, map_nsmul, ← hR]

/-- **Pontryagin-form class-module MORPHISM transport-naturality of
`nakayamaTatePontryaginEquiv`** (route-2 core deliverable, up to `n`).  For a
`Rep`-morphism `φ : C₁ ⟶ C₂` over the finite group `Γ` carrying the fundamental
class of `c₁` to `n •` that of `c₂` (`hgamma`), the PD-iso for `(C₂, c₂)` applied to
the `φ`-transport of `x` equals the `n`-th power (multiplicative `n •`) of the PD-iso
for `(C₁, c₁)` applied to `x`.  PROVEN as glue from
`nakayamaTateDualIso_classModuleMor_naturality`, pulling the `n •` through
`Multiplicative.ofAdd` (`ofAdd_nsmul` → `^ n`) and the group hom
`characterModulePontryaginDualEquiv` (`map_pow`). -/
-- blueprint.tex tn:nakayama-tate (dual form)
-- class-module morphism transport-naturality (Pontryagin form, up to n)
theorem nakayamaTatePontryaginEquiv_classModuleMor_naturality
    {C₁ C₂ : Rep ℤ Γ} (φ : C₁ ⟶ C₂)
    (c₁ : cocycles₂ C₁) (c₂ : cocycles₂ C₂)
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁ (tateClassOfCocycle C₁ c₁))
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (n : ℕ)
    (hgamma : ((tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ).hom
        (tateClassOfCocycle C₁ c₁) = n • tateClassOfCocycle C₂ c₂)
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A] (i : ℤ)
    (x : Multiplicative ↥(tateCohomology ((Rep.ihom A).obj C₁) i)) :
    nakayamaTatePontryaginEquiv C₂ c₂ hC₂ hγ₂ A i
        (Multiplicative.ofAdd
          ((classModuleTateHomMapMor φ A i).hom (Multiplicative.toAdd x)))
      = (nakayamaTatePontryaginEquiv C₁ c₁ hC₁ hγ₁ A i x) ^ n := by
  classical
  have : Finite ↥(tateCohomology A (2 - i)) :=
    (tn_nakayama_tate_finite C₁ c₁ hC₁ hγ₁ A i).2
  rw [show nakayamaTatePontryaginEquiv C₂ c₂ hC₂ hγ₂ A i
        (Multiplicative.ofAdd
          ((classModuleTateHomMapMor φ A i).hom (Multiplicative.toAdd x)))
      = characterModulePontryaginDualEquiv _
          (Multiplicative.ofAdd
            ((nakayamaTateDualIso C₂ c₂ hC₂ hγ₂ A i).toLinearEquiv.toAddEquiv
              ((classModuleTateHomMapMor φ A i).hom (Multiplicative.toAdd x)))) from rfl,
    show nakayamaTatePontryaginEquiv C₁ c₁ hC₁ hγ₁ A i x
      = characterModulePontryaginDualEquiv _
          (Multiplicative.ofAdd
            ((nakayamaTateDualIso C₁ c₁ hC₁ hγ₁ A i).toLinearEquiv.toAddEquiv
              (Multiplicative.toAdd x))) from rfl]
  rw [nakayamaTateDualIso_classModuleMor_naturality φ c₁ c₂ hC₁ hγ₁ hC₂ hγ₂
        n hgamma A i (Multiplicative.toAdd x),
    ofAdd_nsmul, map_pow]

/-! ## Deliverable (A): transport-naturality of `nakayamaTatePontryaginEquiv`
under a `Rep`-iso of the **module argument** `A`

The residual-clause assembly `-3-3-3` also needs to transport the MODULE argument
`A` (keeping the class module `C` fixed), because the inflation tool
`nakayamaTatePontryaginEquiv_inflation_naturality` produces the K-side equiv over
`Rep.res q̄ (A^U)^{N_U}`, whereas the K-native residual equiv is over `(A^K)^{N_K}`;
these are reconciled by `residualCoeffReconIsoA` (`-3-3-1-2`).  Unlike the class-
module transport (B), here the codomain `PontryaginDual (Ĥ²⁻ⁱ(Γ, A))` DOES change
under the iso, so a `PontryaginDual.map` appears on the target.

**Route (mirroring the class-module lemma).**  The Hom-side domain map is the
contravariant functoriality of `Rep.ihom` in its FIRST argument along `ψ`, i.e.
`(tateCohomologyFunctor i).map ((MonoidalClosed.pre ψ.hom).app C)`
(`moduleTateHomMap`).  Because `C` is FIXED, the invariant map `invTop` is the
SAME on both sides — there is NO unit ambiguity and NO `invTop` transport; the
only genuine content is **naturality of the Nakayama cup pairing in the module
argument `A`** (`nakayamaPairing_moduleIso_eq`), which is functoriality of the Tate
cup (`CFT.Cup.IsTateCup.functorial`) applied to the module-transport square of the
evaluation pairing (`evalPairing_pre`, naturality of `evalPairing` along
`MonoidalClosed.pre`).  The `zmodQZ`/`CharacterModule`/Pontryagin bookkeeping then
mirrors the (B) lemmas exactly (the codomain `PontryaginDual.map` bookkeeping is
handled by `characterModulePontryaginDualEquiv_naturality`). -/

/-- The Hom-side transport map induced by a `Rep`-iso `ψ : A₁ ≅ A₂` of the module
argument: `Ĥⁱ(Γ, Hom(A₂,C)) ⟶ Ĥⁱ(Γ, Hom(A₁,C))`, namely the degree-`i` Tate map of
the precomposition natural transformation `(MonoidalClosed.pre ψ.hom).app C`
(contravariant functoriality of the internal hom in its first argument). -/
-- blueprint.tex tn:nakayama-tate (dual form) — Hom-side module-argument transport
noncomputable abbrev moduleTateHomMap {A₁ A₂ : Rep ℤ Γ} (ψ : A₁ ≅ A₂)
    (C₀ : Rep ℤ Γ) (i : ℤ) :
    tateCohomology ((Rep.ihom A₂).obj C₀) i ⟶
      tateCohomology ((Rep.ihom A₁).obj C₀) i :=
  (tateCohomologyFunctor (R := ℤ) (G := Γ) i).map ((MonoidalClosed.pre ψ.hom).app C₀)

omit [DecidableEq Γ] in
-- BUMP: A.1 (`respectTransparency.types`): `tateCohomologyFunctor`/`nakayamaTateDualIso`
-- carrier seams.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Naturality of the Nakayama cup pairing in the module argument.**  For a
`Rep`-iso `ψ : A₁ ≅ A₂` over the finite group `Γ`, transporting the Hom-side class
along `ψ` (via `moduleTateHomMap ψ C₀ i = (tateCohomologyFunctor i).map
((MonoidalClosed.pre ψ.hom).app C₀)`) intertwines the two Nakayama cup pairings
with the degree-`(2-i)` transport `(tateCohomologyFunctor (2-i)).map ψ.hom` of the
`A`-side class (the target `Ĥ²(Γ,C₀)` is unchanged, `C₀` being fixed).  This is
functoriality of the Tate cup (`CFT.Cup.IsTateCup.functorial`) applied to the
module-transport square of the evaluation pairing
`((MonoidalClosed.pre ψ.hom).app C₀ ⊗ ψ.inv) ≫ evalPairing A₁ C₀ = evalPairing A₂ C₀`
(from `evalPairing_pre`), then substituting `ψ.hom` for `ψ.inv` via `ψ.hom_inv_id`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — naturality of nakayamaPairing in A
lemma nakayamaPairing_moduleIso_eq {A₁ A₂ : Rep ℤ Γ} (ψ : A₁ ≅ A₂)
    (C₀ : Rep ℤ Γ) (i : ℤ)
    (x : ↥(tateCohomology ((Rep.ihom A₂).obj C₀) i))
    (y : ↥(tateCohomology A₁ (2 - i))) :
    (nakayamaPairing C₀ A₁ i).hom ((moduleTateHomMap ψ C₀ i).hom x ⊗ₜ[ℤ] y)
      = (nakayamaPairing C₀ A₂ i).hom
          (x ⊗ₜ[ℤ] ((tateCohomologyFunctor (R := ℤ) (G := Γ) (2 - i)).map ψ.hom).hom y) := by
  -- Work with the (defeq) `MonoidalClosed`-side `Cup.evalPairing`, so the
  -- `MonoidalClosed.pre` naturality (`Cup.evalPairing_pre`) matches syntactically;
  -- `nakayamaPairing` is defeq to `tateCup` of `Cup.evalPairing`, so `exact happ`
  -- bridges back to `nakayamaPairing` at the end.
  have hsq : MonoidalCategory.tensorHom ((MonoidalClosed.pre ψ.hom).app C₀) ψ.inv
        ≫ CFT.Cup.evalPairing A₁ C₀
      = CFT.Cup.evalPairing A₂ C₀ ≫ 𝟙 C₀ := by
    rw [Category.comp_id, ← MonoidalCategory.id_tensor_comp_tensor_id, Category.assoc,
      ← CFT.Cup.evalPairing_pre (k := ℤ) (G := Γ) C₀ ψ.hom, ← Category.assoc,
      ← MonoidalCategory.id_tensor_comp, Iso.inv_hom_id, MonoidalCategory.id_tensorHom_id,
      Category.id_comp]
  have hfun := (CFT.Cup.tateCup_isTateCup (k := ℤ) (G := Γ)).functorial
    ((MonoidalClosed.pre ψ.hom).app C₀) ψ.inv (𝟙 C₀)
    (CFT.Cup.evalPairing A₂ C₀) (CFT.Cup.evalPairing A₁ C₀) hsq i (2 - i)
  rw [CategoryTheory.Functor.map_id] at hfun
  have happ := congrArg
    (fun m => m.hom (x ⊗ₜ[ℤ] ((tateCohomologyFunctor (R := ℤ) (G := Γ) (2 - i)).map ψ.hom).hom y))
    hfun
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at happ
  rw [← ModuleCat.comp_apply, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, ModuleCat.id_apply] at happ
  exact happ

/-- **`invTop`/cup-pairing transport content of the module-argument transport-
naturality of `nakayamaTateDualIso`** (deliverable (A) core).  For a `Rep`-iso
`ψ : A₁ ≅ A₂` over the finite group `Γ` and a class module `C₀` (fixed), the
`zmodQZ ∘ invTop` invariant of the Nakayama cup pairing is unchanged when
transporting the Hom-side class along `ψ` and the `A`-side class along
`(tateCohomologyFunctor (2-i)).map ψ.hom`.  Because `C₀` is fixed, `invTop` is the
same on both sides; the content is exactly `nakayamaPairing_moduleIso_eq`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — module-argument transport content
theorem nakayamaTateDualIso_moduleIso_zmodQZ_content {A₁ A₂ : Rep ℤ Γ} (ψ : A₁ ≅ A₂)
    (C₀ : Rep ℤ Γ) (c₀ : cocycles₂ C₀)
    (hC₀ : IsClassModule C₀)
    (hγ₀ : IsFundamentalClass C₀ (tateClassOfCocycle C₀ c₀))
    [Module.Free ℤ A₁] [Module.Free ℤ A₂] (i : ℤ)
    (x : ↥(tateCohomology ((Rep.ihom A₂).obj C₀) i))
    (y : ↥(tateCohomology A₁ (2 - i))) :
    zmodQZ (G := Γ) (invTop C₀ c₀ hC₀ hγ₀
        ((eqToHom (show tateCohomology C₀ (i + (2 - i)) =
            tateCohomology C₀ 2 from by norm_num)).hom
          ((nakayamaPairing C₀ A₁ i).hom ((moduleTateHomMap ψ C₀ i).hom x ⊗ₜ[ℤ] y))))
      = zmodQZ (G := Γ) (invTop C₀ c₀ hC₀ hγ₀
        ((eqToHom (show tateCohomology C₀ (i + (2 - i)) =
            tateCohomology C₀ 2 from by norm_num)).hom
          ((nakayamaPairing C₀ A₂ i).hom
            (x ⊗ₜ[ℤ] ((tateCohomologyFunctor (R := ℤ) (G := Γ) (2 - i)).map ψ.hom).hom y)))) := by
  refine congrArg (fun t => zmodQZ (G := Γ) (invTop C₀ c₀ hC₀ hγ₀
    ((eqToHom (show tateCohomology C₀ (i + (2 - i)) =
        tateCohomology C₀ 2 from by norm_num)).hom t))) ?_
  exact nakayamaPairing_moduleIso_eq ψ C₀ i x y

-- BUMP: A.1 (`respectTransparency.types`): `tateCohomologyFunctor`/`nakayamaTateDualIso`
-- carrier seams.
set_option backward.isDefEq.respectTransparency.types false in
/-- **CharacterModule-level module-argument transport-naturality of
`nakayamaTateDualIso`** (deliverable (A)).  For a `Rep`-iso `ψ : A₁ ≅ A₂` over the
finite group `Γ` and a fixed class module `C₀`, the `CharacterModule`-form
Nakayama–Tate duality iso for `A₁` applied to the `ψ`-transport of `x` equals the
one for `A₂` precomposed with the `A`-side transport
`(tateCohomologyFunctor (2-i)).map ψ.hom`.  PROVEN as glue:
`nakayamaTateDualIso_toAddEquiv_apply` on both sides reduces to the `zmodQZ`
content lemma `nakayamaTateDualIso_moduleIso_zmodQZ_content`. -/
-- blueprint.tex tn:nakayama-tate (dual form)
-- module-argument transport-naturality (CharacterModule form)
theorem nakayamaTateDualIso_moduleIso_naturality {A₁ A₂ : Rep ℤ Γ} (ψ : A₁ ≅ A₂)
    (C₀ : Rep ℤ Γ) (c₀ : cocycles₂ C₀)
    (hC₀ : IsClassModule C₀)
    (hγ₀ : IsFundamentalClass C₀ (tateClassOfCocycle C₀ c₀))
    [Module.Free ℤ A₁] [Module.Free ℤ A₂] (i : ℤ)
    (x : ↥(tateCohomology ((Rep.ihom A₂).obj C₀) i)) :
    (nakayamaTateDualIso C₀ c₀ hC₀ hγ₀ A₁ i).toLinearEquiv.toAddEquiv
        ((moduleTateHomMap ψ C₀ i).hom x)
      = ((nakayamaTateDualIso C₀ c₀ hC₀ hγ₀ A₂ i).toLinearEquiv.toAddEquiv x).comp
          ((tateCohomologyFunctor (R := ℤ) (G := Γ) (2 - i)).map ψ.hom).hom.toAddMonoidHom := by
  refine AddMonoidHom.ext fun y => ?_
  rw [AddMonoidHom.comp_apply]
  have hL := nakayamaTateDualIso_toAddEquiv_apply C₀ c₀ hC₀ hγ₀ A₁ i
    ((moduleTateHomMap ψ C₀ i).hom x) y
  have hR := nakayamaTateDualIso_toAddEquiv_apply C₀ c₀ hC₀ hγ₀ A₂ i x
    (((tateCohomologyFunctor (R := ℤ) (G := Γ) (2 - i)).map ψ.hom).hom.toAddMonoidHom y)
  exact hL.trans ((congrArg qModAddCircleEquiv
    (nakayamaTateDualIso_moduleIso_zmodQZ_content ψ C₀ c₀ hC₀ hγ₀ i x y)).trans hR.symm)

/-- **Pontryagin-form module-argument transport-naturality of
`nakayamaTatePontryaginEquiv`** (deliverable (A), the exact form `-3-3-3` chains).
For a `Rep`-iso `ψ : A₁ ≅ A₂` over the finite group `Γ` with both `A₁`, `A₂`
`ℤ`-free f.g., a fixed class module `C₀` with fundamental cocycle `c₀`, and any
`i`, the PD-iso for `A₁` applied to the `ψ`-transport of `x` equals the
`PontryaginDual.map` of `(tateCohomologyFunctor (2-i)).map ψ.hom` applied to the
PD-iso for `A₂` of `x`.  Because the codomain `PontryaginDual (Ĥ²⁻ⁱ(Γ,A))` DOES
change under `ψ`, a `PontryaginDual.map` appears on the target (contrast the
class-module lemma `nakayamaTatePontryaginEquiv_classModuleIso_naturality`).
PROVEN as glue from `nakayamaTateDualIso_moduleIso_naturality` and
`characterModulePontryaginDualEquiv_naturality`. -/
-- blueprint.tex tn:nakayama-tate (dual form)
-- module-argument transport-naturality (Pontryagin form)
theorem nakayamaTatePontryaginEquiv_moduleIso_naturality {A₁ A₂ : Rep ℤ Γ} (ψ : A₁ ≅ A₂)
    (C₀ : Rep ℤ Γ) (c₀ : cocycles₂ C₀)
    (hC₀ : IsClassModule C₀)
    (hγ₀ : IsFundamentalClass C₀ (tateClassOfCocycle C₀ c₀))
    [Module.Free ℤ A₁] [Module.Finite ℤ A₁] [Module.Free ℤ A₂] [Module.Finite ℤ A₂]
    (i : ℤ)
    (x : Multiplicative ↥(tateCohomology ((Rep.ihom A₂).obj C₀) i)) :
    nakayamaTatePontryaginEquiv C₀ c₀ hC₀ hγ₀ A₁ i
        (Multiplicative.ofAdd ((moduleTateHomMap ψ C₀ i).hom (Multiplicative.toAdd x)))
      = PontryaginDual.map
          (multiplicativeCtsHom
            ((tateCohomologyFunctor (R := ℤ) (G := Γ) (2 - i)).map ψ.hom).hom.toAddMonoidHom)
          (nakayamaTatePontryaginEquiv C₀ c₀ hC₀ hγ₀ A₂ i x) := by
  classical
  have hfin₁ : Finite ↥(tateCohomology A₁ (2 - i)) :=
    (tn_nakayama_tate_finite C₀ c₀ hC₀ hγ₀ A₁ i).2
  have hfin₂ : Finite ↥(tateCohomology A₂ (2 - i)) :=
    (tn_nakayama_tate_finite C₀ c₀ hC₀ hγ₀ A₂ i).2
  set g : ↥(tateCohomology A₁ (2 - i)) →+
      ↥(tateCohomology A₂ (2 - i)) :=
    ((tateCohomologyFunctor (R := ℤ) (G := Γ) (2 - i)).map ψ.hom).hom.toAddMonoidHom with hg
  rw [show nakayamaTatePontryaginEquiv C₀ c₀ hC₀ hγ₀ A₁ i
        (Multiplicative.ofAdd ((moduleTateHomMap ψ C₀ i).hom (Multiplicative.toAdd x)))
      = characterModulePontryaginDualEquiv _
          (Multiplicative.ofAdd
            ((nakayamaTateDualIso C₀ c₀ hC₀ hγ₀ A₁ i).toLinearEquiv.toAddEquiv
              ((moduleTateHomMap ψ C₀ i).hom (Multiplicative.toAdd x)))) from rfl,
    show nakayamaTatePontryaginEquiv C₀ c₀ hC₀ hγ₀ A₂ i x
      = characterModulePontryaginDualEquiv _
          (Multiplicative.ofAdd
            ((nakayamaTateDualIso C₀ c₀ hC₀ hγ₀ A₂ i).toLinearEquiv.toAddEquiv
              (Multiplicative.toAdd x))) from rfl]
  rw [← characterModulePontryaginDualEquiv_naturality g
    ((nakayamaTateDualIso C₀ c₀ hC₀ hγ₀ A₂ i).toLinearEquiv.toAddEquiv (Multiplicative.toAdd x))]
  exact congrArg (characterModulePontryaginDualEquiv _)
    (congrArg Multiplicative.ofAdd
      (nakayamaTateDualIso_moduleIso_naturality ψ C₀ c₀ hC₀ hγ₀ i (Multiplicative.toAdd x)))

omit [DecidableEq Γ] in
/-- **Hom-side coefficient-transport bridge (element level).**  Given a class-module
iso `φ : C₁ ≅ C₂`, a module-argument iso `ψ : A₁ ≅ A₂`, and an internal-hom
transport iso `T : Hom(A₂,C₂) ≅ Hom(A₁,C₁)` intertwining the two via
`T.hom ≫ (ihom A₁).map φ.hom = (MonoidalClosed.pre ψ.hom).app C₂`, the induced
degree-`i` Tate transport `(tateCohomologyFunctor i).mapIso T` followed by the
class-module Hom-transport `classModuleTateHomMap φ A₁ i` equals the
module-argument Hom-transport `moduleTateHomMap ψ C₂ i` — pointwise.  This is just
`(tateCohomologyFunctor i)`-functoriality applied to `hbridge`; kept generic and
elaborated once here so the residual assembly instantiates it by application
(technique 11) instead of re-elaborating the giant Tate-Hom type inline. -/
-- blueprint.tex tn:nakayama-tate (dual form) — Hom-side coefficient transport bridge
theorem tateHomTransport_bridge {A₁ A₂ C₁ C₂ : Rep ℤ Γ} (φ : C₁ ≅ C₂) (ψ : A₁ ≅ A₂)
    (T : (Rep.ihom A₂).obj C₂ ≅ (Rep.ihom A₁).obj C₁)
    (hbridge : T.hom ≫ (Rep.ihom A₁).map φ.hom = (MonoidalClosed.pre ψ.hom).app C₂)
    (i : ℤ)
    (y : Multiplicative ↥(tateCohomology ((Rep.ihom A₂).obj C₂) i)) :
    (classModuleTateHomMap φ A₁ i).hom
        (Multiplicative.toAdd
          ((AddEquiv.toMultiplicative
            ((tateCohomologyFunctor (R := ℤ) (G := Γ) i).mapIso T).toLinearEquiv.toAddEquiv) y))
      = (moduleTateHomMap ψ C₂ i).hom (Multiplicative.toAdd y) := by
  change ((tateCohomologyFunctor (R := ℤ) (G := Γ) i).map ((Rep.ihom A₁).map φ.hom)).hom
        (((tateCohomologyFunctor (R := ℤ) (G := Γ) i).map T.hom).hom (Multiplicative.toAdd y))
      = ((tateCohomologyFunctor (R := ℤ) (G := Γ) i).map
          ((MonoidalClosed.pre ψ.hom).app C₂)).hom (Multiplicative.toAdd y)
  rw [← ModuleCat.comp_apply, ← Functor.map_comp, hbridge]
  rfl

end CFT.ClassFormations
