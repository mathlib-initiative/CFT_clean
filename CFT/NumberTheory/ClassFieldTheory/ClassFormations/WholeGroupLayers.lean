/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.Axioms

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers


/-!
# Part 9: whole-group `⊤`-layer ↔ finite-quotient cohomology bridge (`cf:inv-map`)

Prerequisite for stating `cf:inv-map`(i) (blueprint `\label{cf:inv-map}`)
faithfully. A `FormationModule A` (`CFT/ClassFormations/Axioms.lean`) carries its
invariant isomorphisms `inv_{U/V}` on the *open-subgroup-layer substrate*
`layerCohH2 A U V _`. For `cf:inv-map`(i) we need the invariant isos for the
special pairs `V ◁ G` (i.e. `U = ⊤`) to live on the **same objects** used by the
profinite colimit description `profinite-cohom:colim`
(`CFT/ProfiniteCohomology/{FiniteLayers,Colimit}.lean`), namely
`groupCohomology (Rep.quotientToInvariants A V) 2` over `G ⧸ V`.

The two descriptions differ only by the harmless identification
`↥(⊤ : Subgroup G) ⧸ (V.subgroupOf ⊤) ≃* G ⧸ V` (`qEquiv`) on groups and the
coefficient identification `C^V (over ⊤) ≅ C^V` (identity on underlying vectors).

## Main definitions

* `ClassFieldTheory.qEquiv V` — the group isomorphism
  `↥(⊤ : Subgroup G) ⧸ (V.subgroupOf ⊤) ≃* G ⧸ V`, a `QuotientGroup.congr` along
  `Subgroup.topEquiv`.
* `ClassFieldTheory.wholeGroupLayerIso A V` — the **reindexing isomorphism**
  `layerCohH2 A ⊤ V le_top ≅ groupCohomology (Rep.quotientToInvariants A V) 2` (a real
  `groupCohomology.map`/inverse construction, no stub).
* `ClassFieldTheory.invLayer fm V` — for a `FormationModule A`, the invariant
  iso transported onto the colimit objects,
  `groupCohomology (Rep.quotientToInvariants A V) 2 ≃+ cyclicTarget (V.index)`.

## Main statements

* `ClassFieldTheory.layerIndex_top` — `layerIndex ⊤ V = (V : Subgroup G).index`.
* `ClassFieldTheory.wholeGroupLayerIso_inf_compat` — `wholeGroupLayerIso`
  intertwines the substrate inflation `layerInf A ⊤ V W` with the
  `finiteLayerSystem`/`inflationMap` transition.
* `ClassFieldTheory.invLayer_inf_compat` — the whole-group specialisation of
  the inflation square of `cf:inv-map`(i):
  `inv_{G/W} ∘ inf = incl ∘ inv_{G/V}`.
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology
open ContinuousCohomology (inflationMap canonicalInf finiteLayerSystem)

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

/-- The group isomorphism `↥(⊤ : Subgroup G) ⧸ (V.subgroupOf ⊤) ≃* G ⧸ V` for an
open normal subgroup `V ◁ G`, a `QuotientGroup.congr` along `Subgroup.topEquiv`.
This is the reindexing between the substrate quotient `⊤/V` and the profinite
finite-quotient `G/V`. -/
-- blueprint.tex cf:inv-map (whole-group layers `G/V` vs. substrate layers `⊤/V`)
-- Transparent wrapper: an iso relabel, `QuotientGroup.congr` along `Subgroup.topEquiv` with a
-- `Prop` side goal; tagged so the inflation square need not unfold it (PORT_STANDARD §3 rule 3).
@[implicit_reducible]
noncomputable def qEquiv (V : OpenSubgroup G) [(V : Subgroup G).Normal] :
    (↥((⊤ : OpenSubgroup G) : Subgroup G) ⧸
        (V : Subgroup G).subgroupOf ((⊤ : OpenSubgroup G) : Subgroup G)) ≃*
      G ⧸ (V : Subgroup G) :=
  QuotientGroup.congr ((V : Subgroup G).subgroupOf ((⊤ : OpenSubgroup G) : Subgroup G))
    (V : Subgroup G) Subgroup.topEquiv (by
      change ((V : Subgroup G).subgroupOf ⊤).map Subgroup.topEquiv.toMonoidHom = V
      ext x
      simp [Subgroup.mem_subgroupOf, Subgroup.mem_map])

/-- Coefficient inclusion `C^V (over ⊤/V) ⊆ C^V (over G/V)`: a vector of `A`
fixed by `V.subgroupOf ⊤` (acting through `A|_⊤`) is fixed by `V` (acting through
`A`). Both invariants submodules live inside the underlying module of `A`. -/
-- blueprint.tex cf:inv-map (coefficient identification `C^V ≅ C^V`)
theorem wholeGroupCoeff_le (A : Rep k G) (V : OpenSubgroup G) [(V : Subgroup G).Normal] :
    invariants ((Rep.res ((⊤ : OpenSubgroup G) : Subgroup G).subtype A).ρ.comp
        ((V : Subgroup G).subgroupOf ((⊤ : OpenSubgroup G) : Subgroup G)).subtype) ≤
      invariants (A.ρ.comp (V : Subgroup G).subtype) := by
  intro a ha v
  have hv : ((v : (V : Subgroup G)) : G) ∈ ((⊤ : OpenSubgroup G) : Subgroup G) := trivial
  exact ha ⟨⟨((v : (V : Subgroup G)) : G), hv⟩, by
    rw [Subgroup.mem_subgroupOf]; exact v.property⟩

/-- Reverse coefficient inclusion `C^V (over G/V) ⊆ C^V (over ⊤/V)`. Together with
`wholeGroupCoeff_le` this shows the two invariants submodules coincide. -/
-- blueprint.tex cf:inv-map (coefficient identification `C^V ≅ C^V`, reverse)
theorem wholeGroupCoeff_ge (A : Rep k G) (V : OpenSubgroup G) [(V : Subgroup G).Normal] :
    invariants (A.ρ.comp (V : Subgroup G).subtype) ≤
      invariants ((Rep.res ((⊤ : OpenSubgroup G) : Subgroup G).subtype A).ρ.comp
        ((V : Subgroup G).subgroupOf ((⊤ : OpenSubgroup G) : Subgroup G)).subtype) := by
  intro a ha w
  exact ha ⟨((w : (↥((⊤ : OpenSubgroup G) : Subgroup G))) : G), by
    have := w.property; rw [Subgroup.mem_subgroupOf] at this; exact this⟩

/-- The `G ⧸ V`-equivariant coefficient morphism `C^V (over ⊤/V) ⟶ C^V (over G/V)`
underlying the reindexing isomorphism `wholeGroupLayerIso`. Identity on the
underlying vectors of `A`; the source is restricted along `qEquiv V |>.symm`. -/
-- blueprint.tex cf:inv-map (coefficient morphism `C^V ≅ C^V` for the reindexing)
-- Transparent wrapper, the twin of `ContinuousCohomology.fixedIncl` (tagged there):
-- `Rep.ofHom` of `Submodule.inclusion`, equivariance a `Prop` side goal.
@[implicit_reducible]
noncomputable def wholeGroupCoeffHom (A : Rep k G) (V : OpenSubgroup G) [(V : Subgroup G).Normal] :
    Rep.res (qEquiv V).symm.toMonoidHom (layerCoeff A (⊤ : OpenSubgroup G) V) ⟶
      Rep.quotientToInvariants A (V : Subgroup G) :=
  Rep.ofHom ⟨Submodule.inclusion (wholeGroupCoeff_le A V), fun g => by
    refine QuotientGroup.induction_on g fun g => ?_
    ext a
    rfl⟩

/-- The inverse coefficient morphism `C^V (over G/V) ⟶ C^V (over ⊤/V)`, restricted
along `qEquiv V`. Identity on underlying vectors. -/
-- blueprint.tex cf:inv-map (coefficient morphism `C^V ≅ C^V`, inverse)
-- Transparent wrapper, the twin of `ContinuousCohomology.fixedIncl` (tagged there):
-- `Rep.ofHom` of `Submodule.inclusion`, equivariance a `Prop` side goal.
@[implicit_reducible]
noncomputable def wholeGroupCoeffHomInv (A : Rep k G) (V : OpenSubgroup G)
    [(V : Subgroup G).Normal] :
    Rep.res (qEquiv V).toMonoidHom (Rep.quotientToInvariants A (V : Subgroup G)) ⟶
      layerCoeff A (⊤ : OpenSubgroup G) V :=
  Rep.ofHom ⟨Submodule.inclusion (wholeGroupCoeff_ge A V), fun g => by
    refine QuotientGroup.induction_on g fun g => ?_
    ext a
    rfl⟩

/-- **The reindexing isomorphism** `Ĥ²(⊤/V, C^V) ≅ H²(G/V, C^V)` bridging the
substrate `⊤`-layer `layerCohH2 A ⊤ V` onto the profinite finite-layer object
`groupCohomology (Rep.quotientToInvariants A V) 2` used by `profinite-cohom:colim`. Built as a
genuine pair of `groupCohomology.map`s (along `qEquiv V` and its inverse, with
the identity-on-vectors coefficient morphisms) that are mutually inverse. -/
-- blueprint.tex cf:inv-map (reindexing `Ĥ²(⊤/V,C^V) ≅ H²(G/V,C^V)`)
-- Transparent wrapper: an `Iso` of two known `groupCohomology.map`s (the inverse laws are
-- `Prop` fields); tagged so consumers see `.hom`/`.inv` without a defeq marker.
@[implicit_reducible]
noncomputable def wholeGroupLayerIso (A : Rep k G) (V : OpenSubgroup G)
    [(V : Subgroup G).Normal] :
    layerCohH2 A (⊤ : OpenSubgroup G) V le_top ≅
      groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) 2 where
  hom := groupCohomology.map (qEquiv V).symm.toMonoidHom (wholeGroupCoeffHom A V) 2
  inv := groupCohomology.map (qEquiv V).toMonoidHom (wholeGroupCoeffHomInv A V) 2
  hom_inv_id := by
    change groupCohomology.map (qEquiv V).symm.toMonoidHom (wholeGroupCoeffHom A V) 2 ≫
        groupCohomology.map (qEquiv V).toMonoidHom (wholeGroupCoeffHomInv A V) 2 =
        𝟙 (groupCohomology (layerCoeff A (⊤ : OpenSubgroup G) V) 2)
    have hf : ((qEquiv V).symm.toMonoidHom.comp (qEquiv V).toMonoidHom) = MonoidHom.id _ := by
      ext x; simp
    rw [← groupCohomology.map_comp]
    refine Eq.trans (groupCohomology.map_congr (ψ := 𝟙 _) hf ?_ 2)
      (groupCohomology.map_id (n := 2))
    ext x; rfl
  inv_hom_id := by
    change groupCohomology.map (qEquiv V).toMonoidHom (wholeGroupCoeffHomInv A V) 2 ≫
        groupCohomology.map (qEquiv V).symm.toMonoidHom (wholeGroupCoeffHom A V) 2 =
        𝟙 (groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) 2)
    have hf : ((qEquiv V).toMonoidHom.comp (qEquiv V).symm.toMonoidHom) = MonoidHom.id _ := by
      ext x; simp
    rw [← groupCohomology.map_comp]
    refine Eq.trans (groupCohomology.map_congr (ψ := 𝟙 _) hf ?_ 2)
      (groupCohomology.map_id (n := 2))
    ext x; rfl

/-- `layerIndex ⊤ V = (V : Subgroup G).index`: the substrate layer index of the
pair `V ≤ ⊤` is the ambient index `[G:V]`, so the cyclic target
`cyclicTarget (layerIndex ⊤ V)` is `(1/[G:V])ℤ/ℤ`. -/
-- blueprint.tex cf:inv-map (the target `(1/[G:V])ℤ/ℤ`)
theorem layerIndex_top (V : OpenSubgroup G) :
    layerIndex (⊤ : OpenSubgroup G) V = (V : Subgroup G).index := by
  change (V : Subgroup G).relIndex ((⊤ : OpenSubgroup G) : Subgroup G) = (V : Subgroup G).index
  exact (V : Subgroup G).relIndex_top_right

/-- **Whole-group inflation compatibility of the reindexing** (`cf:inv-map`(i)):
`wholeGroupLayerIso` intertwines the substrate inflation `layerInf A ⊤ V W`
with the `finiteLayerSystem`/`inflationMap` transition `H²(G/V,C^V) → H²(G/W,C^W)`
for a chain `W ⊆ V` of open normal subgroups of `G`. -/
-- blueprint.tex cf:inv-map (i) (inv_{G/V} form a direct system over inflation)
theorem wholeGroupLayerIso_inf_compat (A : Rep k G) (V W : OpenSubgroup G)
    (hWV : W ≤ V) [(V : Subgroup G).Normal] [(W : Subgroup G).Normal] :
    layerInf A (⊤ : OpenSubgroup G) V W hWV le_top ≫ (wholeGroupLayerIso A W).hom =
      (wholeGroupLayerIso A V).hom ≫
        inflationMap (A := A) (show (W : Subgroup G) ≤ (V : Subgroup G) from hWV) 2 := by
  rw [layerInf, inflationMap, inflationMap]
  simp only [wholeGroupLayerIso]
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ 2
  · ext x
    rfl
  · ext x
    rfl

/-- The invariant isomorphism of a `FormationModule A`, transported onto the
profinite colimit objects: for every open normal `V ◁ G`,
`inv_{G/V} : H²(G/V, C^V) ≃+ (1/[G:V])ℤ/ℤ`. This is `fm.inv ⊤ V` reindexed along
`wholeGroupLayerIso` and `layerIndex_top`. -/
-- blueprint.tex cf:inv-map (i) (the invariant isos `inv_{G/V}` on the colimit system)
noncomputable def invLayer (A : Rep k G) (fm : FormationModule A) (V : OpenSubgroup G)
    [(V : Subgroup G).Normal] :
    groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) 2 ≃+
      cyclicTarget (V : Subgroup G).index :=
  layerIndex_top V ▸
    ((wholeGroupLayerIso A V).toLinearEquiv.toAddEquiv.symm.trans
      (fm.inv (⊤ : OpenSubgroup G) V le_top))

/-- Cast lemma: applying an index-transported `AddEquiv` equals transporting the
applied value. Used to peel the `layerIndex_top ▸` cast off `invLayer`. -/
theorem cyclicTarget_addEquiv_cast {D : Type*} [AddCommGroup D] {m₁ m₂ : ℕ}
    (hm : m₁ = m₂) (E : D ≃+ cyclicTarget m₁) (y : D) :
    (hm ▸ E) y = hm ▸ E y := by
  subst hm; rfl

/-- Cast lemma: the cyclic inclusion commutes with index re-casting on both the
source and the target. Used to move the `layerIndex_top` casts across the
inflation-square inclusion. -/
theorem cyclicIncl_cast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (d : m₁ ∣ n₁) (hn0 : n₁ ≠ 0) (a : cyclicTarget m₁) :
    hn ▸ cyclicIncl d hn0 a = cyclicIncl (hm ▸ hn ▸ d) (hn ▸ hn0) (hm ▸ a) := by
  subst hm; subst hn; rfl

/-- Elementwise form of `invLayer`: strip the `layerIndex_top` cast. -/
theorem invLayer_apply (A : Rep k G) (fm : FormationModule A) (V : OpenSubgroup G)
    [(V : Subgroup G).Normal]
    (x : groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) 2) :
    invLayer A fm V x
      = layerIndex_top V ▸ fm.inv (⊤ : OpenSubgroup G) V le_top
          ((wholeGroupLayerIso A V).toLinearEquiv.toAddEquiv.symm x) := by
  rw [invLayer, cyclicTarget_addEquiv_cast]
  rfl

/-- **Whole-group inflation square** (`cf:inv-map`(i)): `inv_{G/W} ∘ inf = incl ∘
inv_{G/V}` for a chain `W ⊆ V` of open normal subgroups of `G`. This is the
whole-group (`U = ⊤`) specialisation of axiom (II)'s inflation square, transported
along `wholeGroupLayerIso`; it is exactly the compatibility that lets the
`inv_{G/V}` induce a map on the inflation colimit `profinite-cohom:colim`. -/
-- blueprint.tex cf:inv-map (i) (inv_{G/W}∘inf = incl∘inv_{G/V})
theorem invLayer_inf_compat (A : Rep k G) (fm : FormationModule A) (V W : OpenSubgroup G)
    (hWV : W ≤ V) [(V : Subgroup G).Normal] [(W : Subgroup G).Normal]
    (x : groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) 2) :
    invLayer A fm W
        (inflationMap (A := A) (show (W : Subgroup G) ≤ (V : Subgroup G) from hWV) 2 x) =
      cyclicIncl (Subgroup.index_dvd_of_le hWV)
        (by
          have := fm.index_ne_zero (⊤ : OpenSubgroup G) W le_top
          rwa [layerIndex_top] at this)
        (invLayer A fm V x) := by
  -- The reindexing isomorphism intertwines substrate inflation and `inflationMap`,
  -- so the substrate preimage of `inflationMap x` is `layerInf` of the preimage of `x`.
  have hmor : (wholeGroupLayerIso A V).inv ≫ layerInf A (⊤ : OpenSubgroup G) V W hWV le_top
      = inflationMap (A := A) (show (W : Subgroup G) ≤ (V : Subgroup G) from hWV) 2
          ≫ (wholeGroupLayerIso A W).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact wholeGroupLayerIso_inf_compat A V W hWV
  have key : (wholeGroupLayerIso A W).toLinearEquiv.toAddEquiv.symm
        (inflationMap (A := A) (show (W : Subgroup G) ≤ (V : Subgroup G) from hWV) 2 x)
      = (layerInf A (⊤ : OpenSubgroup G) V W hWV le_top).hom
          ((wholeGroupLayerIso A V).toLinearEquiv.toAddEquiv.symm x) := by
    have happ := congrArg
      (fun f : groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) 2 ⟶
          layerCohH2 A (⊤ : OpenSubgroup G) W (hWV.trans le_top) => f x) hmor
    simp only [ModuleCat.comp_apply] at happ
    exact happ.symm
  rw [invLayer_apply, invLayer_apply, key,
    fm.inf_square (⊤ : OpenSubgroup G) V W hWV le_top,
    cyclicIncl_cast (layerIndex_top V) (layerIndex_top W)]

end ClassFieldTheory
