/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.InflationRestriction

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images

/-!
# Foundations: group-functoriality of inflation and the recursive inflation kernel

The `FunctorialKerInflation` section of `InflationRestriction.lean` makes the inflation kernel
`A ↦ ker (inf A H n)` and the recursion short exact sequence
`kerInflationRecShortComplexFunctor H m` natural in the coefficient `A`, over a fixed ambient
group `G` and normal subgroup `H`.  This module makes them functorial in the ambient group along
`q : G₂ →* G₁` with `H₂ ≤ H₁.comap q`.

Everything is built functor first.  Each change-of-group map is a natural transformation of
the shape `F₁ ⋙ Res ⟶ Res ⋙ F₂` (or `K₁ ⟶ Res q ⋙ K₂`), so its naturality in the coefficient
is the `naturality` field.  The end product `kerInflationRecShortComplexFunctorChange` is a
morphism of short complexes of functors `Rep k G₁ ⥤ ModuleCat k`; the old object-level names
(`kerInflationFunctorChange q H₂ H₁ h A n`, `shiftUpChange q A`, …) are the components `.app A`.

* `kerFunctor`/`kerFunctorChange`: the pointwise kernel of a natural transformation and its base
  change along a square of natural transformations; the three kernel legs of the recursion SES
  are instances.
* `groupCohomologyChangeNatTrans f θ n`: `Hⁿ` applied to a change-of-group coefficient map `θ`,
  natural in the parameter (it is `F₁ ◁ resNatTrans f n ≫ θ ▷ Hⁿ`).
* `shiftUpChangeNatTrans`: the base change of the generic cokernel functor `cokerFunctor shiftUpι`
  (`DimensionShiftFunctor.lean`) along `Res q`.
* The two δ squares come from `map_comm_δ` fed with the fields of the short-complex change
  morphisms `invSESaChange`/`invSESbChange` (components of natural transformations).

Identity and composition laws are stated pointwise, on the components.  Their natural
transformation forms are one `ext` away, but stating them makes Lean identify functors whose
objects are spelled `Res id (shiftUp A)` and `shiftUp A` (TechDebt §C13), which is where
the cost goes.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Rep Representation

namespace TateCohomology

section KernelFunctor

universe v₁ v₂ v w₁ w₂ w

variable {C₁ : Type w₁} {C₂ : Type w₂} {D : Type w}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v} D] [HasZeroMorphisms D] [HasKernels D]

/-- The pointwise kernel `X ↦ ker (α.app X)` of a natural transformation `α : F ⟶ G`, as a
functor.  `kerInflationFunctor H n`, `kerInfShiftKerPcatFunctor H m`,
`kerInfShiftKerCompFunctor H m` and `kerInfShiftKerQFunctor H m` are definitionally
`kerFunctor` of `infNatTrans`, `kerInfShiftPcatNatTrans`, `kerInfShiftCompNatTrans` and
`infShiftUpNatTrans`. -/
@[simps, implicit_reducible]
noncomputable def kerFunctor {F G : C₁ ⥤ D} (α : F ⟶ G) : C₁ ⥤ D where
  obj X := kernel (α.app X)
  map {X Y} f := kernel.map (α.app X) (α.app Y) (F.map f) (G.map f) (α.naturality f).symm
  map_id X := by ext; simp
  map_comp f g := by ext; simp

/-- **Base change of pointwise kernels.**  A square of natural transformations
`α ≫ t = s ≫ R ◁ β` (with `α : F₁ ⟶ G₁` over `C₁`, `β : F₂ ⟶ G₂` over `C₂`, `R : C₁ ⥤ C₂`)
induces `kerFunctor α ⟶ R ⋙ kerFunctor β`, the `kernel.map` along `(s.app X, t.app X)`. -/
@[implicit_reducible]
noncomputable def kerFunctorChange {F₁ G₁ : C₁ ⥤ D} {F₂ G₂ : C₂ ⥤ D} (α : F₁ ⟶ G₁)
    (β : F₂ ⟶ G₂) (R : C₁ ⥤ C₂) (s : F₁ ⟶ R ⋙ F₂) (t : G₁ ⟶ R ⋙ G₂)
    (w : α ≫ t = s ≫ Functor.whiskerLeft R β) : kerFunctor α ⟶ R ⋙ kerFunctor β where
  app X := kernel.map (α.app X) (β.app (R.obj X)) (s.app X) (t.app X)
    (NatTrans.congr_app w X)
  naturality X Y f := by
    refine (cancel_mono (kernel.ι (β.app (R.obj Y)))).1 ?_
    simp only [Functor.comp_obj, Functor.comp_map, kerFunctor_obj, kerFunctor_map,
      Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc]
    rw [s.naturality]
    rfl

/-- The kernel inclusions intertwine `kerFunctorChange` with the source leg `s`. -/
@[reassoc]
lemma kerFunctorChange_app_ι {F₁ G₁ : C₁ ⥤ D} {F₂ G₂ : C₂ ⥤ D} (α : F₁ ⟶ G₁)
    (β : F₂ ⟶ G₂) (R : C₁ ⥤ C₂) (s : F₁ ⟶ R ⋙ F₂) (t : G₁ ⟶ R ⋙ G₂)
    (w : α ≫ t = s ≫ Functor.whiskerLeft R β) (X : C₁) :
    (kerFunctorChange α β R s t w).app X ≫ kernel.ι (β.app (R.obj X))
      = kernel.ι (α.app X) ≫ s.app X :=
  kernel.lift_ι _ _ _

end KernelFunctor

section CohomologyChange

section MapComp

variable {k : Type u} [CommRing k] {G H : Type u} [Group G] [Group H]

/-- **Cross-group functoriality of `groupCohomology.map`, right factor over the source
group**: `map f φ ≫ map (𝟙 G) ψ = map f (φ ≫ ψ)`.  `groupCohomology.map_comp` with `g := 𝟙`,
proved from `HomologicalComplex.homologyMap_comp` to avoid unfolding `f.comp 𝟙`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — map f φ ≫ map id ψ = map f (φ ≫ ψ)
theorem map_comp_id (f : G →* H) {A : Rep k H} {B C : Rep k G}
    (φ : Rep.res f A ⟶ B) (ψ : B ⟶ C) (n : ℕ) :
    groupCohomology.map f φ n ≫ groupCohomology.map (MonoidHom.id G) ψ n
      = groupCohomology.map f (φ ≫ ψ) n :=
  (HomologicalComplex.homologyMap_comp (groupCohomology.cochainsMap f φ)
    (groupCohomology.cochainsMap (MonoidHom.id G) ψ) n).symm

/-- **Cross-group functoriality of `groupCohomology.map`, left factor over the target
group**: `map (𝟙 H) φ ≫ map g ψ = map g (Res g φ ≫ ψ)`; `map_comp` with `f := 𝟙`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — map id φ ≫ map g ψ = map g (Res g φ ≫ ψ)
theorem map_id_comp' (g : G →* H) {A B : Rep k H} {C : Rep k G}
    (φ : A ⟶ B) (ψ : Rep.res g B ⟶ C) (n : ℕ) :
    groupCohomology.map (MonoidHom.id H) φ n ≫ groupCohomology.map g ψ n
      = groupCohomology.map g ((Rep.resFunctor g).map φ ≫ ψ) n :=
  (HomologicalComplex.homologyMap_comp (groupCohomology.cochainsMap (MonoidHom.id H) φ)
    (groupCohomology.cochainsMap g ψ) n).symm

end MapComp

variable {k : Type u} [CommRing k] {Γ₁ Γ₂ : Type u} [Group Γ₁] [Group Γ₂] {C : Type*} [Category C]

/-- **Change of group on cohomology, natural in a parameter.**  For `f : Γ₂ →* Γ₁` and
`θ : F₁ ⋙ Res f ⟶ F₂` (`F₁ : C ⥤ Rep k Γ₁`, `F₂ : C ⥤ Rep k Γ₂`), the natural
transformation `F₁ ⋙ Hⁿ(Γ₁, -) ⟶ F₂ ⋙ Hⁿ(Γ₂, -)` with components
`groupCohomology.map f (θ.app X) n`.  In terms of Mathlib's legs it is
`F₁ ◁ resNatTrans f n ≫ θ ▷ Hⁿ(Γ₂, -)` (`groupCohomologyChangeNatTrans_eq`). -/
noncomputable def groupCohomologyChangeNatTrans (f : Γ₂ →* Γ₁) {F₁ : C ⥤ Rep k Γ₁}
    {F₂ : C ⥤ Rep k Γ₂} (θ : F₁ ⋙ Rep.resFunctor f ⟶ F₂) (n : ℕ) :
    F₁ ⋙ groupCohomology.functor k Γ₁ n ⟶ F₂ ⋙ groupCohomology.functor k Γ₂ n where
  app X := groupCohomology.map f (θ.app X) n
  naturality X Y φ :=
    (map_id_comp' f (F₁.map φ) (θ.app Y) n).trans
      ((congrArg (fun ψ => groupCohomology.map f ψ n) (θ.naturality φ)).trans
        (map_comp_id f (θ.app X) (F₂.map φ) n).symm)

/-- `groupCohomologyChangeNatTrans f θ n` is Mathlib's restriction leg followed by `θ`. -/
theorem groupCohomologyChangeNatTrans_eq (f : Γ₂ →* Γ₁) {F₁ : C ⥤ Rep k Γ₁}
    {F₂ : C ⥤ Rep k Γ₂} (θ : F₁ ⋙ Rep.resFunctor f ⟶ F₂) (n : ℕ) :
    groupCohomologyChangeNatTrans f θ n
      = Functor.whiskerLeft F₁ (groupCohomology.resNatTrans k f n)
        ≫ Functor.whiskerRight θ (groupCohomology.functor k Γ₂ n) := by
  ext X : 2
  exact ((map_comp_id f (𝟙 _) (θ.app X) n).trans
    (congrArg (fun ψ => groupCohomology.map f ψ n) (Category.id_comp _))).symm

/-- **`Hⁿ` of a square**: the image of a square `a ▷ Res f ≫ θY = θX ≫ b` of coefficient
maps. -/
theorem groupCohomologyChangeNatTrans_comm (f : Γ₂ →* Γ₁) {X₁ Y₁ : C ⥤ Rep k Γ₁}
    {X₂ Y₂ : C ⥤ Rep k Γ₂} (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂) (θX : X₁ ⋙ Rep.resFunctor f ⟶ X₂)
    (θY : Y₁ ⋙ Rep.resFunctor f ⟶ Y₂)
    (w : Functor.whiskerRight a (Rep.resFunctor f) ≫ θY = θX ≫ b) (n : ℕ) :
    Functor.whiskerRight a (groupCohomology.functor k Γ₁ n)
        ≫ groupCohomologyChangeNatTrans f θY n
      = groupCohomologyChangeNatTrans f θX n
        ≫ Functor.whiskerRight b (groupCohomology.functor k Γ₂ n) := by
  ext X : 2
  exact (map_id_comp' f (a.app X) (θY.app X) n).trans
    ((congrArg (fun ψ => groupCohomology.map f ψ n) (NatTrans.congr_app w X)).trans
      (map_comp_id f (θX.app X) (b.app X) n).symm)

end CohomologyChange

section GroupChangeInflation

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]

/-- The quotient map `G₂ ⧸ H₂ →* G₁ ⧸ H₁` induced by `q : G₂ →* G₁` with `H₂ ≤ H₁.comap q`.
Thin wrapper over `QuotientGroup.map`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — induced quotient map q̄
noncomputable abbrev quotMap (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) : G₂ ⧸ H₂ →* G₁ ⧸ H₁ :=
  QuotientGroup.map H₂ H₁ q h

/-- The containment `A^{H₁} ≤ (Res q A)^{H₂}` inside `A.V`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient containment A^{H₁} ⊆ (Res q A)^{H₂}
lemma invariants_le_resInvariants (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    Representation.invariants (A.ρ.comp H₁.subtype) ≤
      Representation.invariants ((Rep.res q A).ρ.comp H₂.subtype) := by
  intro x hx s
  simpa using hx ⟨q s.val, h s.property⟩

/-- **The invariants change of group, natural in the coefficient**:
`Res q̄ (A^{H₁}) ⟶ (Res q A)^{H₂}`, the inclusion of invariant submodules of `A.V`, as a natural
transformation `(·)^{H₁} ⋙ Res q̄ ⟶ Res q ⋙ (·)^{H₂}`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient morphism of inf-naturality along q
@[implicit_reducible]
noncomputable def quotInvariantsChangeNatTrans (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) :
    Rep.quotientToInvariantsFunctor k H₁ ⋙ Rep.resFunctor (quotMap q H₂ H₁ h) ⟶
      Rep.resFunctor q ⋙ Rep.quotientToInvariantsFunctor k H₂ where
  app A := (Rep.ofHom
    ⟨Submodule.inclusion (invariants_le_resInvariants q H₂ H₁ h A),
      fun g => QuotientGroup.induction_on g fun g => by
        refine LinearMap.ext fun x => Subtype.ext ?_
        simp only [LinearMap.comp_apply, MonoidHom.comp_apply, QuotientGroup.map_mk,
          Submodule.coe_inclusion, Representation.ofQuotient_coe_apply,
          Representation.subrepresentation_apply, LinearMap.coe_restrict_apply]⟩ :
      Rep.res (quotMap q H₂ H₁ h) (A.quotientToInvariants H₁) ⟶
      (Rep.res q A).quotientToInvariants H₂)
  naturality _ _ _ := by
    apply Rep.hom_ext
    ext x
    rfl

/-- The coefficient morphism `Res q̄ (A^{H₁}) ⟶ (Res q A)^{H₂}` at `A`: the component of
`quotInvariantsChangeNatTrans`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient morphism of inf-naturality along q
noncomputable abbrev quotInvariantsChange (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    Rep.res (quotMap q H₂ H₁ h) (A.quotientToInvariants H₁) ⟶
      (Rep.res q A).quotientToInvariants H₂ :=
  (quotInvariantsChangeNatTrans q H₂ H₁ h).app A

@[simp] lemma quotInvariantsChange_hom_apply (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁)
    (x : Representation.invariants (A.ρ.comp H₁.subtype)) :
    (quotInvariantsChange q H₂ H₁ h A).hom x = Submodule.inclusion
      (invariants_le_resInvariants q H₂ H₁ h A) x := rfl

/-- Naturality of `quotInvariantsChange` in the coefficient: the naturality field.  For
`ψ : A ⟶ B`, with `Q₁ = quotientToInvariantsFunctor k H₁` and
`Q₂ = quotientToInvariantsFunctor k H₂`:
```
Res q̄ (A^{H₁}) --quotInvChange A--> (Res q A)^{H₂}
  | Res q̄ (Q₁ ψ)                       | Q₂ (Res q ψ)
  v                                    v
Res q̄ (B^{H₁}) --quotInvChange B--> (Res q B)^{H₂}
```
-/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality of quotInvariantsChange in A
lemma quotInvariantsChange_naturality (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) {A B : Rep k G₁}
    (ψ : A ⟶ B) :
    (Rep.resFunctor (quotMap q H₂ H₁ h)).map
          ((Rep.quotientToInvariantsFunctor k H₁).map ψ)
        ≫ quotInvariantsChange q H₂ H₁ h B
      = quotInvariantsChange q H₂ H₁ h A
        ≫ (Rep.quotientToInvariantsFunctor k H₂).map ((Rep.resFunctor q).map ψ) :=
  (quotInvariantsChangeNatTrans q H₂ H₁ h).naturality ψ

/-- `q̄ ∘ mk'_{H₂} = mk'_{H₁} ∘ q`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — quotient-map compatibility for q̄
lemma quotMap_comp_mk' (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) :
    (quotMap q H₂ H₁ h).comp (QuotientGroup.mk' H₂) = (QuotientGroup.mk' H₁).comp q := by
  ext g
  rfl

/-- **Naturality of inflation along `q`** (pointwise):
```
Hⁿ(G₁/H₁, A^{H₁}) --inf--> Hⁿ(G₁, A)
     | map q̄                  | map q
     v                        v
Hⁿ(G₂/H₂, (Res q A)^{H₂}) --inf--> Hⁿ(G₂, Res q A)
```
-/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality of inflation along q : G₂ ↠ G₁
theorem inf_change_of_group (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (n : ℕ) :
    groupCohomology.map (quotMap q H₂ H₁ h) (quotInvariantsChange q H₂ H₁ h A) n
        ≫ inf (Rep.res q A) H₂ n
      = inf A H₁ n ≫ groupCohomology.map q (𝟙 (Rep.res q A)) n := by
  rw [inf, inf, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr (quotMap_comp_mk' q H₂ H₁ h) ?_ n
  ext x
  rfl

/-- The source leg `Hⁿ(G₁/H₁, A^{H₁}) ⟶ Hⁿ(G₂/H₂, (Res q A)^{H₂})` of the inflation square,
natural in `A`. -/
noncomputable abbrev infSourceChangeNatTrans (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (n : ℕ) :
    Rep.quotientToInvariantsFunctor k H₁ ⋙ groupCohomology.functor k (G₁ ⧸ H₁) n ⟶
      Rep.resFunctor q ⋙ Rep.quotientToInvariantsFunctor k H₂
        ⋙ groupCohomology.functor k (G₂ ⧸ H₂) n :=
  groupCohomologyChangeNatTrans (quotMap q H₂ H₁ h) (quotInvariantsChangeNatTrans q H₂ H₁ h) n

/-- **Inflation is natural along `q`**, as an equation of natural transformations between
Mathlib's `infNatTrans` and `resNatTrans`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality of inflation along q : G₂ ↠ G₁
theorem infNatTrans_change (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (n : ℕ) :
    groupCohomology.infNatTrans k H₁ n ≫ groupCohomology.resNatTrans k q n
      = infSourceChangeNatTrans q H₂ H₁ h n
        ≫ Functor.whiskerLeft (Rep.resFunctor q) (groupCohomology.infNatTrans k H₂ n) := by
  ext A : 2
  exact (inf_change_of_group q H₂ H₁ h A n).symm

end GroupChangeInflation

section GroupChangeKerInflation

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]

/-- **The inflation-kernel change of group, natural in the coefficient**:
`ker (inf A H₁ n) ⟶ ker (inf (Res q A) H₂ n)` as a natural transformation
`kerInflationFunctor H₁ n ⟶ Res q ⋙ kerInflationFunctor H₂ n`, the kernel base change of
`infNatTrans_change`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group map on ker(inf) along q
noncomputable def kerInflationChangeNatTrans (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (n : ℕ) :
    kerInflationFunctor (k := k) H₁ n ⟶ Rep.resFunctor q ⋙ kerInflationFunctor H₂ n :=
  kerFunctorChange (groupCohomology.infNatTrans k H₁ n) (groupCohomology.infNatTrans k H₂ n)
    (Rep.resFunctor q) (infSourceChangeNatTrans q H₂ H₁ h n)
    (groupCohomology.resNatTrans k q n) (infNatTrans_change q H₂ H₁ h n)

/-- The inflation-kernel change at `A`: the component of `kerInflationChangeNatTrans`
(definitionally `kernel.map` along `inf_change_of_group`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group map on ker(inf) along q
noncomputable abbrev kerInflationFunctorChange (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁)
    (n : ℕ) :
    (kerInflationFunctor (k := k) H₁ n).obj A ⟶
      (kerInflationFunctor (k := k) H₂ n).obj (Rep.res q A) :=
  (kerInflationChangeNatTrans q H₂ H₁ h n).app A

/-- `kernel.ι` compatibility of the inflation-kernel change: `kerFunctorChange_app_ι`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — ker(inf) change-of-group vs. kernel.ι
lemma kerInflationFunctorChange_comp_ι (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁)
    (n : ℕ) :
    kerInflationFunctorChange q H₂ H₁ h A n ≫ kernel.ι (inf (Rep.res q A) H₂ n)
      = kernel.ι (inf A H₁ n)
        ≫ groupCohomology.map (quotMap q H₂ H₁ h) (quotInvariantsChange q H₂ H₁ h A) n :=
  kerFunctorChange_app_ι _ _ _ _ _ _ A

/-- `kerInflationFunctorChange_comp_ι` post-composed with `h'`, right-associated.
Stated by hand: `@[reassoc]` does not re-associate across the object seam. -/
lemma kerInflationFunctorChange_comp_ι_assoc (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁)
    (n : ℕ)
    {Z : ModuleCat k} (h' : _ ⟶ Z) :
    kerInflationFunctorChange q H₂ H₁ h A n ≫ kernel.ι (inf (Rep.res q A) H₂ n) ≫ h'
      = kernel.ι (inf A H₁ n)
        ≫ groupCohomology.map (quotMap q H₂ H₁ h) (quotInvariantsChange q H₂ H₁ h A) n ≫ h' :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ h') (kerInflationFunctorChange_comp_ι q H₂ H₁ h A n)).trans
      (Category.assoc _ _ _))

/-- Coefficient naturality of the inflation-kernel change: the naturality field. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient-naturality of ker(inf) change map
@[reassoc] lemma kerInflationFunctorChange_naturality (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) {A B : Rep k G₁}
    (ψ : A ⟶ B) (n : ℕ) :
    (kerInflationFunctor (k := k) H₁ n).map ψ ≫ kerInflationFunctorChange q H₂ H₁ h B n
      = kerInflationFunctorChange q H₂ H₁ h A n
        ≫ (kerInflationFunctor (k := k) H₂ n).map ((Rep.resFunctor q).map ψ) :=
  (kerInflationChangeNatTrans q H₂ H₁ h n).naturality ψ

/-- **Identity law** of the inflation-kernel change. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — identity law for ker(inf) change-of-group
theorem kerInflationFunctorChange_change_id (H : Subgroup G₁) [H.Normal]
    (h : H ≤ H.comap (MonoidHom.id G₁)) (A : Rep k G₁) (n : ℕ) :
    kerInflationFunctorChange (MonoidHom.id G₁) H H h A n = 𝟙 _ := by
  have hmap : groupCohomology.map (quotMap (MonoidHom.id G₁) H H h)
      (quotInvariantsChange (MonoidHom.id G₁) H H h A) n
      = groupCohomology.map (MonoidHom.id (G₁ ⧸ H)) (𝟙 (A.quotientToInvariants H)) n := by
    refine groupCohomology.map_congr ?_ ?_ n
    · ext g; rfl
    · ext x; rfl
  refine (cancel_mono (kernel.ι (inf (Rep.res (MonoidHom.id G₁) A) H n))).1 ?_
  refine (kerInflationFunctorChange_comp_ι (MonoidHom.id G₁) H H h A n).trans ?_
  rw [hmap, groupCohomology.map_id, Category.comp_id]
  exact (Category.id_comp _).symm

/-- **Composition law** of the inflation-kernel change. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — composition law for ker(inf) change-of-group
theorem kerInflationFunctorChange_change_comp {G₃ : Type u} [Group G₃]
    (q₂ : G₂ →* G₁) (q₁ : G₃ →* G₂)
    (H₃ : Subgroup G₃) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₃.Normal] [H₂.Normal] [H₁.Normal]
    (h₂₃ : H₂ ≤ H₁.comap q₂) (h₁₂ : H₃ ≤ H₂.comap q₁)
    (h₁₃ : H₃ ≤ H₁.comap (q₂.comp q₁)) (A : Rep k G₁) (n : ℕ) :
    kerInflationFunctorChange (q₂.comp q₁) H₃ H₁ h₁₃ A n
      = kerInflationFunctorChange q₂ H₂ H₁ h₂₃ A n
        ≫ kerInflationFunctorChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A) n := by
  refine (cancel_mono (kernel.ι (inf (Rep.res (q₂.comp q₁) A) H₃ n))).1 ?_
  refine (kerInflationFunctorChange_comp_ι (q₂.comp q₁) H₃ H₁ h₁₃ A n).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·)
    (kerInflationFunctorChange_comp_ι q₁ H₃ H₂ h₁₂ (Rep.res q₂ A) n).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (kerInflationFunctorChange_comp_ι q₂ H₂ H₁ h₂₃ A n).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (groupCohomology.map_comp _ _ _ _ n)
  exact groupCohomology.map_congr (by ext g; rfl) (by ext x; rfl) n

end GroupChangeKerInflation

section GroupChangeShiftUp

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]

/-- **Pullback of induced modules along `q`**: `Res q (Ind_{G₁} A) ⟶ Ind_{G₂} (Res q A)`,
`x ↦ x ∘ q`. It is `G₂`-equivariant because `(q g)⁻¹ * q τ = q (g⁻¹ * τ)`. Universe-general
in the coefficient; its restriction to `Rep.{u}` is the component of `indChangeNatTrans`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — Ind change-of-group pullback along q
noncomputable def indChange (q : G₂ →* G₁) (A : Rep k G₁) :
    Rep.res q (ind A) ⟶ ind (Rep.res q A) :=
  Rep.ofHom <| (LinearMap.funLeft k A ⇑q).intertwiningMap_of_isIntertwiningMap
    (Rep.res q (ind A)).ρ (indRep (Rep.res q A)) (by
      intro g x
      funext τ
      change A.ρ (q g) (x ((q g)⁻¹ * q τ)) = A.ρ (q g) (x (q (g⁻¹ * τ)))
      rw [map_mul, map_inv])

@[simp] lemma indChange_hom_apply (q : G₂ →* G₁) (A : Rep k G₁) (x : G₁ → A) (τ : G₂) :
    (indChange q A).hom x τ = x (q τ) := rfl

/-- Naturality of `indChange` in the coefficient: both composites send `x : G₁ → M` to
`τ ↦ φ (x (q τ))`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality of indChange in the coefficient
lemma indChange_naturality (q : G₂ →* G₁) {M N : Rep k G₁} (φ : M ⟶ N) :
    (Rep.resFunctor q).map (indMap φ) ≫ indChange q N
      = indChange q M ≫ indMap ((Rep.resFunctor q).map φ) := by
  apply Rep.hom_ext
  ext x
  funext τ
  rfl

/-- **Pullback of induced modules along `q`, natural in the coefficient**: `indChange` as a
natural transformation `indFunctor ⋙ Res q ⟶ Res q ⋙ indFunctor` (on `Rep.{u}`, where
`indFunctor` lives). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — Ind change-of-group pullback along q
@[implicit_reducible]
noncomputable def indChangeNatTrans (q : G₂ →* G₁) :
    indFunctor ⋙ Rep.resFunctor q ⟶ Rep.resFunctor (k := k) q ⋙ indFunctor where
  app A := indChange q A
  naturality _ _ φ := indChange_naturality q φ

/-- The constant inclusion is compatible with the `Ind` pullback. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shiftUpHom vs. Ind pullback along q
lemma shiftUpHom_indChange (q : G₂ →* G₁) (A : Rep k G₁) :
    (Rep.resFunctor q).map (shiftUpHom A) ≫ indChange q A
      = shiftUpHom (Rep.res q A) := by
  apply Rep.hom_ext
  ext a
  funext τ
  rfl

/-- **The `shiftUp` change of group, natural in the coefficient**:
`Res q (shiftUp A) ⟶ shiftUp (Res q A)`, the generic cokernel base change
`cokerFunctorChange` of `shiftUpι` along `Res q`, induced by `indChangeNatTrans`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shiftUp change-of-group along q
@[implicit_reducible]
noncomputable def shiftUpChangeNatTrans (q : G₂ →* G₁) :
    shiftUpFunctor ⋙ Rep.resFunctor q ⟶ Rep.resFunctor (k := k) q ⋙ shiftUpFunctor :=
  cokerFunctorChange (Rep.resFunctor q) shiftUpι shiftUpι (indChangeNatTrans q)
    (fun A => shiftUpHom_indChange q A)

/-- The `shiftUp` change at `A`: the component of `shiftUpChangeNatTrans`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shiftUp change-of-group along q
noncomputable abbrev shiftUpChange (q : G₂ →* G₁) (A : Rep k G₁) :
    Rep.res q (shiftUp A) ⟶ shiftUp (Rep.res q A) :=
  (shiftUpChangeNatTrans q).app A

/-- `shiftUpChange` vs the cokernel projections: the generic π-lemma. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shiftUpChange vs. cokernel.π
lemma cokernelπ_shiftUpChange (q : G₂ →* G₁) (A : Rep k G₁) :
    (Rep.resFunctor q).map (cokernel.π (shiftUpHom A)) ≫ shiftUpChange q A
      = indChange q A ≫ cokernel.π (shiftUpHom (Rep.res q A)) :=
  map_cokernelπ_cokerFunctorChange_app (Rep.resFunctor q) shiftUpι shiftUpι (indChangeNatTrans q)
    (fun A => shiftUpHom_indChange q A) A

/-- `cokernelπ_shiftUpChange` post-composed with `h'`, right-associated.
Stated by hand: `@[reassoc]` does not re-associate across the object seam. -/
lemma cokernelπ_shiftUpChange_assoc (q : G₂ →* G₁) (A : Rep k G₁)
    {Z : Rep k G₂} (h' : _ ⟶ Z) :
    Rep.resMap q (cokernel.π (shiftUpHom A)) ≫ shiftUpChange q A ≫ h'
      = indChange q A ≫ cokernel.π (shiftUpHom (Rep.res q A)) ≫ h' :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ h') (cokernelπ_shiftUpChange q A)).trans
      (Category.assoc _ _ _))

/-- Identity law of the `Ind` pullback. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — identity law for indChange
theorem indChange_id (A : Rep k G₁) : indChange (MonoidHom.id G₁) A = 𝟙 (ind A) := by
  apply Rep.hom_ext; ext x; funext τ; rfl

/-- Composition law of the `Ind` pullback. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — composition law for indChange
theorem indChange_comp {G₃ : Type u} [Group G₃]
    (q₂ : G₂ →* G₁) (q₁ : G₃ →* G₂) (A : Rep k G₁) :
    indChange (q₂.comp q₁) A
      = (Rep.resFunctor q₁).map (indChange q₂ A) ≫ indChange q₁ (Rep.res q₂ A) := by
  apply Rep.hom_ext; ext x; funext τ; rfl

/-- Identity law of the `shiftUp` change: cancel the epimorphic `Res (𝟙) (cokernel.π)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — identity law for shiftUpChange
theorem shiftUpChange_id (A : Rep k G₁) : shiftUpChange (MonoidHom.id G₁) A = 𝟙 (shiftUp A) := by
  have := epi_map_cokernel_π (Rep.resFunctor (MonoidHom.id G₁)) (shiftUpHom A)
  refine (cancel_epi ((Rep.resFunctor (MonoidHom.id G₁)).map (cokernel.π (shiftUpHom A)))).1 ?_
  rw [cokernelπ_shiftUpChange, indChange_id]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Composition law of the `shiftUp` change: cancel the epimorphic `Res (q₂ ∘ q₁) (cokernel.π)`
and use the π-lemma three times. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — composition law for shiftUpChange
theorem shiftUpChange_comp {G₃ : Type u} [Group G₃]
    (q₂ : G₂ →* G₁) (q₁ : G₃ →* G₂) (A : Rep k G₁) :
    shiftUpChange (q₂.comp q₁) A
      = (Rep.resFunctor q₁).map (shiftUpChange q₂ A) ≫ shiftUpChange q₁ (Rep.res q₂ A) := by
  have := epi_map_cokernel_π (Rep.resFunctor (q₂.comp q₁)) (shiftUpHom A)
  refine (cancel_epi ((Rep.resFunctor (q₂.comp q₁)).map (cokernel.π (shiftUpHom A)))).1 ?_
  refine (cokernelπ_shiftUpChange (q₂.comp q₁) A).trans ?_
  refine (congrArg (· ≫ cokernel.π (shiftUpHom (Rep.res q₁ (Rep.res q₂ A))))
    (indChange_comp q₂ q₁ A)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (cokernelπ_shiftUpChange q₁ (Rep.res q₂ A)).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ shiftUpChange q₁ (Rep.res q₂ A)) ?_
  exact ((Rep.resFunctor q₁).map_comp _ _).symm.trans
    ((congrArg (Rep.resFunctor q₁).map (cokernelπ_shiftUpChange q₂ A).symm).trans
      ((Rep.resFunctor q₁).map_comp _ _))

/-- Naturality of `shiftUpChange`: the naturality field. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality of shiftUpChange in the coefficient
theorem shiftUpChange_naturality (q : G₂ →* G₁) {M N : Rep k G₁} (φ : M ⟶ N) :
    (Rep.resFunctor q).map (shiftUpMap φ) ≫ shiftUpChange q N
      = shiftUpChange q M ≫ shiftUpMap ((Rep.resFunctor q).map φ) :=
  (shiftUpChangeNatTrans q).naturality φ

/-- **The change of group of the defining dimension-shift SES**, natural in `A`: legs
`(𝟙, indChange, shiftUpChange)`; its fields are `shiftUpHom_indChange` and
`cokernelπ_shiftUpChange`. -/
noncomputable def shiftUpSCChangeNatTrans (q : G₂ →* G₁) :
    shiftUpShortComplexFunctor ⋙ (Rep.resFunctor q).mapShortComplex ⟶
      Rep.resFunctor (k := k) q ⋙ shiftUpShortComplexFunctor where
  app A :=
    { τ₁ := 𝟙 _
      τ₂ := indChange q A
      τ₃ := shiftUpChange q A
      comm₁₂ := (Category.id_comp _).trans (shiftUpHom_indChange q A).symm
      comm₂₃ := (cokernelπ_shiftUpChange q A).symm }
  naturality _ _ φ := by
    refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (indChangeNatTrans q).naturality φ
    · exact (shiftUpChangeNatTrans q).naturality φ

end GroupChangeShiftUp

section GroupChangeInvSESb

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]

/-- **Middle (`τ₂`) leg of the SES `(b)` change of group, natural in `A`**:
`(shiftUp ·) ◁ quotInvariantsChangeNatTrans ≫ shiftUpChangeNatTrans ▷ (·)^{H₂}`. -/
noncomputable def invSESbChangeτ₂NatTrans (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) :
    invSESbX₂Functor (k := k) H₁ ⋙ Rep.resFunctor (quotMap q H₂ H₁ h) ⟶
      Rep.resFunctor q ⋙ invSESbX₂Functor H₂ :=
  Functor.whiskerLeft shiftUpFunctor (quotInvariantsChangeNatTrans q H₂ H₁ h) ≫
    Functor.whiskerRight (shiftUpChangeNatTrans q) (Rep.quotientToInvariantsFunctor k H₂)

/-- The middle leg `Res q̄ ((shiftUp A)^{H₁}) ⟶ (shiftUp (Res q A))^{H₂}` at `A`: the
component of `invSESbChangeτ₂NatTrans`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — middle leg of the SES (b) change-of-group
noncomputable abbrev invSESbChangeτ₂ (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    Rep.res (quotMap q H₂ H₁ h) ((invSESb A H₁).X₂) ⟶ (invSESb (Rep.res q A) H₂).X₂ :=
  (invSESbChangeτ₂NatTrans q H₂ H₁ h).app A

/-- `invSESbChangeτ₂` unfolds to the two-step composite (`rfl`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
lemma invSESbChangeτ₂_eq (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    invSESbChangeτ₂ q H₂ H₁ h A
      = quotInvariantsChange q H₂ H₁ h (shiftUp A)
        ≫ (Rep.quotientToInvariantsFunctor k H₂).map (shiftUpChange q A) := rfl

/-- Coefficient naturality of the middle leg: the naturality field. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient-naturality of the SES (b) middle leg
theorem invSESbChangeτ₂_naturality (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) {M N : Rep k G₁} (φ : M ⟶ N) :
    (Rep.resFunctor (quotMap q H₂ H₁ h)).map ((invSESbX₂Functor (k := k) H₁).map φ)
        ≫ invSESbChangeτ₂ q H₂ H₁ h N
      = invSESbChangeτ₂ q H₂ H₁ h M
        ≫ (invSESbX₂Functor (k := k) H₂).map ((Rep.resFunctor q).map φ) :=
  (invSESbChangeτ₂NatTrans q H₂ H₁ h).naturality φ

/-- The `g`-map of the invariants short complex is `(·)^H` of the cokernel projection
(`rfl`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
lemma shiftUpInvariantsShortComplex_g (A : Rep k G₁) (H : Subgroup G₁) [H.Normal] :
    (shiftUpInvariantsShortComplex A H).g
      = (Rep.quotientToInvariantsFunctor k H).map (cokernel.π (shiftUpHom A)) := rfl

/-- The arrow morphism `Res q̄ g_{A,H₁} ⟶ g_{Res q A, H₂}` (legs: the `Ind`-invariants change
and `invSESbChangeτ₂`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — arrow morphism for the τ₁ image map
noncomputable def invSESbChangeτ₁Arrow (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    Arrow.mk ((Rep.resFunctor (quotMap q H₂ H₁ h)).map
        (shiftUpInvariantsShortComplex A H₁).g) ⟶
      Arrow.mk (shiftUpInvariantsShortComplex (Rep.res q A) H₂).g :=
  Arrow.homMk'
    (quotInvariantsChange q H₂ H₁ h (ind A)
      ≫ (Rep.quotientToInvariantsFunctor k H₂).map (indChange q A))
    (invSESbChangeτ₂ q H₂ H₁ h A)
    (((Category.assoc _ _ _).trans (congrArg (quotInvariantsChange q H₂ H₁ h (ind A) ≫ ·)
      (((Rep.quotientToInvariantsFunctor k H₂).map_comp _ _).symm.trans
        ((congrArg (Rep.quotientToInvariantsFunctor k H₂).map
          (cokernelπ_shiftUpChange q A).symm).trans
          ((Rep.quotientToInvariantsFunctor k H₂).map_comp _ _))))).trans
      ((quotInvariantsChangeNatTrans q H₂ H₁ h).naturality_assoc
        (cokernel.π (shiftUpHom A)) _).symm)

/-- `(invSESb A H).f` is the image inclusion (`rfl`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
lemma invSESb_f (A : Rep k G₁) (H : Subgroup G₁) [H.Normal] :
    (invSESb A H).f = image.ι (shiftUpInvariantsShortComplex A H).g := rfl

/-- The image-level comparison `image (Res q̄ g_{A,H₁}) ⟶ image g_{Res q A, H₂}`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
noncomputable def invSESbChangeτ₁ImageMap (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    image ((Rep.resFunctor (quotMap q H₂ H₁ h)).map
        (shiftUpInvariantsShortComplex A H₁).g) ⟶
      image (shiftUpInvariantsShortComplex (Rep.res q A) H₂).g :=
  image.map (invSESbChangeτ₁Arrow q H₂ H₁ h A)

/-- `invSESbChangeτ₁ImageMap` vs the image inclusions. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
lemma invSESbChangeτ₁ImageMap_ι (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    invSESbChangeτ₁ImageMap q H₂ H₁ h A
        ≫ image.ι (shiftUpInvariantsShortComplex (Rep.res q A) H₂).g
      = image.ι ((Rep.resFunctor (quotMap q H₂ H₁ h)).map
          (shiftUpInvariantsShortComplex A H₁).g)
        ≫ invSESbChangeτ₂ q H₂ H₁ h A :=
  image.map_ι (invSESbChangeτ₁Arrow q H₂ H₁ h A)

/-- **Left (`τ₁`, image `B`) leg of the SES `(b)` change of group** at `A`: the preserved-image
iso of `Res q̄` followed by `invSESbChangeτ₁ImageMap`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — left (image B) leg of the SES (b) change map
noncomputable def invSESbChangeτ₁ (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    Rep.res (quotMap q H₂ H₁ h) ((invSESb A H₁).X₁) ⟶ (invSESb (Rep.res q A) H₂).X₁ :=
  (PreservesImage.iso (Rep.resFunctor (quotMap q H₂ H₁ h))
      (shiftUpInvariantsShortComplex A H₁).g).inv
    ≫ invSESbChangeτ₁ImageMap q H₂ H₁ h A

/-- **Left square `comm₁₂` of the SES `(b)` change of group.**
```
invSESbChangeτ₁ q H₂ H₁ h A ≫ (invSESb (Res q A) H₂).f
  = (Rep.resFunctor q̄).map ((invSESb A H₁).f) ≫ invSESbChangeτ₂ q H₂ H₁ h A.
```
-/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — comm₁₂ of the SES (b) change morphism
@[reassoc] lemma invSESbChangeτ₁_comp_f (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    invSESbChangeτ₁ q H₂ H₁ h A ≫ (invSESb (Rep.res q A) H₂).f
      = (Rep.resFunctor (quotMap q H₂ H₁ h)).map ((invSESb A H₁).f)
        ≫ invSESbChangeτ₂ q H₂ H₁ h A :=
  (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (invSESbChangeτ₁ImageMap_ι q H₂ H₁ h A)).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ invSESbChangeτ₂ q H₂ H₁ h A)
          (PreservesImage.inv_comp_image_ι_map _ _))))

/-- **The left leg, natural in `A`.** -/
noncomputable def invSESbChangeτ₁NatTrans (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) :
    invSESbX₁Functor (k := k) H₁ ⋙ Rep.resFunctor (quotMap q H₂ H₁ h) ⟶
      Rep.resFunctor q ⋙ invSESbX₁Functor H₂ where
  app A := invSESbChangeτ₁ q H₂ H₁ h A
  naturality M N φ := by
    have hm : Mono (invSESb (Rep.res q N) H₂).f := (invSESb_shortExact (Rep.res q N) H₂).mono_f
    refine (cancel_mono (invSESb (Rep.res q N) H₂).f).1 ?_
    have hf₁ := (Functor.whiskerRight (invSESbFNatTrans (k := k) H₁)
      (Rep.resFunctor (quotMap q H₂ H₁ h))).naturality φ
    have hf₂ := (invSESbFNatTrans (k := k) H₂).naturality ((Rep.resFunctor q).map φ)
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (invSESbChangeτ₁_comp_f q H₂ H₁ h N)).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ invSESbChangeτ₂ q H₂ H₁ h N) hf₁).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((invSESbChangeτ₂NatTrans q H₂ H₁ h).naturality φ)).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (invSESbChangeτ₁_comp_f q H₂ H₁ h M).symm).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (invSESbChangeτ₁ q H₂ H₁ h M ≫ ·) hf₂.symm).trans
      (Category.assoc _ _ _).symm)))))))))

/-- Coefficient naturality of the left leg on underlying linear maps: the image of the
naturality field of `invSESbChangeτ₁NatTrans`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient-naturality of the SES (b) left leg
theorem invSESbChangeτ₁_naturality (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) {M N : Rep k G₁} (φ : M ⟶ N) :
    ((Rep.resFunctor (quotMap q H₂ H₁ h)).map ((invSESbX₁Functor (k := k) H₁).map φ)
        ≫ invSESbChangeτ₁ q H₂ H₁ h N).hom.toLinearMap
      = (invSESbChangeτ₁ q H₂ H₁ h M
        ≫ (invSESbX₁Functor (k := k) H₂).map ((Rep.resFunctor q).map φ)).hom.toLinearMap :=
  congrArg (fun f => f.hom.toLinearMap) ((invSESbChangeτ₁NatTrans q H₂ H₁ h).naturality φ)

/-- The comm₁₂ square of the SES `(b)` change, as an equation of natural transformations. -/
theorem invSESbChange_comm₁₂_natTrans (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) :
    invSESbChangeτ₁NatTrans (k := k) q H₂ H₁ h
        ≫ Functor.whiskerLeft (Rep.resFunctor q) (invSESbFNatTrans H₂)
      = Functor.whiskerRight (invSESbFNatTrans H₁) (Rep.resFunctor (quotMap q H₂ H₁ h))
        ≫ invSESbChangeτ₂NatTrans q H₂ H₁ h := by
  ext A : 2
  exact invSESbChangeτ₁_comp_f q H₂ H₁ h A

/-- The restriction `q|H₂ : H₂ →* H₁`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — restriction q|H₂ : H₂ → H₁
def qSubgroupRestrict (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    (h : H₂ ≤ H₁.comap q) : H₂ →* H₁ where
  toFun s := ⟨q s, h s.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

@[simp] lemma qSubgroupRestrict_coe (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    (h : H₂ ≤ H₁.comap q) (s : H₂) : (qSubgroupRestrict q H₂ H₁ h s : G₁) = q s := rfl

/-- The identity coefficient `Res (q|H₂) (A|_{H₁}) ⟶ (Res q A)|_{H₂}`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient comparison A|_{H₁} → (Res q A)|_{H₂}
noncomputable def conjH1ChangeCoeff (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    Rep.res (qSubgroupRestrict q H₂ H₁ h) (Rep.res H₁.subtype A) ⟶
      Rep.res H₂.subtype (Rep.res q A) :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

/-- The change-of-group map `H¹(H₁, A|_{H₁}) ⟶ H¹(H₂, (Res q A)|_{H₂})` along `q|H₂`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — restriction map on H¹ along q|H₂
noncomputable def conjH1Change (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    groupCohomology (Rep.res H₁.subtype A) 1
      ⟶ groupCohomology (Rep.res H₂.subtype (Rep.res q A)) 1 :=
  groupCohomology.map (qSubgroupRestrict q H₂ H₁ h) (conjH1ChangeCoeff q H₂ H₁ h A) 1

/-- **Conjugation-equivariance of `conjH1Change`**: `(q σ)_* ≫ conjH1Change = conjH1Change ≫ σ_*`,
both sides being one `groupCohomology.map` over the same composed group hom. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:conj (Prop. 1.18)
@[reassoc] lemma conjEndo_conjH1Change (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (σ : G₂) :
    conjEndo A H₁ (q σ) 1 ≫ conjH1Change q H₂ H₁ h A
      = conjH1Change q H₂ H₁ h A ≫ conjEndo (Rep.res q A) H₂ σ 1 := by
  rw [conjEndo, conjEndo]
  simp only [conjH1Change]
  rw [conj, conj]
  rw [← map_inclusion_eqToHom (conjSubgroup_eq_self H₁ (q σ)).symm A 1,
    ← map_inclusion_eqToHom (conjSubgroup_eq_self H₂ σ).symm (Rep.res q A) 1]
  simp only [Category.assoc]
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp,
    ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ 1
  · ext s
    simp only [MonoidHom.coe_comp, Function.comp_apply, coe_conjHom_apply,
      Subgroup.coe_inclusion, qSubgroupRestrict_coe, map_mul, map_inv]
  · ext x
    simp only [conjCoeff, conjH1ChangeCoeff, LinearMap.intertwiningMap_of_isIntertwiningMap,
      Rep.ofHom, Rep.hom_comp, ConcreteCategory.hom_ofHom,
      IntertwiningMap.coe_toLinearMap, IntertwiningMap.comp_apply]
    apply eq_of_heq
    simp
    rfl

/-- **Right (`τ₃`) leg of the SES `(b)` change of group** at `A`: `conjH1Change` promoted to a
`G₂ ⧸ H₂`-morphism (equivariance is `conjEndo_conjH1Change`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — right leg of the SES (b) change-of-group
noncomputable def invSESbChangeτ₃ (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    Rep.res (quotMap q H₂ H₁ h) ((invSESb A H₁).X₃) ⟶ (invSESb (Rep.res q A) H₂).X₃ :=
  Rep.ofHom
    ⟨(conjH1Change q H₂ H₁ h A).hom, fun g => by
      refine QuotientGroup.induction_on g fun σ => ?_
      change (conjH1Change q H₂ H₁ h A).hom ∘ₗ
          (conjQuotientRepresentation A H₁ 1 (quotMap q H₂ H₁ h (σ : G₂ ⧸ H₂)))
        = (conjQuotientRepresentation (Rep.res q A) H₂ 1 (σ : G₂ ⧸ H₂)) ∘ₗ
            (conjH1Change q H₂ H₁ h A).hom
      rw [show quotMap q H₂ H₁ h (σ : G₂ ⧸ H₂) = ((q σ : G₁) : G₁ ⧸ H₁) from rfl,
        conjQuotientRepresentation_mk, conjQuotientRepresentation_mk,
        ← ModuleCat.hom_comp, ← ModuleCat.hom_comp]
      exact congrArg ModuleCat.Hom.hom (conjEndo_conjH1Change q H₂ H₁ h A σ)⟩

/-- **The right leg, natural in `A`** (new: naturality of `conjH1Change` in the coefficient). -/
noncomputable def invSESbChangeτ₃NatTrans (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) :
    conjQuotientFunctor (k := k) H₁ 1 ⋙ Rep.resFunctor (quotMap q H₂ H₁ h) ⟶
      Rep.resFunctor q ⋙ conjQuotientFunctor H₂ 1 where
  app A := invSESbChangeτ₃ q H₂ H₁ h A
  naturality M N φ := by
    have hcoeff : (Rep.resFunctor (qSubgroupRestrict q H₂ H₁ h)).map
          ((Rep.resFunctor H₁.subtype).map φ) ≫ conjH1ChangeCoeff q H₂ H₁ h N
        = conjH1ChangeCoeff q H₂ H₁ h M
          ≫ (Rep.resFunctor H₂.subtype).map ((Rep.resFunctor q).map φ) := by
      apply Rep.hom_ext; ext x; rfl
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    exact congrArg ModuleCat.Hom.hom
      ((map_id_comp' (qSubgroupRestrict q H₂ H₁ h) ((Rep.resFunctor H₁.subtype).map φ)
        (conjH1ChangeCoeff q H₂ H₁ h N) 1).trans
        ((congrArg (fun ψ => groupCohomology.map (qSubgroupRestrict q H₂ H₁ h) ψ 1) hcoeff).trans
          (map_comp_id (qSubgroupRestrict q H₂ H₁ h) (conjH1ChangeCoeff q H₂ H₁ h M)
            ((Rep.resFunctor H₂.subtype).map ((Rep.resFunctor q).map φ)) 1).symm))

/-- Degree-0 coefficient for the shifted change map: `(Res H₂.subtype).map (shiftUpChange q A)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — degree-0 shiftUp comparison over q|H₂
noncomputable def shiftUpChangeResH0Coeff (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    Rep.res (qSubgroupRestrict q H₂ H₁ h) (Rep.res H₁.subtype ((shiftUpShortComplex A).X₃)) ⟶
      Rep.res H₂.subtype ((shiftUpShortComplex (Rep.res q A)).X₃) :=
  (Rep.resFunctor H₂.subtype).map (shiftUpChange q A)

/-- The `H⁰` change map of the `comm₂₃` factorisation, along `q|H₂`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — H⁰ change map of comm₂₃ factorisation
noncomputable def invSESbChangeH0 (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    groupCohomology (Rep.res H₁.subtype ((shiftUpShortComplex A).X₃)) 0 ⟶
      groupCohomology (Rep.res H₂.subtype ((shiftUpShortComplex (Rep.res q A)).X₃)) 0 :=
  groupCohomology.map (qSubgroupRestrict q H₂ H₁ h) (shiftUpChangeResH0Coeff q H₂ H₁ h A) 0

/-- **(a) `M`-leg naturality of the `comm₂₃` factorisation.** -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — M-leg of comm₂₃
lemma invSESbChangeτ₂_comp_resH0NatIso_inv (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    (forget₂ (Rep k (G₂ ⧸ H₂)) (ModuleCat k)).map (invSESbChangeτ₂ q H₂ H₁ h A)
        ≫ (resH0NatIso H₂).inv.app ((shiftUpShortComplex (Rep.res q A)).X₃)
      = (resH0NatIso H₁).inv.app ((shiftUpShortComplex A).X₃) ≫ invSESbChangeH0 q H₂ H₁ h A := by
  have hfib :
      (forget₂ (Rep k (G₂ ⧸ H₂)) (ModuleCat k)).map (invSESbChangeτ₂ q H₂ H₁ h A)
          ≫ (groupCohomology.shortComplexH0
              (Rep.res H₂.subtype ((shiftUpShortComplex (Rep.res q A)).X₃))).f
        = (groupCohomology.shortComplexH0
              (Rep.res H₁.subtype ((shiftUpShortComplex A).X₃))).f
            ≫ (shiftUpChangeResH0Coeff q H₂ H₁ h A).toModuleCatHom := by
    apply ModuleCat.hom_ext
    ext x
    rfl
  have hM₂ : (resH0NatIso H₂).inv.app ((shiftUpShortComplex (Rep.res q A)).X₃)
      = (groupCohomology.H0Iso
          (Rep.res H₂.subtype ((shiftUpShortComplex (Rep.res q A)).X₃))).inv := rfl
  have hM₁ : (resH0NatIso H₁).inv.app ((shiftUpShortComplex A).X₃)
      = (groupCohomology.H0Iso (Rep.res H₁.subtype ((shiftUpShortComplex A).X₃))).inv := rfl
  rw [hM₂, hM₁]
  refine (Iso.comp_inv_eq _).2 ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine (Iso.eq_inv_comp _).2 ?_
  refine (cancel_mono (groupCohomology.shortComplexH0
    (Rep.res H₂.subtype ((shiftUpShortComplex (Rep.res q A)).X₃))).f).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hfib).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact (groupCohomology.map_H0Iso_hom_f (qSubgroupRestrict q H₂ H₁ h)
    (shiftUpChangeResH0Coeff q H₂ H₁ h A)).symm

/-- `invSESbChangeτ₂_comp_resH0NatIso_inv` post-composed with `h'`, right-associated.
Stated by hand: `@[reassoc]` does not re-associate across the object seam. -/
lemma invSESbChangeτ₂_comp_resH0NatIso_inv_assoc (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁)
    {Z : ModuleCat k} (h' : _ ⟶ Z) :
    (forget₂ (Rep k (G₂ ⧸ H₂)) (ModuleCat k)).map (invSESbChangeτ₂ q H₂ H₁ h A)
        ≫ (resH0NatIso H₂).inv.app ((shiftUpShortComplex (Rep.res q A)).X₃) ≫ h'
      = (resH0NatIso H₁).inv.app ((shiftUpShortComplex A).X₃) ≫ invSESbChangeH0 q H₂ H₁ h A ≫ h' :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ h') (invSESbChangeτ₂_comp_resH0NatIso_inv q H₂ H₁ h A)).trans
      (Category.assoc _ _ _))

/-- **(b) `δ`-leg naturality** of the `comm₂₃` factorisation: `map_comm_δ` fed with the
`H₂`-restriction of the defining-SES change `shiftUpSCChangeNatTrans`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — δ-leg of comm₂₃ (cross-group δ-naturality)
lemma invSESbChangeH0_comp_δ (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    invSESbChangeH0 q H₂ H₁ h A
        ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact (Rep.res q A) H₂) 0 1 rfl
      = groupCohomology.δ (shiftUpShortComplex_res_shortExact A H₁) 0 1 rfl
        ≫ conjH1Change q H₂ H₁ h A :=
  map_comm_δ (qSubgroupRestrict q H₂ H₁ h)
    (shiftUpShortComplex_res_shortExact A H₁)
    (shiftUpShortComplex_res_shortExact (Rep.res q A) H₂)
    (conjH1ChangeCoeff q H₂ H₁ h A)
    ((Rep.resFunctor H₂.subtype).map (indChange q A))
    (shiftUpChangeResH0Coeff q H₂ H₁ h A)
    ((Rep.resFunctor H₂.subtype).mapShortComplex.map
      ((shiftUpSCChangeNatTrans q).app A)).comm₁₂.symm
    ((Rep.resFunctor H₂.subtype).mapShortComplex.map
      ((shiftUpSCChangeNatTrans q).app A)).comm₂₃.symm
    0 1 rfl

/-- **Right square `comm₂₃` of the SES `(b)` change of group**: on underlying maps both
connecting maps are `resH0NatIso.inv ≫ δ⁰`; paste the `M`-leg and `δ`-leg squares. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — right square comm₂₃ of the SES (b) morphism
@[reassoc] lemma invSESbChangeτ₂_comp_g (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    invSESbChangeτ₂ q H₂ H₁ h A ≫ (invSESb (Rep.res q A) H₂).g
      = (Rep.resFunctor (quotMap q H₂ H₁ h)).map ((invSESb A H₁).g)
        ≫ invSESbChangeτ₃ q H₂ H₁ h A := by
  apply (forget₂ (Rep k (G₂ ⧸ H₂)) (ModuleCat k)).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  have hcRqA : (forget₂ (Rep k (G₂ ⧸ H₂)) (ModuleCat k)).map ((invSESb (Rep.res q A) H₂).g)
      = (resH0NatIso H₂).inv.app ((shiftUpShortComplex (Rep.res q A)).X₃)
        ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact (Rep.res q A) H₂) 0 1 rfl := by
    simp only [invSESb, invConnecting]; rfl
  have hcResA : (forget₂ (Rep k (G₂ ⧸ H₂)) (ModuleCat k)).map
        ((Rep.resFunctor (quotMap q H₂ H₁ h)).map ((invSESb A H₁).g))
      = (resH0NatIso H₁).inv.app ((shiftUpShortComplex A).X₃)
        ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact A H₁) 0 1 rfl := by
    simp only [Rep.forget₂_moduleCat_map, invSESb, invConnecting]; rfl
  have hcτ₃ : (forget₂ (Rep k (G₂ ⧸ H₂)) (ModuleCat k)).map (invSESbChangeτ₃ q H₂ H₁ h A)
      = conjH1Change q H₂ H₁ h A := by
    simp only [invSESbChangeτ₃]; rfl
  rw [hcRqA, hcResA, hcτ₃]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (invSESbChangeτ₂_comp_resH0NatIso_inv q H₂ H₁ h A)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (invSESbChangeH0_comp_δ q H₂ H₁ h A)).trans
          (Category.assoc _ _ _).symm)))

/-- **The morphism of `(b)`-SESs induced by the change of group** at `A`:
`Res q̄ (invSESb A H₁) ⟶ invSESb (Res q A) H₂`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — morphism of SES (b) under change of group
@[implicit_reducible]
noncomputable def invSESbChange (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    (invSESb A H₁).map (Rep.resFunctor (quotMap q H₂ H₁ h)) ⟶ invSESb (Rep.res q A) H₂ where
  τ₁ := invSESbChangeτ₁ q H₂ H₁ h A
  τ₂ := invSESbChangeτ₂ q H₂ H₁ h A
  τ₃ := invSESbChangeτ₃ q H₂ H₁ h A
  comm₁₂ := invSESbChangeτ₁_comp_f q H₂ H₁ h A
  comm₂₃ := invSESbChangeτ₂_comp_g q H₂ H₁ h A

@[simp] lemma invSESbChange_τ₁ (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    (invSESbChange q H₂ H₁ h A).τ₁ = invSESbChangeτ₁ q H₂ H₁ h A := rfl

@[simp] lemma invSESbChange_τ₂ (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    (invSESbChange q H₂ H₁ h A).τ₂ = invSESbChangeτ₂ q H₂ H₁ h A := rfl

@[simp] lemma invSESbChange_τ₃ (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    (invSESbChange q H₂ H₁ h A).τ₃ = invSESbChangeτ₃ q H₂ H₁ h A := rfl

/-- **The SES `(b)` as a functor** `A ↦ invSESb A H` (maps `invSESbHom`). -/
noncomputable def invSESbFunctor (H : Subgroup G₁) [H.Normal] :
    Rep k G₁ ⥤ ShortComplex (Rep k (G₁ ⧸ H)) where
  obj A := invSESb A H
  map φ := invSESbHom φ H
  map_id A := ShortComplex.hom_ext _ _ ((invSESbX₁Functor H).map_id A)
    ((invSESbX₂Functor H).map_id A) ((conjQuotientFunctor H 1).map_id A)
  map_comp φ ψ := ShortComplex.hom_ext _ _ ((invSESbX₁Functor H).map_comp φ ψ)
    ((invSESbX₂Functor H).map_comp φ ψ) ((conjQuotientFunctor H 1).map_comp φ ψ)

/-- **The SES `(b)` change of group, natural in `A`**: components `invSESbChange`. -/
noncomputable def invSESbChangeNatTrans (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) :
    invSESbFunctor (k := k) H₁ ⋙ (Rep.resFunctor (quotMap q H₂ H₁ h)).mapShortComplex ⟶
      Rep.resFunctor q ⋙ invSESbFunctor H₂ where
  app A := invSESbChange q H₂ H₁ h A
  naturality _ _ φ := ShortComplex.hom_ext _ _
    ((invSESbChangeτ₁NatTrans q H₂ H₁ h).naturality φ)
    ((invSESbChangeτ₂NatTrans q H₂ H₁ h).naturality φ)
    ((invSESbChangeτ₃NatTrans q H₂ H₁ h).naturality φ)

/-- **Identity law (underlying linear map) for the middle leg** (C13 one-liner: argues on
vectors from `shiftUpChange_id`, so no equation between differently spelled objects). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — identity law for the SES (b) middle leg
theorem invSESbChangeτ₂_id_hom (H : Subgroup G₁) [H.Normal]
    (h : H ≤ H.comap (MonoidHom.id G₁)) (A : Rep k G₁) :
    (invSESbChangeτ₂ (MonoidHom.id G₁) H H h A).hom.toLinearMap = LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext (congrArg (fun f => f.hom x.val) (shiftUpChange_id A))

/-- **Identity law (underlying linear map) for the left (image) leg**: cancel the injective
image inclusion and use the middle-leg law. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — identity law for the SES (b) left (image) leg
theorem invSESbChangeτ₁_id_hom (H : Subgroup G₁) [H.Normal]
    (h : H ≤ H.comap (MonoidHom.id G₁)) (A : Rep k G₁) :
    (invSESbChangeτ₁ (MonoidHom.id G₁) H H h A).hom.toLinearMap = LinearMap.id := by
  have hmono : Mono (invSESb (Rep.res (MonoidHom.id G₁) A) H).f :=
    (invSESb_shortExact (Rep.res (MonoidHom.id G₁) A) H).mono_f
  have hinj : Function.Injective
      ⇑((invSESb (Rep.res (MonoidHom.id G₁) A) H).f).hom :=
    (Rep.mono_iff_injective _).1 hmono
  have key := invSESbChangeτ₁_comp_f (MonoidHom.id G₁) H H h A
  apply_fun (fun m => m.hom.toLinearMap) at key
  rw [hom_comp_toLinearMap, hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap,
    invSESbChangeτ₂_id_hom, LinearMap.id_comp] at key
  refine LinearMap.ext fun x => hinj ?_
  exact LinearMap.congr_fun key x

/-- **Composition law (underlying linear map) for the middle leg**, from `shiftUpChange_comp`
on vectors. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — composition law for the SES (b) middle leg
theorem invSESbChangeτ₂_comp_hom {G₃ : Type u} [Group G₃]
    (q₂ : G₂ →* G₁) (q₁ : G₃ →* G₂)
    (H₃ : Subgroup G₃) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₃.Normal] [H₂.Normal] [H₁.Normal]
    (h₂₃ : H₂ ≤ H₁.comap q₂) (h₁₂ : H₃ ≤ H₂.comap q₁)
    (h₁₃ : H₃ ≤ H₁.comap (q₂.comp q₁)) (A : Rep k G₁) :
    (invSESbChangeτ₂ (q₂.comp q₁) H₃ H₁ h₁₃ A).hom.toLinearMap
      = ((Rep.resFunctor (quotMap q₁ H₃ H₂ h₁₂)).map (invSESbChangeτ₂ q₂ H₂ H₁ h₂₃ A)
          ≫ invSESbChangeτ₂ q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)).hom.toLinearMap := by
  have hsh := shiftUpChange_comp q₂ q₁ A
  apply_fun (fun m => m.hom.toLinearMap) at hsh
  rw [hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap] at hsh
  refine LinearMap.ext fun x => Subtype.ext ?_
  exact LinearMap.congr_fun hsh x.val

/-- **Composition law (underlying linear map) for the left (image) leg**: cancel the injective
image inclusion and use the middle-leg law. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — composition law for the SES (b) left (image) leg
theorem invSESbChangeτ₁_comp_hom {G₃ : Type u} [Group G₃]
    (q₂ : G₂ →* G₁) (q₁ : G₃ →* G₂)
    (H₃ : Subgroup G₃) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₃.Normal] [H₂.Normal] [H₁.Normal]
    (h₂₃ : H₂ ≤ H₁.comap q₂) (h₁₂ : H₃ ≤ H₂.comap q₁)
    (h₁₃ : H₃ ≤ H₁.comap (q₂.comp q₁)) (A : Rep k G₁) :
    (invSESbChangeτ₁ (q₂.comp q₁) H₃ H₁ h₁₃ A).hom.toLinearMap
      = ((Rep.resFunctor (quotMap q₁ H₃ H₂ h₁₂)).map (invSESbChangeτ₁ q₂ H₂ H₁ h₂₃ A)
          ≫ invSESbChangeτ₁ q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)).hom.toLinearMap := by
  have hinj : Function.Injective
      ⇑((invSESb (Rep.res (q₂.comp q₁) A) H₃).f).hom :=
    (Rep.mono_iff_injective _).1 (invSESb_shortExact (Rep.res (q₂.comp q₁) A) H₃).mono_f
  have keyL := invSESbChangeτ₁_comp_f (q₂.comp q₁) H₃ H₁ h₁₃ A
  apply_fun (fun m => m.hom.toLinearMap) at keyL
  rw [hom_comp_toLinearMap, hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap] at keyL
  have keyR2 := invSESbChangeτ₁_comp_f q₂ H₂ H₁ h₂₃ A
  apply_fun (fun m => m.hom.toLinearMap) at keyR2
  rw [hom_comp_toLinearMap, hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap] at keyR2
  have keyR1 := invSESbChangeτ₁_comp_f q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)
  apply_fun (fun m => m.hom.toLinearMap) at keyR1
  rw [hom_comp_toLinearMap, hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap] at keyR1
  have hτ₂ := invSESbChangeτ₂_comp_hom q₂ q₁ H₃ H₂ H₁ h₂₃ h₁₂ h₁₃ A
  rw [hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap] at hτ₂
  refine LinearMap.ext fun x => hinj ?_
  refine (LinearMap.congr_fun keyL x).trans ?_
  refine (LinearMap.congr_fun hτ₂ ((invSESb A H₁).f.hom.toLinearMap x)).trans ?_
  refine (congrArg (fun v => (invSESbChangeτ₂ q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)).hom.toLinearMap v)
      (LinearMap.congr_fun keyR2 x).symm).trans ?_
  exact (LinearMap.congr_fun keyR1 ((invSESbChangeτ₁ q₂ H₂ H₁ h₂₃ A).hom.toLinearMap x)).symm

end GroupChangeInvSESb

section GroupChangeKerInflationShift

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]

/-- **The RIGHT-leg change of the recursion SES, natural in `A`**:
`ker (inf (shiftUp A) H₁ (m+1)) ⟶ ker (inf (shiftUp (Res q A)) H₂ (m+1))`, the whiskered
composite `shiftUp ◁ kerInflationChangeNatTrans (m+1) ≫ shiftUpChangeNatTrans ▷ ker(inf ·, m+1)`.
Its codomain is definitionally `Res q ⋙ kerInfShiftKerQFunctor H₂ m`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group map on the shifted ker(inf) leg
@[implicit_reducible]
noncomputable def kerInflationShiftChangeNatTrans (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (m : ℕ) :
    shiftUpFunctor ⋙ kerInflationFunctor (k := k) H₁ (m + 1) ⟶
      Rep.resFunctor q ⋙ shiftUpFunctor ⋙ kerInflationFunctor H₂ (m + 1) :=
  Functor.whiskerLeft shiftUpFunctor (kerInflationChangeNatTrans q H₂ H₁ h (m + 1)) ≫
    Functor.whiskerRight (shiftUpChangeNatTrans q) (kerInflationFunctor H₂ (m + 1))

/-- The RIGHT-leg change at `A`: the component of `kerInflationShiftChangeNatTrans`,
definitionally `kerInflationFunctorChange (shiftUp A) (m+1) ≫ K.map (shiftUpChange q A)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group map on the shifted ker(inf) leg
noncomputable abbrev kerInflationShiftFunctorChange (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁)
    (m : ℕ) :
    (shiftUpFunctor ⋙ kerInflationFunctor (k := k) H₁ (m + 1)).obj A ⟶
      (shiftUpFunctor ⋙ kerInflationFunctor (k := k) H₂ (m + 1)).obj (Rep.res q A) :=
  (kerInflationShiftChangeNatTrans q H₂ H₁ h m).app A

/-- The RIGHT leg unfolds to its two-step composite (definitional; replaces
`rw [kerInflationShiftFunctorChange]`). -/
lemma kerInflationShiftFunctorChange_eq (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInflationShiftFunctorChange q H₂ H₁ h A m
      = kerInflationFunctorChange q H₂ H₁ h (shiftUp A) (m + 1)
        ≫ (kerInflationFunctor (k := k) H₂ (m + 1)).map (shiftUpChange q A) := rfl

/-- Coefficient naturality of the RIGHT leg: the naturality field (the consumer-side lemma of
the same name in `ContinuousInfResRecSES.lean` becomes this). -/
@[reassoc] lemma kerInflationShiftFunctorChange_naturality (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) {M N : Rep k G₁}
    (φ : M ⟶ N) (m : ℕ) :
    (shiftUpFunctor ⋙ kerInflationFunctor H₁ (m + 1)).map φ
        ≫ kerInflationShiftFunctorChange q H₂ H₁ h N m
      = kerInflationShiftFunctorChange q H₂ H₁ h M m
        ≫ (shiftUpFunctor ⋙ kerInflationFunctor H₂ (m + 1)).map ((Rep.resFunctor q).map φ) :=
  (kerInflationShiftChangeNatTrans q H₂ H₁ h m).naturality φ

/-- Pure category algebra: paste four commuting cells. -/
private lemma inf_shiftUp_change_square_paste {C : Type*} [Category C]
    {P Q R S U W : C}
    {Mφ : P ⟶ Q} {Mψ : Q ⟶ R} {M : P ⟶ R} {Inf₂ : R ⟶ S}
    {Infm : Q ⟶ U} {Msh : U ⟶ S} {Inf₁ : P ⟶ W} {Mq1 : W ⟶ U} {MqSh : W ⟶ S}
    (e1 : Mφ ≫ Mψ = M) (e2 : Mψ ≫ Inf₂ = Infm ≫ Msh)
    (e3 : Mφ ≫ Infm = Inf₁ ≫ Mq1) (e4 : Mq1 ≫ Msh = MqSh) :
    M ≫ Inf₂ = Inf₁ ≫ MqSh := by
  rw [← e1, Category.assoc, e2, ← Category.assoc, e3, Category.assoc, e4]

/-- **Change square for `Q = inf (shiftUp ·) H (m+1)`**: paste of `inf_naturality`,
`inf_change_of_group` and two `map_comp_id` cells. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change square for Q = inf (shiftUp ·)
theorem inf_shiftUp_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₂) (m + 1)
        ≫ inf (shiftUp (Rep.res q A)) H₂ (m + 1)
      = inf (shiftUp A) H₁ (m + 1)
        ≫ groupCohomology.map q (shiftUpChange q A) (m + 1) := by
  have e1 := (map_comp_id (quotMap q H₂ H₁ h)
      (quotInvariantsChange q H₂ H₁ h (shiftUp A))
      ((Rep.quotientToInvariantsFunctor k H₂).map (shiftUpChange q A)) (m + 1)).trans
    (congrArg (fun t => groupCohomology.map (quotMap q H₂ H₁ h) t (m + 1))
      (invSESbChangeτ₂_eq q H₂ H₁ h A).symm)
  have e2 := inf_naturality (shiftUpChange q A) H₂ (m + 1)
  have e3 := inf_change_of_group q H₂ H₁ h (shiftUp A) (m + 1)
  have e4 := (map_comp_id q (𝟙 (Rep.res q (shiftUp A))) (shiftUpChange q A) (m + 1)).trans
    (congrArg (fun t => groupCohomology.map q t (m + 1)) (Category.id_comp (shiftUpChange q A)))
  exact inf_shiftUp_change_square_paste e1 e2 e3 e4

/-- **`kernel.ι` compatibility of the RIGHT leg**: peel `K.map σ` with
`kerInflationFunctor_map_comp_ι`, the `κ` factor with `kerInflationFunctorChange_comp_ι`, and
recombine with `map_comp_id`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RIGHT-term transition map vs. kernel.ι
lemma kerInflationShiftFunctorChange_comp_ι (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInflationShiftFunctorChange q H₂ H₁ h A m
        ≫ kernel.ι (inf (shiftUp (Rep.res q A)) H₂ (m + 1))
      = kernel.ι (inf (shiftUp A) H₁ (m + 1))
        ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₂) (m + 1) :=
  (Category.assoc _ _ _).trans
    ((congrArg (kerInflationFunctorChange q H₂ H₁ h (shiftUp A) (m + 1) ≫ ·)
      (kerInflationFunctor_map_comp_ι H₂ (m + 1) (shiftUpChange q A))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (kerInflationFunctorChange_comp_ι q H₂ H₁ h (shiftUp A) (m + 1))).trans
          ((Category.assoc _ _ _).trans
            (congrArg (kernel.ι (inf (shiftUp A) H₁ (m + 1)) ≫ ·)
              (map_comp_id _ _ _ (m + 1)))))))

/-- `kerInflationShiftFunctorChange_comp_ι` post-composed with `h'`, right-associated.
Stated by hand: `@[reassoc]` does not re-associate across the object seam. -/
lemma kerInflationShiftFunctorChange_comp_ι_assoc (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ)
    {Z : ModuleCat k} (h' : _ ⟶ Z) :
    kerInflationShiftFunctorChange q H₂ H₁ h A m
        ≫ kernel.ι (inf (shiftUp (Rep.res q A)) H₂ (m + 1)) ≫ h'
      = kernel.ι (inf (shiftUp A) H₁ (m + 1))
        ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₂) (m + 1) ≫ h' :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ h') (kerInflationShiftFunctorChange_comp_ι q H₂ H₁ h A m)).trans
      (Category.assoc _ _ _))

/-- **Identity law of the RIGHT leg**, via `kernel.ι` and `invSESbChangeτ₂_id_hom`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — identity law for the shifted ker(inf) change map
theorem kerInflationShiftFunctorChange_change_id (H : Subgroup G₁) [H.Normal]
    (h : H ≤ H.comap (MonoidHom.id G₁)) (A : Rep k G₁) (m : ℕ) :
    kerInflationShiftFunctorChange (MonoidHom.id G₁) H H h A m = 𝟙 _ := by
  refine (cancel_mono (kernel.ι (inf (shiftUp A) H (m + 1)))).1 ?_
  refine (kerInflationShiftFunctorChange_comp_ι (MonoidHom.id G₁) H H h A m).trans ?_
  refine (congrArg (kernel.ι (inf (shiftUp A) H (m + 1)) ≫ ·)
    ((groupCohomology.map_congr (g := MonoidHom.id (G₁ ⧸ H))
      (ψ := 𝟙 ((shiftUp A).quotientToInvariants H)) (by ext g; rfl)
      (invSESbChangeτ₂_id_hom H h A) (m + 1)).trans (groupCohomology.map_id (m + 1)))).trans ?_
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **Composition law of the RIGHT leg**, via `kernel.ι` and `invSESbChangeτ₂_comp_hom`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — composition law, shifted ker(inf) change map
theorem kerInflationShiftFunctorChange_change_comp {G₃ : Type u} [Group G₃]
    (q₂ : G₂ →* G₁) (q₁ : G₃ →* G₂)
    (H₃ : Subgroup G₃) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₃.Normal] [H₂.Normal] [H₁.Normal]
    (h₂₃ : H₂ ≤ H₁.comap q₂) (h₁₂ : H₃ ≤ H₂.comap q₁)
    (h₁₃ : H₃ ≤ H₁.comap (q₂.comp q₁)) (A : Rep k G₁) (m : ℕ) :
    kerInflationShiftFunctorChange (q₂.comp q₁) H₃ H₁ h₁₃ A m
      = kerInflationShiftFunctorChange q₂ H₂ H₁ h₂₃ A m
        ≫ kerInflationShiftFunctorChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A) m := by
  refine (cancel_mono (kernel.ι (inf (shiftUp (Rep.res (q₂.comp q₁) A)) H₃ (m + 1)))).1 ?_
  refine (kerInflationShiftFunctorChange_comp_ι (q₂.comp q₁) H₃ H₁ h₁₃ A m).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·)
    (kerInflationShiftFunctorChange_comp_ι q₁ H₃ H₂ h₁₂ (Rep.res q₂ A) m).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_
    (congrArg (· ≫ _) (kerInflationShiftFunctorChange_comp_ι q₂ H₂ H₁ h₂₃ A m).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (groupCohomology.map_comp _ _ _ _ (m + 1))
  exact groupCohomology.map_congr (by ext g; rfl)
    (invSESbChangeτ₂_comp_hom q₂ q₁ H₃ H₂ H₁ h₂₃ h₁₂ h₁₃ A) (m + 1)

end GroupChangeKerInflationShift

section GroupChangeKerInflationPcat

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]

/-- **The `Pcat` change square as natural transformations**: the `Hᵐ⁺¹(G/H, -)`-image of the
`comm₁₂` square of the SES `(b)` change (`groupCohomologyChangeNatTrans_comm`). -/
theorem kerInfShiftPcatNatTrans_change (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (m : ℕ) :
    kerInfShiftPcatNatTrans (k := k) H₁ m
        ≫ groupCohomologyChangeNatTrans (quotMap q H₂ H₁ h) (invSESbChangeτ₂NatTrans q H₂ H₁ h)
          (m + 1)
      = groupCohomologyChangeNatTrans (quotMap q H₂ H₁ h) (invSESbChangeτ₁NatTrans q H₂ H₁ h)
          (m + 1)
        ≫ Functor.whiskerLeft (Rep.resFunctor q) (kerInfShiftPcatNatTrans H₂ m) :=
  groupCohomologyChangeNatTrans_comm (quotMap q H₂ H₁ h) (invSESbFNatTrans H₁)
    (Functor.whiskerLeft (Rep.resFunctor q) (invSESbFNatTrans H₂))
    (invSESbChangeτ₁NatTrans q H₂ H₁ h) (invSESbChangeτ₂NatTrans q H₂ H₁ h)
    (invSESbChange_comm₁₂_natTrans q H₂ H₁ h).symm (m + 1)

/-- The pointwise `Pcat` change square:
```
Hᵐ⁺¹(G₁/H₁, B₁) --kerInfShiftPcat A H₁ m--> Hᵐ⁺¹(G₁/H₁, A₁ᴴ)
     | map q̄ τ₁                             | map q̄ τ₂
     v                                    v
Hᵐ⁺¹(G₂/H₂, B₂) --kerInfShiftPcat (Res q A) H₂ m--> Hᵐ⁺¹(G₂/H₂, A₂ᴴ)
```
-/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group square for kerInfShiftPcat
theorem kerInfShiftPcat_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1)
        ≫ kerInfShiftPcat (Rep.res q A) H₂ m
      = kerInfShiftPcat A H₁ m
        ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₂) (m + 1) :=
  (NatTrans.congr_app (kerInfShiftPcatNatTrans_change q H₂ H₁ h m) A).symm

/-- **The LEFT-leg change of the recursion SES, natural in `A`**: the kernel base change of
the `Pcat` square. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — left-leg transition map of the recursion SES
@[implicit_reducible]
noncomputable def kerInfShiftKerPcatChangeNatTrans (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (m : ℕ) :
    kerInfShiftKerPcatFunctor (k := k) H₁ m ⟶
      Rep.resFunctor q ⋙ kerInfShiftKerPcatFunctor H₂ m :=
  kerFunctorChange (kerInfShiftPcatNatTrans H₁ m) (kerInfShiftPcatNatTrans H₂ m)
    (Rep.resFunctor q)
    (groupCohomologyChangeNatTrans (quotMap q H₂ H₁ h) (invSESbChangeτ₁NatTrans q H₂ H₁ h) (m + 1))
    (groupCohomologyChangeNatTrans (quotMap q H₂ H₁ h) (invSESbChangeτ₂NatTrans q H₂ H₁ h) (m + 1))
    (kerInfShiftPcatNatTrans_change q H₂ H₁ h m)

/-- The LEFT-leg change at `A`: the component of `kerInfShiftKerPcatChangeNatTrans`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — left-leg transition map of the recursion SES
noncomputable abbrev kerInfShiftKerPcatFunctorChange (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    (kerInfShiftKerPcatFunctor (k := k) H₁ m).obj A ⟶
      (kerInfShiftKerPcatFunctor (k := k) H₂ m).obj (Rep.res q A) :=
  (kerInfShiftKerPcatChangeNatTrans q H₂ H₁ h m).app A

/-- `kernel.ι` compatibility of the LEFT leg: `kerFunctorChange_app_ι`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — left-leg transition map vs. kernel.ι
lemma kerInfShiftKerPcatFunctorChange_comp_ι (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInfShiftKerPcatFunctorChange q H₂ H₁ h A m ≫ kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m)
      = kernel.ι (kerInfShiftPcat A H₁ m)
        ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1) :=
  kerFunctorChange_app_ι _ _ _ _ _ _ A

/-- `kerInfShiftKerPcatFunctorChange_comp_ι` post-composed with `h'`, right-associated.
Stated by hand: `@[reassoc]` does not re-associate across the object seam. -/
lemma kerInfShiftKerPcatFunctorChange_comp_ι_assoc (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ)
    {Z : ModuleCat k} (h' : _ ⟶ Z) :
    kerInfShiftKerPcatFunctorChange q H₂ H₁ h A m
        ≫ kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m) ≫ h'
      = kernel.ι (kerInfShiftPcat A H₁ m)
        ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1) ≫ h' :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ h') (kerInfShiftKerPcatFunctorChange_comp_ι q H₂ H₁ h A m)).trans
      (Category.assoc _ _ _))

/-- Coefficient naturality of the LEFT leg: the naturality field (the consumer-side lemma of
the same name in `ContinuousInfResRecSES.lean` becomes this). -/
@[reassoc] lemma kerInfShiftKerPcatFunctorChange_naturality (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) {M N : Rep k G₁}
    (φ : M ⟶ N) (m : ℕ) :
    (kerInfShiftKerPcatFunctor (k := k) H₁ m).map φ
        ≫ kerInfShiftKerPcatFunctorChange q H₂ H₁ h N m
      = kerInfShiftKerPcatFunctorChange q H₂ H₁ h M m
        ≫ (kerInfShiftKerPcatFunctor (k := k) H₂ m).map ((Rep.resFunctor q).map φ) :=
  (kerInfShiftKerPcatChangeNatTrans q H₂ H₁ h m).naturality φ

/-- **Change square of the LEFT δ-epimorphism**: `map_comm_δ` fed with the
fields of `invSESbChange`.
```
  Hᵐ(G₁/H₁, H¹(H₁,A)) --kerInfShiftLeftEpi A H₁ m--> ker (kerInfShiftPcat A H₁ m)
   | map q̄ (invSESbChange.τ₃)                        | kerInfShiftKerPcatFunctorChange
   v                                                v
  Hᵐ(G₂/H₂, H¹(H₂,Res q A)) --kerInfShiftLeftEpi (Res q A) H₂ m-->
      ker (kerInfShiftPcat (Res q A) H₂ m)
```
-/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group square, LEFT δ-epi
theorem kerInfShiftLeftEpi_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    groupCohomology.map (quotMap q H₂ H₁ h) (invSESbChangeτ₃ q H₂ H₁ h A) m
        ≫ kerInfShiftLeftEpi (Rep.res q A) H₂ m
      = kerInfShiftLeftEpi A H₁ m
        ≫ kerInfShiftKerPcatFunctorChange q H₂ H₁ h A m := by
  refine (cancel_mono (kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m))).1 ?_
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (kerInfShiftLeftEpi_comp_ι (Rep.res q A) H₂ m)).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_
    (congrArg (_ ≫ ·) (kerInfShiftKerPcatFunctorChange_comp_ι q H₂ H₁ h A m)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (kerInfShiftLeftEpi_comp_ι A H₁ m)).symm
  exact map_comm_δ (quotMap q H₂ H₁ h) (invSESb_shortExact A H₁)
    (invSESb_shortExact (Rep.res q A) H₂)
    ((invSESbChange q H₂ H₁ h A).τ₁) ((invSESbChange q H₂ H₁ h A).τ₂)
    ((invSESbChange q H₂ H₁ h A).τ₃)
    (invSESbChange q H₂ H₁ h A).comm₁₂.symm (invSESbChange q H₂ H₁ h A).comm₂₃.symm m (m + 1) rfl

/-- The LEFT δ-epimorphism change square as natural transformations. -/
theorem kerInfShiftLeftEpiNatTrans_change (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (m : ℕ) :
    groupCohomologyChangeNatTrans (quotMap q H₂ H₁ h) (invSESbChangeτ₃NatTrans q H₂ H₁ h) m
        ≫ Functor.whiskerLeft (Rep.resFunctor q) (kerInfShiftLeftEpiNatTrans (k := k) H₂ m)
      = kerInfShiftLeftEpiNatTrans H₁ m ≫ kerInfShiftKerPcatChangeNatTrans q H₂ H₁ h m := by
  ext A : 2
  exact kerInfShiftLeftEpi_change_square q H₂ H₁ h A m

/-- Identity law of the LEFT leg, via `kernel.ι` and `invSESbChangeτ₁_id_hom`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — identity law for the ker-Pcat change map
theorem kerInfShiftKerPcatFunctorChange_change_id (H : Subgroup G₁) [H.Normal]
    (h : H ≤ H.comap (MonoidHom.id G₁)) (A : Rep k G₁) (m : ℕ) :
    kerInfShiftKerPcatFunctorChange (MonoidHom.id G₁) H H h A m = 𝟙 _ := by
  refine (cancel_mono (kernel.ι (kerInfShiftPcat A H m))).1 ?_
  refine (kerInfShiftKerPcatFunctorChange_comp_ι (MonoidHom.id G₁) H H h A m).trans ?_
  refine (congrArg (kernel.ι (kerInfShiftPcat A H m) ≫ ·)
    ((groupCohomology.map_congr (g := MonoidHom.id (G₁ ⧸ H))
      (ψ := 𝟙 ((invSESb A H).X₁)) (by ext g; rfl)
      (invSESbChangeτ₁_id_hom H h A) (m + 1)).trans (groupCohomology.map_id (m + 1)))).trans ?_
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **Composition law of the LEFT leg**, via `kernel.ι` and `invSESbChangeτ₁_comp_hom`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — composition law for the ker-Pcat change map
theorem kerInfShiftKerPcatFunctorChange_change_comp {G₃ : Type u} [Group G₃]
    (q₂ : G₂ →* G₁) (q₁ : G₃ →* G₂)
    (H₃ : Subgroup G₃) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₃.Normal] [H₂.Normal] [H₁.Normal]
    (h₂₃ : H₂ ≤ H₁.comap q₂) (h₁₂ : H₃ ≤ H₂.comap q₁)
    (h₁₃ : H₃ ≤ H₁.comap (q₂.comp q₁)) (A : Rep k G₁) (m : ℕ) :
    kerInfShiftKerPcatFunctorChange (q₂.comp q₁) H₃ H₁ h₁₃ A m
      = kerInfShiftKerPcatFunctorChange q₂ H₂ H₁ h₂₃ A m
        ≫ kerInfShiftKerPcatFunctorChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A) m := by
  refine (cancel_mono (kernel.ι (kerInfShiftPcat (Rep.res (q₂.comp q₁) A) H₃ m))).1 ?_
  refine (kerInfShiftKerPcatFunctorChange_comp_ι (q₂.comp q₁) H₃ H₁ h₁₃ A m).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·)
    (kerInfShiftKerPcatFunctorChange_comp_ι q₁ H₃ H₂ h₁₂ (Rep.res q₂ A) m).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_
    (congrArg (· ≫ _) (kerInfShiftKerPcatFunctorChange_comp_ι q₂ H₂ H₁ h₂₃ A m).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (groupCohomology.map_comp _ _ _ _ (m + 1))
  exact groupCohomology.map_congr (by ext g; rfl)
    (invSESbChangeτ₁_comp_hom q₂ q₁ H₃ H₂ H₁ h₂₃ h₁₂ h₁₃ A) (m + 1)

end GroupChangeKerInflationPcat

section GroupChangeRecSquares

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]

/-- **Change square for the composite `Pcat ≫ Q`**: paste of the `Pcat` and `Q` squares. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group square for Pcat ≫ Q
theorem kerInfShiftKerComp_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1)
        ≫ (kerInfShiftPcat (Rep.res q A) H₂ m
            ≫ inf (shiftUp (Rep.res q A)) H₂ (m + 1))
      = (kerInfShiftPcat A H₁ m ≫ inf (shiftUp A) H₁ (m + 1))
        ≫ groupCohomology.map q (shiftUpChange q A) (m + 1) := by
  have sq1 := kerInfShiftPcat_change_square q H₂ H₁ h A m
  have sq2 := inf_shiftUp_change_square q H₂ H₁ h A m
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ inf (shiftUp (Rep.res q A)) H₂ (m + 1)) sq1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (kerInfShiftPcat A H₁ m ≫ ·) sq2).trans ?_
  exact (Category.assoc _ _ _).symm

/-- The `Pcat ≫ Q` change square as natural transformations (the datum of the kernel base
change below). -/
theorem kerInfShiftCompNatTrans_change (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (m : ℕ) :
    kerInfShiftCompNatTrans (k := k) H₁ m
        ≫ groupCohomologyChangeNatTrans q (shiftUpChangeNatTrans q) (m + 1)
      = groupCohomologyChangeNatTrans (quotMap q H₂ H₁ h) (invSESbChangeτ₁NatTrans q H₂ H₁ h)
          (m + 1)
        ≫ Functor.whiskerLeft (Rep.resFunctor q) (kerInfShiftCompNatTrans H₂ m) := by
  ext A : 2
  exact (kerInfShiftKerComp_change_square q H₂ H₁ h A m).symm

/-- **The kernel-of-composite change, natural in `A`**: the kernel base change of
`kerInfShiftCompNatTrans_change`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group map on kernel (Pcat ≫ Q)
noncomputable def kerInfShiftKerCompChangeNatTrans (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (m : ℕ) :
    kerInfShiftKerCompFunctor (k := k) H₁ m ⟶
      Rep.resFunctor q ⋙ kerInfShiftKerCompFunctor H₂ m :=
  kerFunctorChange (kerInfShiftCompNatTrans H₁ m) (kerInfShiftCompNatTrans H₂ m)
    (Rep.resFunctor q)
    (groupCohomologyChangeNatTrans (quotMap q H₂ H₁ h) (invSESbChangeτ₁NatTrans q H₂ H₁ h) (m + 1))
    (groupCohomologyChangeNatTrans q (shiftUpChangeNatTrans q) (m + 1))
    (kerInfShiftCompNatTrans_change q H₂ H₁ h m)

/-- The kernel-of-composite change at `A`: the component of
`kerInfShiftKerCompChangeNatTrans`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group map on kernel (Pcat ≫ Q)
noncomputable abbrev kerInfShiftKerCompFunctorChange (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kernel (kerInfShiftPcat A H₁ m ≫ inf (shiftUp A) H₁ (m + 1)) ⟶
      kernel (kerInfShiftPcat (Rep.res q A) H₂ m
        ≫ inf (shiftUp (Rep.res q A)) H₂ (m + 1)) :=
  (kerInfShiftKerCompChangeNatTrans q H₂ H₁ h m).app A

/-- `kernel.ι` compatibility of the kernel-of-composite change: `kerFunctorChange_app_ι`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — kernel-of-composite change vs. kernel.ι
@[reassoc] lemma kerInfShiftKerCompFunctorChange_comp_ι (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInfShiftKerCompFunctorChange q H₂ H₁ h A m
        ≫ kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
            ≫ inf (shiftUp (Rep.res q A)) H₂ (m + 1))
      = kernel.ι (kerInfShiftPcat A H₁ m ≫ inf (shiftUp A) H₁ (m + 1))
        ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1) :=
  kerFunctorChange_app_ι _ _ _ _ _ _ A

/-- **(i) The mono `ker Pcat ↪ ker (Pcat ≫ Q)` commutes with the changes**: both sides
followed by `kernel.ι` are `kernel.ι ≫ map q̄ τ₁`.  With `Pcat_A = kerInfShiftPcat A H₁ m`,
`Q_A = inf (shiftUp A) H₁ (m+1)` and `Pcat_R`, `Q_R` the same over `Res q A`, `H₂`:
```
  ker Pcat_A       --Mono A H₁ m-->      ker (Pcat_A ≫ Q_A)
   | LEFT change (kerInfShiftKerPcatFunctorChange)   | intermediate change (…CompFunctorChange)
   v                                                v
  ker Pcat_R       --Mono (Res q A) H₂ m--> ker (Pcat_R ≫ Q_R)
```
-/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — LEFT vs. kernel-of-composite change square
theorem kerInfShiftKerCompMono_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInfShiftKerPcatFunctorChange q H₂ H₁ h A m ≫ kerInfShiftKerCompMono (Rep.res q A) H₂ m
      = kerInfShiftKerCompMono A H₁ m ≫ kerInfShiftKerCompFunctorChange q H₂ H₁ h A m := by
  have hL : (kerInfShiftKerPcatFunctorChange q H₂ H₁ h A m
          ≫ kerInfShiftKerCompMono (Rep.res q A) H₂ m)
        ≫ kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
            ≫ inf (shiftUp (Rep.res q A)) H₂ (m + 1))
      = kernel.ι (kerInfShiftPcat A H₁ m)
          ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1) :=
    (Category.assoc _ _ _).trans
      ((congrArg (kerInfShiftKerPcatFunctorChange q H₂ H₁ h A m ≫ ·) (kernel.lift_ι _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans
          ((Category.comp_id _).trans (kerInfShiftKerPcatFunctorChange_comp_ι q H₂ H₁ h A m))))
  have hR : (kerInfShiftKerCompMono A H₁ m ≫ kerInfShiftKerCompFunctorChange q H₂ H₁ h A m)
        ≫ kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
            ≫ inf (shiftUp (Rep.res q A)) H₂ (m + 1))
      = kernel.ι (kerInfShiftPcat A H₁ m)
          ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1) :=
    (Category.assoc _ _ _).trans
      ((congrArg (kerInfShiftKerCompMono A H₁ m ≫ ·)
        (kerInfShiftKerCompFunctorChange_comp_ι q H₂ H₁ h A m)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (kernel.lift_ι _ _ _)).trans
            (congrArg (· ≫ _) (Category.comp_id _)))))
  exact (cancel_mono _).1 (hL.trans hR.symm)

/-- **(ii′) The projection `ker (Pcat ≫ Q) → ker Q` commutes with the changes**: both sides
followed by `kernel.ι` are `kernel.ι ≫ Pcat ≫ map q̄ τ₂`.
```
  ker (Pcat_A ≫ Q_A)    --Compπ A-->   ker (inf (shiftUp A) H₁ (m+1))
   | intermediate change (…CompFunctorChange)   | RIGHT change (…ShiftFunctorChange)
   v                                            v
  ker (Pcat_R ≫ Q_R) --Compπ (Res q A)--> ker (inf (shiftUp (Res q A)) H₂ (m+1))
```
-/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — kerInfShiftKerCompπ vs. RIGHT change square
theorem kerInfShiftKerCompπ_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInfShiftKerCompFunctorChange q H₂ H₁ h A m ≫ kerInfShiftKerCompπ (Rep.res q A) H₂ m
      = kerInfShiftKerCompπ A H₁ m ≫ kerInflationShiftFunctorChange q H₂ H₁ h A m := by
  have hL : (kerInfShiftKerCompFunctorChange q H₂ H₁ h A m
          ≫ kerInfShiftKerCompπ (Rep.res q A) H₂ m)
        ≫ kernel.ι (inf (shiftUp (Rep.res q A)) H₂ (m + 1))
      = kernel.ι (kerInfShiftPcat A H₁ m ≫ inf (shiftUp A) H₁ (m + 1))
        ≫ kerInfShiftPcat A H₁ m
          ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₂) (m + 1) :=
    (Category.assoc _ _ _).trans
      ((congrArg (kerInfShiftKerCompFunctorChange q H₂ H₁ h A m ≫ ·) (kernel.lift_ι _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ kerInfShiftPcat (Rep.res q A) H₂ m)
            (kerInfShiftKerCompFunctorChange_comp_ι q H₂ H₁ h A m)).trans
            ((Category.assoc _ _ _).trans
              (congrArg (kernel.ι _ ≫ ·) (kerInfShiftPcat_change_square q H₂ H₁ h A m))))))
  have hR : (kerInfShiftKerCompπ A H₁ m ≫ kerInflationShiftFunctorChange q H₂ H₁ h A m)
        ≫ kernel.ι (inf (shiftUp (Rep.res q A)) H₂ (m + 1))
      = kernel.ι (kerInfShiftPcat A H₁ m ≫ inf (shiftUp A) H₁ (m + 1))
        ≫ kerInfShiftPcat A H₁ m
          ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₂) (m + 1) :=
    (Category.assoc _ _ _).trans
      ((congrArg (kerInfShiftKerCompπ A H₁ m ≫ ·)
        (kerInflationShiftFunctorChange_comp_ι q H₂ H₁ h A m)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (kernel.lift_ι _ _ _)).trans (Category.assoc _ _ _))))
  exact (cancel_mono _).1 (hL.trans hR.symm)

/-- The `Ind`-invariants change `(Ind A)^{H₁} ⟶ (Ind (Res q A))^{H₂}`, natural in `A`. -/
noncomputable def indInvariantsChangeNatTrans (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) :
    indFunctor ⋙ Rep.quotientToInvariantsFunctor k H₁ ⋙ Rep.resFunctor (quotMap q H₂ H₁ h) ⟶
      Rep.resFunctor q ⋙ indFunctor ⋙ Rep.quotientToInvariantsFunctor k H₂ :=
  Functor.whiskerLeft indFunctor (quotInvariantsChangeNatTrans q H₂ H₁ h) ≫
    Functor.whiskerRight (indChangeNatTrans q) (Rep.quotientToInvariantsFunctor k H₂)

/-- **The SES `(a)` change of group** at `A`: legs `quotInvariantsChange`, the
`Ind`-invariants change and `invSESbChangeτ₁`. -/
noncomputable def invSESaChange (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    (invSESa A H₁).map (Rep.resFunctor (quotMap q H₂ H₁ h)) ⟶ invSESa (Rep.res q A) H₂ where
  τ₁ := quotInvariantsChange q H₂ H₁ h A
  τ₂ := (indInvariantsChangeNatTrans q H₂ H₁ h).app A
  τ₃ := invSESbChangeτ₁ q H₂ H₁ h A
  comm₁₂ := (congrArg (quotInvariantsChange q H₂ H₁ h A ≫ ·)
      ((congrArg (Rep.quotientToInvariantsFunctor k H₂).map (shiftUpHom_indChange q A).symm).trans
        ((Rep.quotientToInvariantsFunctor k H₂).map_comp _ _))).trans
    ((quotInvariantsChangeNatTrans q H₂ H₁ h).naturality_assoc (shiftUpHom A) _).symm
  comm₂₃ := ((congrArg (· ≫ invSESbChangeτ₁ q H₂ H₁ h A)
      (PreservesImage.factorThruImage_comp_hom (Rep.resFunctor (quotMap q H₂ H₁ h))
        (shiftUpInvariantsShortComplex A H₁).g).symm).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (factorThruImage _ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans
        (image.factor_map (invSESbChangeτ₁Arrow q H₂ H₁ h A))))).symm

/-- **The SES `(a)` change of group, natural in `A`** (components `invSESaChange`). -/
noncomputable def invSESaChangeNatTrans (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) :
    invSESaFunctor (k := k) H₁ ⋙ (Rep.resFunctor (quotMap q H₂ H₁ h)).mapShortComplex ⟶
      Rep.resFunctor q ⋙ invSESaFunctor H₂ where
  app A := invSESaChange q H₂ H₁ h A
  naturality _ _ φ := ShortComplex.hom_ext _ _
    ((quotInvariantsChangeNatTrans q H₂ H₁ h).naturality φ)
    ((indInvariantsChangeNatTrans q H₂ H₁ h).naturality φ)
    ((invSESbChangeτ₁NatTrans q H₂ H₁ h).naturality φ)

/-- **Change-of-group naturality of the `(a)` connecting map**: `map_comm_δ` fed with the
fields of `invSESaChange`.
```
  Hᵐ⁺¹(G₁/H₁, B_A)         --δa A H₁-->        Hᵐ⁺²(G₁/H₁, A^{H₁})
   | map q̄ (invSESbChange.τ₁)                | map q̄ (quotInvariantsChange)
   v                                        v
  Hᵐ⁺¹(G₂/H₂, B_{Res q A}) --δa (Res q A) H₂--> Hᵐ⁺²(G₂/H₂, (Res q A)^{H₂})
```
-/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group naturality of δa along q̄
theorem invSESαδ_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1)
        ≫ invSESa_δ (Rep.res q A) H₂ (m + 1)
      = invSESa_δ A H₁ (m + 1)
        ≫ groupCohomology.map (quotMap q H₂ H₁ h) (quotInvariantsChange q H₂ H₁ h A) (m + 2) :=
  map_comm_δ (quotMap q H₂ H₁ h) (invSESa_shortExact A H₁)
    (invSESa_shortExact (Rep.res q A) H₂)
    (invSESaChange q H₂ H₁ h A).τ₁ (invSESaChange q H₂ H₁ h A).τ₂ (invSESaChange q H₂ H₁ h A).τ₃
    (invSESaChange q H₂ H₁ h A).comm₁₂.symm (invSESaChange q H₂ H₁ h A).comm₂₃.symm
    (m + 1) (m + 2) rfl

/-- `invSESαδ_change_square` post-composed with `h'`, right-associated.
Stated by hand: `@[reassoc]` does not re-associate across the object seam. -/
lemma invSESαδ_change_square_assoc (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ)
    {Z : ModuleCat k} (h' : _ ⟶ Z) :
    groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1)
        ≫ invSESa_δ (Rep.res q A) H₂ (m + 1) ≫ h'
      = invSESa_δ A H₁ (m + 1)
        ≫ groupCohomology.map (quotMap q H₂ H₁ h) (quotInvariantsChange q H₂ H₁ h A) (m + 2) ≫ h' :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ h') (invSESαδ_change_square q H₂ H₁ h A m)).trans
      (Category.assoc _ _ _))

/-- **The `.hom` change square of the dimension-shift kernel iso** (cancel the mono
seam `kernel.ι ≫ invSESa_δ`):
```
  ker (inf A H₁ (m+2))     --iso A H₁-->   ker (Pcat_A ≫ Q_A)
   | MIDDLE change (…FunctorChange (m+2))    | intermediate change (…CompFunctorChange)
   v                                        v
  ker (inf (Res q A) H₂ (m+2)) --iso R-->  ker (Pcat_R ≫ Q_R)
```
-/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — dim-shift kernel iso change square (.hom form)
theorem kerInflationShiftIso_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInflationFunctorChange q H₂ H₁ h A (m + 2) ≫ (kerInflationShiftIso (Rep.res q A) H₂ m).hom
      = (kerInflationShiftIso A H₁ m).hom ≫ kerInfShiftKerCompFunctorChange q H₂ H₁ h A m := by
  have hE' : CategoryTheory.IsIso (invSESa_δ (Rep.res q A) H₂ (m + 1)) :=
    isIso_invSESa_δ (Rep.res q A) H₂ (m + 1) (Nat.succ_pos m)
  have hm1 : Mono (kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
      ≫ inf (shiftUp (Rep.res q A)) H₂ (m + 1))) := inferInstance
  have hm2 : Mono (invSESa_δ (Rep.res q A) H₂ (m + 1)) := inferInstance
  have : Mono (kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
      ≫ inf (shiftUp (Rep.res q A)) H₂ (m + 1)) ≫ invSESa_δ (Rep.res q A) H₂ (m + 1)) :=
    CategoryTheory.mono_comp' hm1 hm2
  refine (cancel_mono (kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
      ≫ inf (shiftUp (Rep.res q A)) H₂ (m + 1)) ≫ invSESa_δ (Rep.res q A) H₂ (m + 1))).1 ?_
  have factL :
      (kerInflationFunctorChange q H₂ H₁ h A (m + 2)
            ≫ (kerInflationShiftIso (Rep.res q A) H₂ m).hom)
          ≫ (kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
              ≫ inf (shiftUp (Rep.res q A)) H₂ (m + 1))
            ≫ invSESa_δ (Rep.res q A) H₂ (m + 1))
        = kernel.ι (inf A H₁ (m + 2))
          ≫ groupCohomology.map (quotMap q H₂ H₁ h) (quotInvariantsChange q H₂ H₁ h A) (m + 2) :=
    (Category.assoc _ _ _).trans <|
      (congrArg (fun t => kerInflationFunctorChange q H₂ H₁ h A (m + 2) ≫ t)
          (kerInflationShiftIso_hom_comp_ι_δ (Rep.res q A) H₂ m)).trans
        (kerInflationFunctorChange_comp_ι q H₂ H₁ h A (m + 2))
  have factR :
      ((kerInflationShiftIso A H₁ m).hom ≫ kerInfShiftKerCompFunctorChange q H₂ H₁ h A m)
          ≫ (kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
              ≫ inf (shiftUp (Rep.res q A)) H₂ (m + 1))
            ≫ invSESa_δ (Rep.res q A) H₂ (m + 1))
        = kernel.ι (inf A H₁ (m + 2))
          ≫ groupCohomology.map (quotMap q H₂ H₁ h) (quotInvariantsChange q H₂ H₁ h A) (m + 2) :=
    (Category.assoc _ _ _).trans <|
      (congrArg (fun t => (kerInflationShiftIso A H₁ m).hom ≫ t)
          (kerInfShiftKerCompFunctorChange_comp_ι_assoc q H₂ H₁ h A m
            (invSESa_δ (Rep.res q A) H₂ (m + 1)))).trans <|
        (congrArg (fun t => (kerInflationShiftIso A H₁ m).hom
              ≫ kernel.ι (kerInfShiftPcat A H₁ m ≫ inf (shiftUp A) H₁ (m + 1)) ≫ t)
            (invSESαδ_change_square q H₂ H₁ h A m)).trans
          (kerInflationShiftIso_hom_comp_ι_δ_assoc A H₁ m _)
  exact factL.trans factR.symm

/-- `(kerInflationRecMiddleIso H m).inv.app A` is `(kerInflationShiftIso A H m).inv` (the
`eqToIso rfl` bridge contributes `𝟙`). -/
lemma kerInflationRecMiddleIso_inv_app {G : Type u} [Group G] (H : Subgroup G) [H.Normal]
    (m : ℕ) (A : Rep k G) :
    (kerInflationRecMiddleIso (k := k) H m).inv.app A = (kerInflationShiftIso A H m).inv :=
  Category.id_comp _

/-- `(kerInflationRecMiddleIso H m).hom.app A` is `(kerInflationShiftIso A H m).hom`. -/
lemma kerInflationRecMiddleIso_hom_app {G : Type u} [Group G] (H : Subgroup G) [H.Normal]
    (m : ℕ) (A : Rep k G) :
    (kerInflationRecMiddleIso (k := k) H m).hom.app A = (kerInflationShiftIso A H m).hom :=
  Category.comp_id _

/-- **(i′) The middle iso `.hom` commutes with the changes.**
```
  ker (inf A H₁ (m+2))    --Hom A-->   ker (Pcat_A ≫ Q_A)
   | MIDDLE change (…FunctorChange (m+2))   | intermediate change (…CompFunctorChange)
   v                                        v
  ker (inf (Res q A) H₂ (m+2)) --Hom (Res q A)--> ker (Pcat_R ≫ Q_R)
```
-/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — recursion middle iso change square (.hom)
theorem kerInflationRecMiddleIso_hom_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInflationFunctorChange q H₂ H₁ h A (m + 2)
        ≫ (kerInflationRecMiddleIso (k := k) H₂ m).hom.app (Rep.res q A)
      = (kerInflationRecMiddleIso (k := k) H₁ m).hom.app A
        ≫ kerInfShiftKerCompFunctorChange q H₂ H₁ h A m :=
  ((congrArg (_ ≫ ·) (kerInflationRecMiddleIso_hom_app H₂ m (Rep.res q A))).trans
    (kerInflationShiftIso_change_square q H₂ H₁ h A m)).trans
    (congrArg (· ≫ _) (kerInflationRecMiddleIso_hom_app H₁ m A)).symm

/-- **(ii) The middle iso `.inv` commutes with the changes**, by iso algebra from (i′):
```
  ker (Pcat_A ≫ Q_A)  --Inv A-->   ker (inf A H₁ (m+2))
   | intermediate change (…CompFunctorChange)   | MIDDLE change (…FunctorChange (m+2))
   v                                            v
  ker (Pcat_R ≫ Q_R)  --Inv (Res q A)--> ker (inf (Res q A) H₂ (m+2))
```
-/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — recursion middle iso change square
theorem kerInflationRecMiddleIso_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInfShiftKerCompFunctorChange q H₂ H₁ h A m
        ≫ (kerInflationRecMiddleIso (k := k) H₂ m).inv.app (Rep.res q A)
      = (kerInflationRecMiddleIso (k := k) H₁ m).inv.app A
        ≫ kerInflationFunctorChange q H₂ H₁ h A (m + 2) :=
  (Iso.comp_inv_eq ((kerInflationRecMiddleIso (k := k) H₂ m).app (Rep.res q A))).2
    ((Iso.inv_hom_id_assoc ((kerInflationRecMiddleIso (k := k) H₁ m).app A) _).symm.trans
      ((congrArg ((kerInflationRecMiddleIso (k := k) H₁ m).inv.app A ≫ ·)
        (kerInflationRecMiddleIso_hom_change_square q H₂ H₁ h A m).symm).trans
        (Category.assoc _ _ _).symm))

/-- **comm₁₂ of the recursion SES change** (pointwise), with
LEFT = `kerInfShiftKerPcatFunctor H m` and MIDDLE = `kerInflationFunctor H (m+2)`:
```
  LEFT.obj A          --RecMono H₁ m .app A-->        MIDDLE.obj A
   | LEFT change (kerInfShiftKerPcatFunctorChange)     | MIDDLE change (…FunctorChange (m+2))
   v                                                   v
  LEFT.obj (Res q A)  --RecMono H₂ m .app (Res q A)--> MIDDLE.obj (Res q A)
```
-/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — group-change square, recursion mono
theorem kerInflationRecMono_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInfShiftKerPcatFunctorChange q H₂ H₁ h A m
        ≫ (kerInflationRecMonoNatTrans (k := k) H₂ m).app (Rep.res q A)
      = (kerInflationRecMonoNatTrans (k := k) H₁ m).app A
        ≫ kerInflationFunctorChange q H₂ H₁ h A (m + 2) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (kerInfShiftKerCompMono_change_square q H₂ H₁ h A m)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (kerInflationRecMiddleIso_change_square q H₂ H₁ h A m)).trans
          (Category.assoc _ _ _).symm)))

/-- **comm₂₃ of the recursion SES change** (pointwise), with
MIDDLE = `kerInflationFunctor H (m+2)` and RIGHT = `shiftUp ⋙ kerInflationFunctor H (m+1)`:
```
  MIDDLE.obj A          --Recπ H₁ m .app A-->        RIGHT.obj A
   | MIDDLE change (…FunctorChange (m+2))              | RIGHT change (…ShiftFunctorChange)
   v                                                  v
  MIDDLE.obj (Res q A)  --Recπ H₂ m .app (Res q A)--> RIGHT.obj (Res q A)
```
-/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — group-change square, recursion projection
theorem kerInflationRecπ_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInflationFunctorChange q H₂ H₁ h A (m + 2)
        ≫ (kerInflationRecπNatTrans (k := k) H₂ m).app (Rep.res q A)
      = (kerInflationRecπNatTrans (k := k) H₁ m).app A
        ≫ kerInflationShiftFunctorChange q H₂ H₁ h A m :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (kerInflationRecMiddleIso_hom_change_square q H₂ H₁ h A m)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (kerInfShiftKerCompπ_change_square q H₂ H₁ h A m)).trans
          (Category.assoc _ _ _).symm)))

/-- **The recursion SES is natural along `q`, as a morphism of short complexes of functors**
`Rep k G₁ ⥤ ModuleCat k`: from `kerInflationRecShortComplexFunctor H₁ m` to the `G₂`-recursion
SES precomposed with `Res q`.  Legs: LEFT `kerInfShiftKerPcatChangeNatTrans`, MIDDLE
`kerInflationChangeNatTrans (m+2)`, RIGHT `kerInflationShiftChangeNatTrans`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — recursion SES natural along quotient surjections
noncomputable def kerInflationRecShortComplexFunctorChange (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (m : ℕ) :
    kerInflationRecShortComplexFunctor (k := k) H₁ m ⟶
      (kerInflationRecShortComplexFunctor (k := k) H₂ m).map
        ((Functor.whiskeringLeft (Rep k G₁) (Rep k G₂) (ModuleCat k)).obj (Rep.resFunctor q)) where
  τ₁ := kerInfShiftKerPcatChangeNatTrans q H₂ H₁ h m
  τ₂ := kerInflationChangeNatTrans q H₂ H₁ h (m + 2)
  τ₃ := kerInflationShiftChangeNatTrans q H₂ H₁ h m
  comm₁₂ := by
    ext A : 2
    exact kerInflationRecMono_change_square q H₂ H₁ h A m
  comm₂₃ := by
    ext A : 2
    exact kerInflationRecπ_change_square q H₂ H₁ h A m

/-- **The recursion SES along `q` at `A`**: the evaluation at `A` of
`kerInflationRecShortComplexFunctorChange`; its legs are `kerInfShiftKerPcatFunctorChange`,
`kerInflationFunctorChange … (m+2)` and `kerInflationShiftFunctorChange` (by `rfl`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — recursion SES natural along quotient surjections
noncomputable def kerInflationRecShortComplexChange (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    (kerInflationRecShortComplexFunctor (k := k) H₁ m).map
        ((CategoryTheory.evaluation (Rep k G₁) (ModuleCat k)).obj A) ⟶
      (kerInflationRecShortComplexFunctor (k := k) H₂ m).map
        ((CategoryTheory.evaluation (Rep k G₂) (ModuleCat k)).obj (Rep.res q A)) :=
  ((CategoryTheory.evaluation (Rep k G₁) (ModuleCat k)).obj A).mapShortComplex.map
    (kerInflationRecShortComplexFunctorChange q H₂ H₁ h m)

@[simp] lemma kerInflationRecShortComplexChange_τ₁ (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    (kerInflationRecShortComplexChange q H₂ H₁ h A m).τ₁
      = kerInfShiftKerPcatFunctorChange q H₂ H₁ h A m := rfl

@[simp] lemma kerInflationRecShortComplexChange_τ₂ (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    (kerInflationRecShortComplexChange q H₂ H₁ h A m).τ₂
      = kerInflationFunctorChange q H₂ H₁ h A (m + 2) := rfl

@[simp] lemma kerInflationRecShortComplexChange_τ₃ (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    (kerInflationRecShortComplexChange q H₂ H₁ h A m).τ₃
      = kerInflationShiftFunctorChange q H₂ H₁ h A m := rfl

end GroupChangeRecSquares

end TateCohomology
