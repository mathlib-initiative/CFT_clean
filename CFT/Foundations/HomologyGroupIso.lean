/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.RepresentationTheory.Rep.Res

/-!
# Foundations: `groupHomology` change-of-group iso along a compatible pair

For a group isomorphism `e : H₁ ≃* H₂`, coefficient representations `A : Rep k H₁`,
`B : Rep k H₂`, and a *compatible* coefficient isomorphism
`φ : Rep.res e.toMonoidHom B ≅ A`, we build the change-of-group isomorphism on
group homology
    `groupHomologyIsoOfCompatiblePair e φ n : groupHomology A n ≅ groupHomology B n`.

This is the group-**homology** analogue of the Tate compatible-pair transport
`CFT.Foundations.tateCohomologyIsoOfCompatiblePair`
(`CFT/Foundations/TateGroupIso.lean`).  It is the missing change-of-group piece
needed to thread the two-step homology deflation across
`QuotientGroup.quotientQuotientEquivQuotient W V h : (G/W)/(V/W) ≃* G/V` and `infTransCoeffIso`
(see task `profinite-cohom-3-4-3-3-1`).

We build it directly on Mathlib's inhomogeneous-chain functoriality
`groupHomology.chainsMap`: the coefficient morphism `φ.inv : A ⟶ Rep.res e B`
together with the bijective group relabeling by `e` gives a *componentwise
isomorphism* of chain complexes
    `chainsMap e.toMonoidHom φ.inv : inhomogeneousChains A ⟶ inhomogeneousChains B`,
whose homology is the desired iso.  The `refl`/`trans`/`congr_group` API mirrors
the Tate versions.

blueprint.tex `foundations:inf` (Def. 1.15); group-homology functoriality
`groupHomology.map` (`Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality`).
-/

open CategoryTheory Rep Representation groupHomology Finsupp

namespace CFT.Foundations

universe u

variable {k : Type u} [CommRing k] {H₁ H₂ : Type u} [Group H₁] [Group H₂]

/-- The underlying `k`-linear equivalence `A.V ≃ₗ[k] B.V` of a compatible
coefficient isomorphism `φ : Rep.res e.toMonoidHom B ≅ A`: the forward map is
`φ.inv` and the backward map is `φ.hom` (both act only on carriers, which
`Rep.res` leaves unchanged). -/
noncomputable def compatLinearEquiv (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) : A.V ≃ₗ[k] B.V :=
  LinearEquiv.ofLinearMap φ.inv.hom.toLinearMap φ.hom.hom.toLinearMap
    (by rw [← Rep.hom_comp_toLinearMap, φ.hom_inv_id]; rfl)
    (by rw [← Rep.hom_comp_toLinearMap, φ.inv_hom_id]; rfl)

@[simp]
lemma compatLinearEquiv_toLinearMap (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    (compatLinearEquiv e φ).toLinearMap = φ.inv.hom.toLinearMap := rfl

/-- The change-of-group **chain** map for a compatible pair `(e, φ)`:
`chainsMap e.toMonoidHom φ.inv : inhomogeneousChains A ⟶ inhomogeneousChains B`,
relabeling `H₁ⁿ →₀ A` to `H₂ⁿ →₀ B` by `e` and `φ.inv`. -/
-- blueprint.tex foundations:inf (Def. 1.15)
noncomputable def chainsMapOfCompatiblePair (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    inhomogeneousChains A ⟶ inhomogeneousChains B :=
  groupHomology.chainsMap e.toMonoidHom φ.inv

/-- Each component of `chainsMapOfCompatiblePair` is an isomorphism: it reindexes
the finitely supported functions on `H₁ⁿ` along the bijection `e` and applies the
linear equivalence `compatLinearEquiv e φ` in the coefficient. -/
instance chainsMapOfCompatiblePair_f_isIso (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (n : ℕ) :
    IsIso ((chainsMapOfCompatiblePair e φ).f n) := by
  have hEq : (chainsMapOfCompatiblePair e φ).f n =
      (Finsupp.mapDomain.linearEquiv A.V k
          (Equiv.piCongrRight fun _ : Fin n => e.toEquiv)).toModuleIso.hom
        ≫ (Finsupp.mapRange.linearEquiv (compatLinearEquiv e φ)).toModuleIso.hom := by
    apply ModuleCat.hom_ext
    simp only [chainsMapOfCompatiblePair, groupHomology.chainsMap_f, ModuleCat.hom_comp,
      LinearEquiv.toModuleIso_hom, Finsupp.mapRange.linearEquiv_toLinearMap,
      Finsupp.mapDomain.toLinearMap_linearEquiv, compatLinearEquiv_toLinearMap]
    rfl
  rw [hEq]; infer_instance

instance chainsMapOfCompatiblePair_isIso (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    IsIso (chainsMapOfCompatiblePair e φ) :=
  HomologicalComplex.Hom.isIso_of_components _

/-- **The change-of-group chain isomorphism for a compatible pair `(e, φ)`.** -/
-- blueprint.tex foundations:inf (Def. 1.15)
noncomputable def chainsIsoOfCompatiblePair (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    inhomogeneousChains A ≅ inhomogeneousChains B :=
  asIso (chainsMapOfCompatiblePair e φ)

/-- **The `groupHomology` change-of-group isomorphism induced by a compatible
pair `(e, φ)`.**  For a group isomorphism `e : H₁ ≃* H₂`, `A : Rep k H₁`,
`B : Rep k H₂`, a compatible coefficient isomorphism
`φ : Rep.res e.toMonoidHom B ≅ A`, and every `n : ℕ`, an isomorphism
    `groupHomology A n ≅ groupHomology B n`
obtained by applying the `n`-th homology functor to `chainsIsoOfCompatiblePair`.
Its forward map is the ordinary functoriality map `groupHomology.map e.toMonoidHom φ.inv n`. -/
-- blueprint.tex foundations:inf (Def. 1.15)
noncomputable def groupHomologyIsoOfCompatiblePair (e : H₁ ≃* H₂) {A : Rep k H₁}
    {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) (n : ℕ) :
    groupHomology A n ≅ groupHomology B n :=
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.down ℕ) n).mapIso
    (chainsIsoOfCompatiblePair e φ)

/-- The forward map of `groupHomologyIsoOfCompatiblePair` is the ordinary
group-homology functoriality map `groupHomology.map e.toMonoidHom φ.inv n`. -/
-- blueprint.tex foundations:inf (Def. 1.15)
lemma groupHomologyIsoOfCompatiblePair_hom (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (n : ℕ) :
    (groupHomologyIsoOfCompatiblePair e φ n).hom
      = groupHomology.map e.toMonoidHom φ.inv n := rfl

/-! ### `refl` / identity clause -/

set_option backward.isDefEq.respectTransparency false in
/-- **Identity clause.**  For the identity group isomorphism and the identity
coefficient isomorphism, the compatible-pair homology isomorphism is the
identity on `groupHomology B n`, for every `n : ℕ`. -/
-- blueprint.tex foundations:inf (Def. 1.15)
lemma groupHomologyIsoOfCompatiblePair_refl (B : Rep k H₂) (n : ℕ) :
    groupHomologyIsoOfCompatiblePair (MulEquiv.refl H₂) (Iso.refl B) n = Iso.refl _ := by
  refine Iso.ext ?_
  rw [groupHomologyIsoOfCompatiblePair_hom]
  simp only [Iso.refl_inv, Iso.refl_hom]
  exact groupHomology.map_id (A := B) (n := n)

/-! ### `congr_group` clause -/

/-- **Congruence in the group isomorphism.**  If two group isomorphisms
`e, e' : H₁ ≃* H₂` are equal and the two compatible coefficient isomorphisms have
the same underlying `k`-linear map, then the induced compatible-pair homology
isomorphisms coincide. -/
-- blueprint.tex foundations:inf (Def. 1.15)
lemma groupHomologyIsoOfCompatiblePair_congr_group {e e' : H₁ ≃* H₂}
    {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (φ' : Rep.res e'.toMonoidHom B ≅ A) (n : ℕ)
    (he : e = e') (hφ : φ.hom.hom.toLinearMap = φ'.hom.hom.toLinearMap) :
    groupHomologyIsoOfCompatiblePair e φ n
      = groupHomologyIsoOfCompatiblePair e' φ' n := by
  subst he
  rw [Iso.ext (Rep.hom_ext (Representation.IntertwiningMap.ext hφ))]

/-! ### `trans` / composition clause -/

section Composition

variable {H₃ : Type u} [Group H₃]

set_option backward.isDefEq.respectTransparency false in
/-- **Composition clause.**  For group isomorphisms `e₁ : H₁ ≃* H₂`,
`e₂ : H₂ ≃* H₃` and compatible coefficient isomorphisms
`φ₁ : Rep.res e₁.toMonoidHom B ≅ A`, `φ₂ : Rep.res e₂.toMonoidHom C ≅ B`, the
compatible-pair homology isomorphism for the composite pair on `e₁.trans e₂`
equals the composition of the two induced isomorphisms on group homology, for
every `n : ℕ`. -/
-- blueprint.tex foundations:inf (Def. 1.15)
lemma groupHomologyIsoOfCompatiblePair_trans (e₁ : H₁ ≃* H₂) (e₂ : H₂ ≃* H₃)
    {A : Rep k H₁} {B : Rep k H₂} {C : Rep k H₃}
    (φ₁ : Rep.res e₁.toMonoidHom B ≅ A) (φ₂ : Rep.res e₂.toMonoidHom C ≅ B) (n : ℕ) :
    groupHomologyIsoOfCompatiblePair (e₁.trans e₂)
        ((Iso.refl _ : Rep.res (e₁.trans e₂).toMonoidHom C ≅
            Rep.res e₁.toMonoidHom (Rep.res e₂.toMonoidHom C))
          ≪≫ (Rep.resFunctor e₁.toMonoidHom).mapIso φ₂ ≪≫ φ₁) n =
      groupHomologyIsoOfCompatiblePair e₁ φ₁ n ≪≫
        groupHomologyIsoOfCompatiblePair e₂ φ₂ n := by
  refine Iso.ext ?_
  simp only [Iso.trans_hom, groupHomologyIsoOfCompatiblePair_hom]
  -- The composite-pair inverse coefficient morphism factors as the two inverses,
  -- and the group homs compose; conclude by `groupHomology.map_comp`.
  have hcomp : ((Iso.refl (Rep.res (e₁.trans e₂).toMonoidHom C)) ≪≫
        (Rep.resFunctor e₁.toMonoidHom).mapIso φ₂ ≪≫ φ₁).inv
      = φ₁.inv ≫ (Rep.resFunctor e₁.toMonoidHom).map φ₂.inv := by
    simp
  rw [hcomp]
  exact groupHomology.map_comp e₁.toMonoidHom e₂.toMonoidHom φ₁.inv φ₂.inv n

end Composition

/-! ### Naturality of `groupHomologyIsoOfCompatiblePair` in the coefficient pair

These lemmas isolate the *coefficient-level* (compatible-pair) content used by the
profinite corLayer coefficient-transport bridge
(`CFT.ProfiniteCohomology.corLayerCoeff_transport_tail_lhs_eq_normalForm`):
once a Rep-morphism square between two compatible pairs is available, the induced
square on group homology is pure functoriality of `groupHomology.map` — no
homological (Tate) content.  They let a bridge assembly commute a coefficient
morphism through the relabel iso `groupHomologyIsoOfCompatiblePair`. -/

section Naturality

/-- Bookkeeping helper (`groupHomology` analogue of
`CFT.Foundations.map_hom_congr`): if two group homomorphisms are equal and two
coefficient morphisms have equal underlying linear maps, the induced maps on
group homology agree.  Sidesteps the `eqToHom` transport a `congr` would produce. -/
-- blueprint.tex foundations:inf (Def. 1.15) (homology map bookkeeping helper)
theorem groupHomology_map_hom_congr {G H : Type u} [Group G] [Group H]
    {A : Rep k G} {B : Rep k H} {f₁ f₂ : G →* H} (hf : f₁ = f₂)
    (φ : A ⟶ Rep.res f₁ B) (ψ : A ⟶ Rep.res f₂ B)
    (hφ : φ.hom.toLinearMap = ψ.hom.toLinearMap) (n : ℕ) :
    groupHomology.map f₁ φ n = groupHomology.map f₂ ψ n := by
  subst hf
  exact congrArg (fun θ => groupHomology.map f₁ θ n)
    (Rep.hom_ext (IntertwiningMap.ext hφ))

/-- **Naturality of `groupHomologyIsoOfCompatiblePair` (forward map) in the
coefficient pair.**  Given a group isomorphism `e : H₁ ≃* H₂`, two compatible
pairs `(e, φ)` with `φ : Rep.res e B ≅ A` and `(e, φ')` with
`φ' : Rep.res e B' ≅ A'`, and coefficient morphisms `g : B ⟶ B'` (over `H₂`),
`f : A ⟶ A'` (over `H₁`) whose relabel square commutes at the Rep level
(`hcompat : φ.inv ≫ Res_e g = f ≫ φ'.inv`), the relabel isos intertwine the two
coefficient corestrictions.  Pure `groupHomology.map` functoriality — Tate-free. -/
-- blueprint.tex foundations:inf (Def. 1.15) (compatible-pair naturality, forward)
theorem groupHomologyIsoOfCompatiblePair_hom_naturality (e : H₁ ≃* H₂)
    {B B' : Rep.{u} k H₂} {A A' : Rep.{u} k H₁}
    (φ : Rep.res e.toMonoidHom B ≅ A) (φ' : Rep.res e.toMonoidHom B' ≅ A')
    (g : B ⟶ B') (f : A ⟶ A')
    (hcompat : φ.inv ≫ (Rep.resFunctor e.toMonoidHom).map g = f ≫ φ'.inv)
    (n : ℕ) :
    (groupHomologyIsoOfCompatiblePair e φ n).hom
        ≫ groupHomology.map (MonoidHom.id H₂) g n
      = groupHomology.map (MonoidHom.id H₁) f n
        ≫ (groupHomologyIsoOfCompatiblePair e φ' n).hom := by
  rw [groupHomologyIsoOfCompatiblePair_hom, groupHomologyIsoOfCompatiblePair_hom,
    ← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology_map_hom_congr ?_ _ _ ?_ n
  · rw [MonoidHom.id_comp, MonoidHom.comp_id]
  · have := hcompat
    apply_fun (fun m => m.hom.toLinearMap) at this
    simpa using this

/-- **Naturality of `groupHomologyIsoOfCompatiblePair` (inverse map) in the
coefficient pair.**  The `.inv` form of
`groupHomologyIsoOfCompatiblePair_hom_naturality`, obtained by iso cancellation:
under the same Rep-level compatibility `hcompat`, the inverse relabel isos
intertwine the coefficient corestrictions.  This is the shape consumed by the
corLayer coefficient-transport bridge, whose invariants and coinvariants chains
both relabel along the same `e = corLayerEquiv K U` but with different
compatible coefficient isos (`tateLayerRelabelIso` vs `corLayerCoinvCompatIso`). -/
-- blueprint.tex foundations:inf (Def. 1.15) (compatible-pair naturality, inverse)
theorem groupHomologyIsoOfCompatiblePair_inv_naturality (e : H₁ ≃* H₂)
    {B B' : Rep.{u} k H₂} {A A' : Rep.{u} k H₁}
    (φ : Rep.res e.toMonoidHom B ≅ A) (φ' : Rep.res e.toMonoidHom B' ≅ A')
    (g : B ⟶ B') (f : A ⟶ A')
    (hcompat : φ.inv ≫ (Rep.resFunctor e.toMonoidHom).map g = f ≫ φ'.inv)
    (n : ℕ) :
    (groupHomologyIsoOfCompatiblePair e φ n).inv
        ≫ groupHomology.map (MonoidHom.id H₁) f n
      = groupHomology.map (MonoidHom.id H₂) g n
        ≫ (groupHomologyIsoOfCompatiblePair e φ' n).inv := by
  have hnat := groupHomologyIsoOfCompatiblePair_hom_naturality e φ φ' g f hcompat n
  rw [Iso.inv_comp_eq, ← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end Naturality

/-! ### Base-degree (`n = 0`) H₀/coinvariants handle for the `.inv` direction -/

section BaseDegree

/-- **Base-degree `H₀π`-push of the compatible-pair relabel iso, forward map.**
At `n = 0` the forward map is characterized on `H₀`/coinvariants by
`groupHomology.H0π_comp_map`: pushing along `H0π` reduces to the underlying
coinvariants-level linear map `φ.inv.toModuleCatHom` (the compatible-pair
relabel `A_{H₁} → B_{H₂}`). -/
-- blueprint.tex foundations:inf (Def. 1.15) / profinite-cohom:functor-limit (b)
theorem groupHomologyIsoOfCompatiblePair_hom_H0π (e : H₁ ≃* H₂) {A : Rep k H₁}
    {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) :
    groupHomology.H0π A ≫ (groupHomologyIsoOfCompatiblePair e φ 0).hom
      = φ.inv.toModuleCatHom ≫ groupHomology.H0π B := by
  rw [groupHomologyIsoOfCompatiblePair_hom, groupHomology.H0π_comp_map]

/-- **Base-degree `H₀π`-push of the compatible-pair relabel iso, inverse map.**
The reusable base-degree handle for the `.inv` direction: pushing `H0π B` through
`(groupHomologyIsoOfCompatiblePair e φ 0).inv` equals the *reverse* coinvariants
relabel `φ.hom.toModuleCatHom : B.V → A.V` followed by `H0π A`.  Here
`φ.hom.toModuleCatHom` is the genuine compatible-pair relabel `B_{H₂} → A_{H₁}`
(the underlying linear map of the inverse coefficient iso), which is inverse to
the forward relabel `φ.inv.toModuleCatHom` used by
`groupHomologyIsoOfCompatiblePair_hom_H0π`.

Proved by iso cancellation from the forward `H0π`-push and the coefficient
identity `φ.hom ≫ φ.inv = 𝟙`. -/
-- blueprint.tex foundations:inf (Def. 1.15) / profinite-cohom:functor-limit (b)
theorem groupHomologyIsoOfCompatiblePair_inv_H0π (e : H₁ ≃* H₂) {A : Rep k H₁}
    {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) :
    groupHomology.H0π B ≫ (groupHomologyIsoOfCompatiblePair e φ 0).inv
      = φ.hom.toModuleCatHom ≫ groupHomology.H0π A := by
  have hid : φ.hom.toModuleCatHom ≫ φ.inv.toModuleCatHom
      = 𝟙 (ModuleCat.of k B.V) := by
    change ModuleCat.ofHom φ.hom.hom.toLinearMap
        ≫ ModuleCat.ofHom φ.inv.hom.toLinearMap = _
    rw [← ModuleCat.ofHom_comp, ← Rep.hom_comp_toLinearMap, φ.hom_inv_id]
    rfl
  rw [Iso.comp_inv_eq, Category.assoc, groupHomologyIsoOfCompatiblePair_hom_H0π,
    ← Category.assoc, hid, Category.id_comp]

end BaseDegree

end CFT.Foundations
