/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import Mathlib.RepresentationTheory.Rep.Res

/-!
# Foundations: Tate functoriality along a group isomorphism (relabeling)

The complete standard (inhomogeneous) Tate complex is manifestly functorial in
the group along *isomorphisms*: a group isomorphism `e : H₁ ≃* H₂` induces
equivariant bijections `H₂ⁿ ≅ H₁ⁿ` for every `n`, hence isomorphisms of the
inhomogeneous (co)chains and matching the Tate norm seam `Rep.tateNorm`; these
assemble (compatibly with `tateComplexConnectData`) into a chain isomorphism
of cochain complexes

  `tateComplex B ≅ tateComplex (Rep.res e.toMonoidHom B)`   (`B : Rep k H₂`).

This is the core group-relabeling piece behind Tate-cohomology functoriality
along a group isomorphism, which powers the Tate-range conjugation map
`N_{G/H}` on `Ĥⁿ(H, A)` (blueprint.tex `foundations:conj`, Prop. 1.18; and
`foundations:tate-cor-res`, Prop. 1.20).

Rather than transporting the complete standard *resolution* along `e` (and then
appealing to resolution-independence), we build the relabeling directly on
Mathlib's inhomogeneous (co)chain functoriality:

* `groupCohomology.cochainsMap e (𝟙 (Res_e B))` gives
  `inhomogeneousCochains B ⟶ inhomogeneousCochains (Res_e B)`;
* `groupHomology.chainsMap e.symm (id : B ⟶ Res_{e.symm} (Res_e B))` gives
  `inhomogeneousChains B ⟶ inhomogeneousChains (Res_e B)`;

both are componentwise reindexing isomorphisms (`e` a bijection), and they match
the norm seam because `Representation.norm` is invariant under relabeling the
group by a bijection.  We assemble them with `CochainComplex.ConnectData.map`
and upgrade to an isomorphism via `HomologicalComplex.isIso_of_components`.
-/

@[expose] public section

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (the idiom of `CFT/Foundations/{DimensionShift,Shapiro,Tate}.lean`).
noncomputable local instance
    instFintypeOfFiniteLocal_RepresentationTheory_Homological_TateCohomology_TateGroupIso
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

open CategoryTheory Rep Representation groupCohomology groupHomology

namespace TateCohomology

universe u

variable {k : Type u} [CommRing k] {H₁ H₂ : Type u} [Group H₁] [Group H₂]
  [Finite H₁] [Finite H₂]

/-- The identity linear map, as the coefficient morphism
`B ⟶ Res_{e.symm} (Res_e B)`: the two restrictions cancel because
`e (e.symm h) = h`.  This is the compatible coefficient morphism used to feed
`groupHomology.chainsMap` for the chains half of the relabeling. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
noncomputable def resSymmResHom (e : H₁ ≃* H₂) (B : Rep k H₂) :
    B ⟶ Rep.res e.symm.toMonoidHom (Rep.res e.toMonoidHom B) :=
  Rep.homEquiv.symm <|
    LinearMap.intertwiningMap_of_isIntertwiningMap B.ρ _ LinearMap.id
      (fun g v => by
        simp [MulEquiv.apply_symm_apply])

-- Transparent wrapper (`PORT_STANDARD.md` §5): `Rep.homEquiv.symm` of
-- `LinearMap.intertwiningMap_of_isIntertwiningMap … LinearMap.id`, i.e. the identity linear map
-- renamed as a `Rep` morphism — the `rfl` API lemma `resSymmResHom_hom_toLinearMap` just below is
-- exactly that unfolding.  See `dashboard/definitions/TateCohomology.resSymmResHom.json`.
attribute [implicit_reducible] resSymmResHom

omit [Finite H₁] [Finite H₂] in
@[simp]
lemma resSymmResHom_hom_toLinearMap (e : H₁ ≃* H₂) (B : Rep k H₂) :
    (resSymmResHom e B).hom.toLinearMap = LinearMap.id := rfl

/-- The relabeling of inhomogeneous **chains** along a group isomorphism
`e : H₁ ≃* H₂`: reindex `H₂ⁿ →₀ B` to `H₁ⁿ →₀ B` by `e.symm` in each degree. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
noncomputable def relabelChains (e : H₁ ≃* H₂) (B : Rep k H₂) :
    inhomogeneousChains B ⟶ inhomogeneousChains (Rep.res e.toMonoidHom B) :=
  groupHomology.chainsMap e.symm.toMonoidHom (resSymmResHom e B)

-- Transparent wrapper (`PORT_STANDARD.md` §5): `groupHomology.chainsMap` of the group relabeling
-- and the known coefficient morphism `resSymmResHom e B`.
attribute [implicit_reducible] relabelChains

/-- The relabeling of inhomogeneous **cochains** along a group isomorphism
`e : H₁ ≃* H₂`: reindex functions `H₂ⁿ → B` to `H₁ⁿ → B` by `e` in each degree. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
noncomputable def relabelCochains (e : H₁ ≃* H₂) (B : Rep k H₂) :
    inhomogeneousCochains B ⟶ inhomogeneousCochains (Rep.res e.toMonoidHom B) :=
  groupCohomology.cochainsMap e.toMonoidHom (𝟙 (Rep.res e.toMonoidHom B))

-- Transparent wrapper (`PORT_STANDARD.md` §5): `groupCohomology.cochainsMap` of the group
-- relabeling and the identity coefficient morphism.
attribute [implicit_reducible] relabelCochains

/-- `Representation.norm` is invariant under relabeling the group by a
bijection: `∑_{h₁} B.ρ (e h₁) = ∑_{h₂} B.ρ h₂`. -/
lemma norm_res (e : H₁ ≃* H₂) (B : Rep k H₂) :
    Representation.norm (Rep.res e.toMonoidHom B).ρ = Representation.norm B.ρ := by
  simp only [Representation.norm]
  exact Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)

/-- The group-relabeling chain map on the Tate complex, induced by a group
isomorphism `e : H₁ ≃* H₂`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
noncomputable def relabelTate (e : H₁ ≃* H₂) (B : Rep k H₂) :
    tateComplex B ⟶ tateComplex (Rep.res e.toMonoidHom B) := by
  refine CochainComplex.ConnectData.map _ _ (relabelChains e B) (relabelCochains e B) ?_
  ext x
  simp only [tateComplexConnectData, relabelChains, relabelCochains,
    Rep.tateNorm_eq, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
    Function.comp_apply, groupHomology.chainsMap_f, groupCohomology.cochainsMap_f]
  simp only [Finsupp.mapRange.linearMap_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.mapRange_single, Finsupp.lsingle_apply,
    Finsupp.lsum_single, LinearMap.pi_apply, LinearMap.funLeft_apply,
    LinearMap.compLeft_apply, Function.comp_apply, Rep.hom_id]
  exact LinearMap.congr_fun (norm_res e B) _

-- Transparent wrapper (`PORT_STANDARD.md` §5): `CochainComplex.ConnectData.map` of the two known
-- chain maps `relabelChains e B` and `relabelCochains e B` (the tactic block only discharges the
-- norm-seam compatibility side goal; the data is the `ConnectData.map` application).
attribute [implicit_reducible] relabelTate

/-- Each component of `relabelChains` is an isomorphism (reindexing a finitely
supported function along the bijection `e.symm` on `H₂ⁿ`). -/
instance relabelChains_f_isIso (e : H₁ ≃* H₂) (B : Rep k H₂) (n : ℕ) :
    IsIso ((relabelChains e B).f n) := by
  have hEq : (relabelChains e B).f n =
      (Finsupp.mapDomain.linearEquiv B.V k
        (Equiv.piCongrRight fun _ : Fin n => e.symm.toEquiv)).toModuleIso.hom := by
    apply ModuleCat.hom_ext
    simp only [relabelChains, groupHomology.chainsMap_f,
      resSymmResHom_hom_toLinearMap, Finsupp.mapRange.linearMap_id]
    rfl
  rw [hEq]; infer_instance

/-- Each component of `relabelCochains` is an isomorphism (reindexing a function
along the bijection `e` on `H₁ⁿ`). -/
instance relabelCochains_f_isIso (e : H₁ ≃* H₂) (B : Rep k H₂) (n : ℕ) :
    IsIso ((relabelCochains e B).f n) := by
  have hEq : (relabelCochains e B).f n =
      (LinearEquiv.funCongrLeft k B.V
        (Equiv.piCongrRight fun _ : Fin n => e.toEquiv)).toModuleIso.hom := by
    apply ModuleCat.hom_ext
    simp only [relabelCochains, groupCohomology.cochainsMap_f]
    rfl
  rw [hEq]; infer_instance

instance relabelTate_f_isIso (e : H₁ ≃* H₂) (B : Rep k H₂) (n : ℤ) :
    IsIso ((relabelTate e B).f n) := by
  obtain (n | n) := n
  · exact relabelCochains_f_isIso e B n
  · exact relabelChains_f_isIso e B n

instance relabelTate_isIso (e : H₁ ≃* H₂) (B : Rep k H₂) :
    IsIso (relabelTate e B) :=
  HomologicalComplex.Hom.isIso_of_components _

/-- **The group-relabeling chain isomorphism of Tate complexes.**  For a group
isomorphism `e : H₁ ≃* H₂` and `B : Rep k H₂`, an isomorphism of cochain
complexes
    `tateComplex B ≅ tateComplex (Rep.res e.toMonoidHom B)`
induced by relabeling the complete standard (inhomogeneous) complex along `e`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
noncomputable def relabelTateIso (e : H₁ ≃* H₂) (B : Rep k H₂) :
    tateComplex B ≅ tateComplex (Rep.res e.toMonoidHom B) :=
  asIso (relabelTate e B)

-- Transparent wrapper (`PORT_STANDARD.md` §5): an iso relabel, `asIso` of the already-defined
-- chain map `relabelTate e B`.  Tagging it removes the seam at the definition for the 11 theorems
-- (8 of them hidden) across the Foundations slab whose proofs had to unfold it; see
-- `dashboard/definitions/TateCohomology.relabelTateIso.json`.
attribute [implicit_reducible] relabelTateIso

/-- **The Tate-complex isomorphism induced by a compatible pair `(e, φ)`.**  For
a group isomorphism `e : H₁ ≃* H₂`, `A : Rep k H₁`, `B : Rep k H₂`, and a
compatible coefficient isomorphism `φ : Rep.res e.toMonoidHom B ≅ A`, an
isomorphism of cochain complexes `tateComplex B ≅ tateComplex A`.  It is the
group-relabeling chain isomorphism `relabelTateIso e B` followed by
`tateComplex.map φ.hom` (functorially, `(tateComplexFunctor k H₁).mapIso φ`). -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
noncomputable def tateComplexIsoOfCompatiblePair (e : H₁ ≃* H₂) {A : Rep k H₁}
    {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) :
    tateComplex B ≅ tateComplex A :=
  relabelTateIso e B ≪≫ (tateComplexFunctor k H₁).mapIso φ

-- Transparent wrapper (`PORT_STANDARD.md` §5): the `≪≫` composite of the two known isos
-- `relabelTateIso e B` and `(tateComplexFunctor k H₁).mapIso φ`.  Tagging it removes the seam at
-- the definition for the 9 theorems (6 hidden) that had to unfold it; see
-- `dashboard/definitions/TateCohomology.tateComplexIsoOfCompatiblePair.json`.
attribute [implicit_reducible] tateComplexIsoOfCompatiblePair

omit [Finite H₁] [Finite H₂] in
/-- `tateComplex.map` is functorial, stated in the `tateComplex` spelling (Mathlib only states it
for `(tateComplexFunctor k G).map`, whose objects are `tateComplex` only after unfolding the
functor). -/
lemma tateComplex_map_comp {G : Type u} [Group G] [Finite G]
    {X Y Z : Rep k G} (a : X ⟶ Y) (b : Y ⟶ Z) :
    tateComplex.map (a ≫ b) = tateComplex.map a ≫ tateComplex.map b := by
  simp only [tateComplex.map, CochainComplex.ConnectData.map_comp_map, chainsMap_id_comp,
    cochainsMap_id_comp]

omit [Finite H₁] [Finite H₂] in
/-- `tateComplex.map` preserves identities, stated in the `tateComplex` spelling. -/
lemma tateComplex_map_id {G : Type u} [Group G] [Finite G] (X : Rep k G) :
    tateComplex.map (𝟙 X) = 𝟙 (tateComplex X) := by
  simp only [tateComplex.map, chainsMap_id, cochainsMap_id, CochainComplex.ConnectData.map_id]

/-- The chain map underlying `tateComplexIsoOfCompatiblePair e φ`, in the `tateComplex` spelling:
the relabeling chain map followed by `tateComplex.map φ.hom`. -/
lemma tateComplexIsoOfCompatiblePair_hom (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    (tateComplexIsoOfCompatiblePair e φ).hom = relabelTate e B ≫ tateComplex.map φ.hom :=
  rfl

/-- **Chain-level congruence in the group isomorphism.**  Two compatible-pair Tate complex isos
agree when the group isomorphisms are equal and the coefficient isos have the same underlying
linear map. -/
theorem tateComplexIsoOfCompatiblePair_congr {e e' : H₁ ≃* H₂}
    {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (φ' : Rep.res e'.toMonoidHom B ≅ A)
    (he : e = e') (hφ : φ.hom.hom.toLinearMap = φ'.hom.hom.toLinearMap) :
    tateComplexIsoOfCompatiblePair e φ = tateComplexIsoOfCompatiblePair e' φ' := by
  subst he
  rw [Iso.ext (Rep.hom_ext (Representation.IntertwiningMap.ext hφ))]

/-- **The chain action of `tateComplexIsoOfCompatiblePair e φ` in negative degree.**  On a chain
generator `single x a` of the degree-`Int.negSucc n` Tate term (the `n`-chains `Hⁿ →₀ B`), the
compatible-pair isomorphism relabels the tuple along `e.symm` and applies `φ` to the coefficient.
Both factors (`relabelTate e B` and `tateComplex.map φ.hom`) are `groupHomology.chainsMap` in
negative degree, so this is `chainsMap_f_single` twice. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
lemma tateComplexIsoOfCompatiblePair_hom_f_negSucc_single (e : H₁ ≃* H₂) {A : Rep k H₁}
    {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) (n : ℕ) (x : Fin n → H₂) (a : B.V) :
    ((tateComplexIsoOfCompatiblePair e φ).hom.f (Int.negSucc n)) (Finsupp.single x a)
      = Finsupp.single (fun i => e.symm (x i)) (φ.hom.hom a) :=
  (congrArg ((tateComplex.map φ.hom).f (Int.negSucc n)).hom
    (chainsMap_f_single e.symm.toMonoidHom (resSymmResHom e B) n x a)).trans
    (chainsMap_f_single (MonoidHom.id H₁) φ.hom n _ _)

/-- **The natural isomorphism `Ĥⁿ(H₂, B) ≅ Ĥⁿ(H₁, A)` induced by a compatible
pair `(e, φ)`.**  For a group isomorphism `e : H₁ ≃* H₂`, `A : Rep k H₁`,
`B : Rep k H₂`, and a compatible coefficient isomorphism
`φ : Rep.res e.toMonoidHom B ≅ A`, and every `n : ℤ`, an isomorphism
    `tateCohomology B n ≅ tateCohomology A n`
obtained by applying the `n`-th homology functor to
`tateComplexIsoOfCompatiblePair e φ`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
noncomputable def tateCohomologyIsoOfCompatiblePair (e : H₁ ≃* H₂) {A : Rep k H₁}
    {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) (n : ℤ) :
    tateCohomology B n ≅ tateCohomology A n :=
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) n).mapIso
    (tateComplexIsoOfCompatiblePair e φ)

-- Transparent wrapper (`PORT_STANDARD.md` §5): a functor `mapIso` of the known iso
-- `tateComplexIsoOfCompatiblePair e φ`.  See
-- `dashboard/definitions/TateCohomology.tateCohomologyIsoOfCompatiblePair.json`.
attribute [implicit_reducible] tateCohomologyIsoOfCompatiblePair

/-- The map underlying `tateCohomologyIsoOfCompatiblePair e φ n`: the degree-`n` homology of the
chain map underlying `tateComplexIsoOfCompatiblePair e φ`. -/
lemma tateCohomologyIsoOfCompatiblePair_hom (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (n : ℤ) :
    (tateCohomologyIsoOfCompatiblePair e φ n).hom
      = HomologicalComplex.homologyMap (tateComplexIsoOfCompatiblePair e φ).hom n :=
  rfl

/-- **Module-naturality of the group-relabeling Tate chain map.**  For a group
isomorphism `e : H₁ ≃* H₂` and a morphism `f : B ⟶ B'` of `H₂`-modules, the
relabeling chain map `relabelTate e` commutes with the functoriality of
`tateComplex` in the coefficient module: relabeling then applying `f` (restricted
along `e`) equals applying `f` then relabeling.  Both `relabelTate` halves are
`chainsMap`/`cochainsMap` with a fixed group relabeling and identity coefficient,
so this is naturality of `groupHomology.chainsMap` / `groupCohomology.cochainsMap`
in the coefficient module. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
lemma relabelTate_naturality (e : H₁ ≃* H₂) {B B' : Rep k H₂} (f : B ⟶ B') :
    relabelTate e B ≫ tateComplex.map ((Rep.resFunctor e.toMonoidHom).map f)
      = tateComplex.map f ≫ relabelTate e B' := by
  -- Cochain half: naturality of `cochainsMap` in the coefficient module.
  have hcochains : relabelCochains e B ≫
        groupCohomology.cochainsMap (MonoidHom.id H₁) ((Rep.resFunctor e.toMonoidHom).map f)
      = groupCohomology.cochainsMap (MonoidHom.id H₂) f ≫ relabelCochains e B' := by
    ext i : 1
    apply ModuleCat.hom_ext
    simp only [relabelCochains, HomologicalComplex.comp_f, groupCohomology.cochainsMap_f,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom, Rep.hom_id]
    ext x g
    rfl
  -- Chain half: naturality of `chainsMap` in the coefficient module.
  have hchains : relabelChains e B ≫
        groupHomology.chainsMap (MonoidHom.id H₁) ((Rep.resFunctor e.toMonoidHom).map f)
      = groupHomology.chainsMap (MonoidHom.id H₂) f ≫ relabelChains e B' := by
    ext i : 1
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun x => LinearMap.ext fun a => ?_
    simp only [relabelChains, HomologicalComplex.comp_f, groupHomology.chainsMap_f,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom, resSymmResHom_hom_toLinearMap,
      LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      Finsupp.mapRange.linearMap_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.mapRange_single]
    rfl
  -- Assemble the two halves through the `ConnectData.map` presentation.
  refine HomologicalComplex.hom_ext _ _ fun m => ?_
  obtain (m | m) := m
  · simp only [relabelTate, tateComplex.map, HomologicalComplex.comp_f,
      CochainComplex.ConnectData.map_f]
    exact congrArg (fun t => HomologicalComplex.Hom.f t m) hcochains
  · simp only [relabelTate, tateComplex.map, HomologicalComplex.comp_f,
      CochainComplex.ConnectData.map_f]
    exact congrArg (fun t => HomologicalComplex.Hom.f t m) hchains

/-- **Congruence in the group isomorphism.**  If two group isomorphisms
`e, e' : H₁ ≃* H₂` are equal and the two compatible coefficient isomorphisms have
the same underlying `k`-linear map (their carriers agree because `Rep.res`
leaves the underlying module unchanged), then the induced compatible-pair Tate
isomorphisms coincide.  This lets us transport a `tateCohomologyIsoOfCompatiblePair`
across a propositional equality of group isomorphisms without wrestling with the
dependent type of the coefficient isomorphism. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
lemma tateCohomologyIsoOfCompatiblePair_congr_group {e e' : H₁ ≃* H₂}
    {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (φ' : Rep.res e'.toMonoidHom B ≅ A) (n : ℤ)
    (he : e = e') (hφ : φ.hom.hom.toLinearMap = φ'.hom.hom.toLinearMap) :
    tateCohomologyIsoOfCompatiblePair e φ n
      = tateCohomologyIsoOfCompatiblePair e' φ' n := by
  subst he
  rw [Iso.ext (Rep.hom_ext (Representation.IntertwiningMap.ext hφ))]

/-- **Chain-level naturality of the compatible-pair Tate complex isomorphism.**
The chain-complex version of `tateCohomologyIsoOfCompatiblePair_naturality`:
for a group isomorphism `e : H₁ ≃* H₂`, compatible coefficient isomorphisms
`φ : res e B ≅ A`, `φ' : res e B' ≅ A'`, and coefficient morphisms `g : B ⟶ B'`,
`fₐ : A ⟶ A'` fitting the compatibility square
`(res e).map g ≫ φ'.hom = φ.hom ≫ fₐ`, the isomorphisms
`tateComplexIsoOfCompatiblePair e φ` are natural in the coefficient module at the
level of the Tate cochain complexes. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
lemma tateComplexIsoOfCompatiblePair_naturality (e : H₁ ≃* H₂)
    {A A' : Rep k H₁} {B B' : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (φ' : Rep.res e.toMonoidHom B' ≅ A')
    (g : B ⟶ B') (fₐ : A ⟶ A')
    (hcomp : (Rep.resFunctor e.toMonoidHom).map g ≫ φ'.hom = φ.hom ≫ fₐ) :
    tateComplex.map g ≫ (tateComplexIsoOfCompatiblePair e φ').hom
      = (tateComplexIsoOfCompatiblePair e φ).hom ≫ tateComplex.map fₐ := by
  -- `tateComplex.map g ≫ relabelTate e B'` = `relabelTate e B ≫ tateComplex.map (Res g)`.
  rw [tateComplexIsoOfCompatiblePair_hom, tateComplexIsoOfCompatiblePair_hom, ← Category.assoc,
    ← relabelTate_naturality e g, Category.assoc, ← tateComplex_map_comp, hcomp,
    tateComplex_map_comp, Category.assoc]

/-- **Coefficient-module naturality of the compatible-pair Tate isomorphism.**
Fix a group isomorphism `e : H₁ ≃* H₂`.  Given `A A' : Rep k H₁`,
`B B' : Rep k H₂`, compatible coefficient isomorphisms `φ : res e B ≅ A` and
`φ' : res e B' ≅ A'`, a morphism `g : B ⟶ B'` of `H₂`-modules and a morphism
`fₐ : A ⟶ A'` of `H₁`-modules that fit the compatibility square
`(res e).map g ≫ φ'.hom = φ.hom ≫ fₐ`, the induced Tate-cohomology
isomorphisms `tateCohomologyIsoOfCompatiblePair e φ n` are natural in the
coefficient module:
`Ĥⁿ(g) ≫ (iso e φ') = (iso e φ) ≫ Ĥⁿ(fₐ)`.

This is the module-naturality `relabelTate_naturality` of the group-relabeling
piece, combined with functoriality of `tateComplex.map` and the compatibility
square, pushed through the homology functor. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
lemma tateCohomologyIsoOfCompatiblePair_naturality (e : H₁ ≃* H₂)
    {A A' : Rep k H₁} {B B' : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (φ' : Rep.res e.toMonoidHom B' ≅ A')
    (g : B ⟶ B') (fₐ : A ⟶ A')
    (hcomp : (Rep.resFunctor e.toMonoidHom).map g ≫ φ'.hom = φ.hom ≫ fₐ) (n : ℤ) :
    (tateCohomologyFunctor n).map g ≫ (tateCohomologyIsoOfCompatiblePair e φ' n).hom
      = (tateCohomologyIsoOfCompatiblePair e φ n).hom ≫ (tateCohomologyFunctor n).map fₐ := by
  -- Chain-level naturality square for `tateComplexIsoOfCompatiblePair`.
  have hcomplex :
      tateComplex.map g ≫ (tateComplexIsoOfCompatiblePair e φ').hom
        = (tateComplexIsoOfCompatiblePair e φ).hom ≫ tateComplex.map fₐ :=
    tateComplexIsoOfCompatiblePair_naturality e φ φ' g fₐ hcomp
  -- Push through the homology functor.
  have key := (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) n).congr_map
    hcomplex
  rw [Functor.map_comp, Functor.map_comp] at key
  -- Upstream seam (annotated `::upstream::`): `(tateCohomologyFunctor n).map` is read as
  -- `homologyFunctor.map (tateComplex.map _)`; Mathlib's `tateCohomologyFunctor` has no `map`
  -- equation, so this terminal step unfolds it.
  exact key

/-- **The compatible-pair Tate isomorphism commutes with the connecting map `δ`.**
For a group isomorphism `e : H₁ ≃* H₂`, a short exact sequence `S₂` of
`Rep k H₂`-modules and its compatible-pair image `S₁` in `Rep k H₁` (encoded by
three component coefficient isomorphisms `φ₁, φ₂, φ₃` intertwining the maps of
`S₂` — restricted along `e` — with those of `S₁`), the compatible-pair transport
`tateCohomologyIsoOfCompatiblePair e φ _` commutes with the Tate connecting
homomorphism `TateCohomology.δ` of the two long exact sequences:
`(iso φ₃ i).hom ≫ TateCohomology.δ hS₁ i = TateCohomology.δ hS₂ i ≫ (iso φ₁ (i+1)).hom`.

This is the δ-leg analogue of
`tateCohomologyIsoOfCompatiblePair_naturality` (the coefficient-map leg). It is
proved by assembling the three chain isomorphisms
`tateComplexIsoOfCompatiblePair e φⱼ` into a morphism of short exact sequences of
Tate cochain complexes and invoking the general connecting-map naturality
`HomologicalComplex.HomologySequence.δ_naturality`.  The profinite Tate-δ
naturality (`profinite-cohom-5-2-1-1`) consumes this for the compatible pair
`(QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm`, `infTransCoeffIso`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12); profinite-cohom:tate-les-mathlib
theorem tateCohomologyIsoOfCompatiblePair_δ_naturality (e : H₁ ≃* H₂)
    {S₁ : ShortComplex (Rep k H₁)} {S₂ : ShortComplex (Rep k H₂)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (φ₁ : Rep.res e.toMonoidHom S₂.X₁ ≅ S₁.X₁)
    (φ₂ : Rep.res e.toMonoidHom S₂.X₂ ≅ S₁.X₂)
    (φ₃ : Rep.res e.toMonoidHom S₂.X₃ ≅ S₁.X₃)
    (h₁₂ : (Rep.resFunctor e.toMonoidHom).map S₂.f ≫ φ₂.hom = φ₁.hom ≫ S₁.f)
    (h₂₃ : (Rep.resFunctor e.toMonoidHom).map S₂.g ≫ φ₃.hom = φ₂.hom ≫ S₁.g)
    (i : ℤ) :
    (tateCohomologyIsoOfCompatiblePair e φ₃ i).hom ≫ TateCohomology.δ hS₁ i
      = TateCohomology.δ hS₂ i ≫ (tateCohomologyIsoOfCompatiblePair e φ₁ (i + 1)).hom := by
  -- The morphism of short complexes of Tate complexes induced by the pair.
  let Ψ : S₂.map (tateComplexFunctor k H₂) ⟶ S₁.map (tateComplexFunctor k H₁) :=
    ShortComplex.homMk
      (tateComplexIsoOfCompatiblePair e φ₁).hom
      (tateComplexIsoOfCompatiblePair e φ₂).hom
      (tateComplexIsoOfCompatiblePair e φ₃).hom
      (by
        simp only [ShortComplex.map_f, tateComplexFunctor_map]
        exact (tateComplexIsoOfCompatiblePair_naturality e φ₁ φ₂ S₂.f S₁.f h₁₂).symm)
      (by
        simp only [ShortComplex.map_g, tateComplexFunctor_map]
        exact (tateComplexIsoOfCompatiblePair_naturality e φ₂ φ₃ S₂.g S₁.g h₂₃).symm)
  have hnat := HomologicalComplex.HomologySequence.δ_naturality Ψ
    (TateCohomology.map_tateComplexFunctor_shortExact hS₂)
    (TateCohomology.map_tateComplexFunctor_shortExact hS₁) i (i + 1) rfl
  have e1 : HomologicalComplex.homologyMap Ψ.τ₁ (i + 1)
      = (tateCohomologyIsoOfCompatiblePair e φ₁ (i + 1)).hom := by
    simp only [tateCohomologyIsoOfCompatiblePair,
      ]
    rfl
  have e3 : HomologicalComplex.homologyMap Ψ.τ₃ i
      = (tateCohomologyIsoOfCompatiblePair e φ₃ i).hom := by
    simp only [tateCohomologyIsoOfCompatiblePair,
      ]
    rfl
  rw [e1, e3] at hnat
  exact hnat.symm

/-! ### Agreement with `groupCohomology.map` in the ordinary range `n ≥ 1` -/

open groupCohomology in
omit [Finite H₁] [Finite H₂] in
/-- The cochain-level composite `relabelCochains e B ≫ cochainsMap (id) φ.hom` is the ordinary
cochain functoriality map `cochainsMap e.toMonoidHom φ.hom`: relabeling the group by `e` and then
applying the coefficient morphism `φ` is the same as the single `cochainsMap` for the compatible
pair `(e, φ)`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
lemma relabelCochains_comp (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    relabelCochains e B ≫ groupCohomology.cochainsMap (MonoidHom.id H₁) φ.hom
      = groupCohomology.cochainsMap e.toMonoidHom φ.hom := by
  ext i : 1
  apply ModuleCat.hom_ext
  simp only [relabelCochains, HomologicalComplex.comp_f, groupCohomology.cochainsMap_f,
    ModuleCat.hom_comp, ModuleCat.hom_ofHom, Rep.hom_id]
  ext x g
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.compLeft_apply,
    LinearMap.funLeft_apply]
  rfl

/-- The Tate/group-cohomology comparison isomorphism (for `n ≥ 1`) is precisely the positive-degree
homology identification of the Tate `ConnectData`. -/
lemma tateCohomologyIsoGroupCohomology_eq {G : Type u} [Group G] [Finite G]
    (M : Rep k G) (n : ℕ) [NeZero n] :
    tateCohomologyIsoGroupCohomology M n
      = (tateComplexConnectData M).homologyIsoPos n (n : ℤ) rfl := by
  rfl

/-- **Plain-coefficient functoriality intertwining.**  For `n ≥ 1`, the Tate
coefficient-functoriality map `(tateCohomologyFunctor n).map φ : Ĥⁿ(A) ⟶ Ĥⁿ(B)`
intertwines, under the comparison isomorphism `Ĥⁿ ≅ Hⁿ`
(`tateCohomologyIsoGroupCohomology`), with the ordinary group-cohomology
functoriality map `(groupCohomology.functor k G n).map φ : Hⁿ(A) ⟶ Hⁿ(B)`.

This is exactly the naturality square of the Mathlib natural isomorphism
`TateCohomology.isoGroupCohomology n : tateCohomologyFunctor n ≅ groupCohomology.functor k G n`
(whose components are `tateCohomologyIsoGroupCohomology _ n`), read off at `φ`.
It is the coefficient-functoriality analogue of `tateδ_comp_isoGroupCohomology`
(δ-intertwining) and
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology` (change-of-group
variant). -/
-- blueprint.tex foundations:tate-def (Def. 1.11): `Ĥⁿ = Hⁿ` for `n ≥ 1`, natural in coefficients.
theorem tateCohomologyFunctor_map_comp_isoGroupCohomology
    {G : Type u} [Group G] [Finite G] {A B : Rep k G} (φ : A ⟶ B) (n : ℕ) [NeZero n] :
    (tateCohomologyFunctor (n : ℤ)).map φ ≫
        (tateCohomologyIsoGroupCohomology B n).hom
      = (tateCohomologyIsoGroupCohomology A n).hom ≫
        (groupCohomology.functor k G n).map φ :=
  (TateCohomology.isoGroupCohomology n).hom.naturality φ

/-- **Agreement with `groupCohomology.map` in the ordinary range.**  For `n ≥ 1`, the Tate-range
compatible-pair map `tateCohomologyIsoOfCompatiblePair e φ n` agrees, under the Mathlib comparison
isomorphisms `tateCohomology _ n ≅ groupCohomology _ n`
(`tateCohomologyIsoGroupCohomology`), with the ordinary functoriality map
`groupCohomology.map e.toMonoidHom φ.hom n`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
theorem tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology (e : H₁ ≃* H₂)
    {A : Rep k H₁} {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) (n : ℕ) [NeZero n] :
    (tateCohomologyIsoOfCompatiblePair e φ (n : ℤ)).hom ≫
        (tateCohomologyIsoGroupCohomology A n).hom
      = (tateCohomologyIsoGroupCohomology B n).hom ≫
        groupCohomology.map e.toMonoidHom φ.hom n := by
  -- The homology of the relabeling map factors through the positive-degree identifications.
  have hrel : HomologicalComplex.homologyMap (relabelTate e B) (n : ℤ)
      = ((tateComplexConnectData B).homologyIsoPos n (n : ℤ) rfl).hom
        ≫ HomologicalComplex.homologyMap (relabelCochains e B) n
        ≫ ((tateComplexConnectData (Rep.res e.toMonoidHom B)).homologyIsoPos n (n : ℤ) rfl).inv :=
    CochainComplex.ConnectData.homologyMap_map_of_eq_succ
      (h := tateComplexConnectData B)
      (h' := tateComplexConnectData (Rep.res e.toMonoidHom B))
      (fK := relabelChains e B) (fL := relabelCochains e B) (f_comm := _) n (n : ℤ) rfl
  -- Likewise for the coefficient (fixed-group) map on the Tate complex.
  have hcoeff : HomologicalComplex.homologyMap (tateComplex.map φ.hom) (n : ℤ)
      = ((tateComplexConnectData (Rep.res e.toMonoidHom B)).homologyIsoPos n (n : ℤ) rfl).hom
        ≫ HomologicalComplex.homologyMap (groupCohomology.cochainsMap (MonoidHom.id H₁) φ.hom) n
        ≫ ((tateComplexConnectData A).homologyIsoPos n (n : ℤ) rfl).inv :=
    CochainComplex.ConnectData.homologyMap_map_of_eq_succ
      (h := tateComplexConnectData (Rep.res e.toMonoidHom B))
      (h' := tateComplexConnectData A)
      (fK := groupHomology.chainsMap (MonoidHom.id H₁) φ.hom)
      (fL := groupCohomology.cochainsMap (MonoidHom.id H₁) φ.hom) (f_comm := _) n (n : ℤ) rfl
  -- combine the two cochain homology maps into the ordinary functoriality map.
  have hcomb : HomologicalComplex.homologyMap (relabelCochains e B) n
      ≫ HomologicalComplex.homologyMap (groupCohomology.cochainsMap (MonoidHom.id H₁) φ.hom) n
      = HomologicalComplex.homologyMap (groupCohomology.cochainsMap e.toMonoidHom φ.hom) n := by
    rw [← HomologicalComplex.homologyMap_comp, relabelCochains_comp]
  -- The square in the uniform `homology` spelling: the compatible-pair map is the homology of
  -- `relabelTate e B ≫ tateComplex.map φ.hom` (`tateCohomologyIsoOfCompatiblePair_hom`), the
  -- comparison isos are the positive-degree identifications
  -- (`tateCohomologyIsoGroupCohomology_eq`), and `groupCohomology.map` is the homology of
  -- `cochainsMap`.
  have key : HomologicalComplex.homologyMap (relabelTate e B ≫ tateComplex.map φ.hom) (n : ℤ)
        ≫ ((tateComplexConnectData A).homologyIsoPos n (n : ℤ) rfl).hom
      = ((tateComplexConnectData B).homologyIsoPos n (n : ℤ) rfl).hom
        ≫ HomologicalComplex.homologyMap (groupCohomology.cochainsMap e.toMonoidHom φ.hom) n := by
    rw [HomologicalComplex.homologyMap_comp, hrel, hcoeff]
    -- associativity and the `inv ≫ hom` cancellations go through; then combine.
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hcomb]
  rw [tateCohomologyIsoOfCompatiblePair_hom, tateComplexIsoOfCompatiblePair_hom,
    tateCohomologyIsoGroupCohomology_eq, tateCohomologyIsoGroupCohomology_eq]
  -- Upstream seam (annotated `::upstream::`): the statement composes maps out of
  -- `tateCohomology B n` with `groupCohomology` targets, while `key` is stated at
  -- `(tateComplex B).homology n` / `(inhomogeneousCochains A).homology n`; they agree only by
  -- unfolding Mathlib's `tateCohomology`/`tateCohomologyFunctor`/`groupCohomology`.
  exact key

/-! ### Agreement with `groupHomology.map` in the negative range `n ≤ -2` -/

open groupHomology in
omit [Finite H₁] [Finite H₂] in
/-- The chain-level composite `relabelChains e B ≫ chainsMap (id) φ.hom` is the ordinary chain
functoriality map `chainsMap e.symm.toMonoidHom ψ` for the composite coefficient morphism
`ψ = resSymmResHom e B ≫ (resFunctor e.symm.toMonoidHom).map φ.hom : B ⟶ Res_{e.symm} A`:
relabeling the group by `e` (i.e. reindexing chains by `e.symm`) and then applying the coefficient
morphism `φ` is the same as the single `chainsMap` for the change-of-group pair
`(e.symm, ψ)`.  This is the homological (chains) analogue of `relabelCochains_comp`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
lemma relabelChains_comp (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    relabelChains e B ≫ groupHomology.chainsMap (MonoidHom.id H₁) φ.hom
      = groupHomology.chainsMap e.symm.toMonoidHom
          (resSymmResHom e B ≫ (Rep.resFunctor e.symm.toMonoidHom).map φ.hom) := by
  ext i : 1
  apply ModuleCat.hom_ext
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun a => ?_
  change (groupHomology.chainsMap (MonoidHom.id H₁) φ.hom).f i
        ((relabelChains e B).f i (Finsupp.single x a))
      = (groupHomology.chainsMap e.symm.toMonoidHom
          (resSymmResHom e B ≫ (Rep.resFunctor e.symm.toMonoidHom).map φ.hom)).f i
          (Finsupp.single x a)
  rw [relabelChains, groupHomology.chainsMap_f_single, groupHomology.chainsMap_f_single,
    groupHomology.chainsMap_f_single]
  rfl

/-- The Tate/group-homology comparison isomorphism (for `n ≥ 1`, degree `m = -(n+1) ≤ -2`) is
precisely the negative-degree homology identification of the Tate `ConnectData`. -/
lemma tateCohomologyIsoGroupHomology_eq {G : Type u} [Group G] [Finite G]
    (M : Rep k G) (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    tateCohomologyIsoGroupHomology M m n hmn
      = (tateComplexConnectData M).homologyIsoNeg n m hmn := by
  rfl

/-- **Agreement with `groupHomology.map` in the negative range.**  For `n ≥ 1` and
`m = -(n+1) ≤ -2`, the Tate-range compatible-pair map `tateCohomologyIsoOfCompatiblePair e φ m`
agrees, under the Mathlib comparison isomorphisms `tateCohomology _ m ≅ groupHomology _ n`
(`tateCohomologyIsoGroupHomology`, homology duality `Θ^{-n-1} ≅ Hₙ`), with the ordinary group
**homology** change-of-group functoriality map `groupHomology.map e.symm.toMonoidHom ψ n` for the
composite coefficient morphism `ψ = resSymmResHom e B ≫ (resFunctor e.symm.toMonoidHom).map φ.hom`.
This is the negative-degree (homology-duality) analogue of
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
theorem tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology (e : H₁ ≃* H₂)
    {A : Rep k H₁} {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) (m : ℤ) (n : ℕ)
    (hmn : m = -(n + 1)) [NeZero n] :
    (tateCohomologyIsoOfCompatiblePair e φ m).hom ≫
        (tateCohomologyIsoGroupHomology A m n hmn).hom
      = (tateCohomologyIsoGroupHomology B m n hmn).hom ≫
        groupHomology.map e.symm.toMonoidHom
          (resSymmResHom e B ≫ (Rep.resFunctor e.symm.toMonoidHom).map φ.hom) n := by
  -- The homology of the relabeling map factors through the negative-degree identifications.
  have hrel : HomologicalComplex.homologyMap (relabelTate e B) m
      = ((tateComplexConnectData B).homologyIsoNeg n m hmn).hom
        ≫ HomologicalComplex.homologyMap (relabelChains e B) n
        ≫ ((tateComplexConnectData (Rep.res e.toMonoidHom B)).homologyIsoNeg n m hmn).inv :=
    CochainComplex.ConnectData.homologyMap_map_of_eq_neg_succ
      (h := tateComplexConnectData B)
      (h' := tateComplexConnectData (Rep.res e.toMonoidHom B))
      (fK := relabelChains e B) (fL := relabelCochains e B) (f_comm := _) n m hmn
  -- Likewise for the coefficient (fixed-group) map on the Tate complex.
  have hcoeff : HomologicalComplex.homologyMap (tateComplex.map φ.hom) m
      = ((tateComplexConnectData (Rep.res e.toMonoidHom B)).homologyIsoNeg n m hmn).hom
        ≫ HomologicalComplex.homologyMap
            (groupHomology.chainsMap (MonoidHom.id H₁) φ.hom) n
        ≫ ((tateComplexConnectData A).homologyIsoNeg n m hmn).inv :=
    CochainComplex.ConnectData.homologyMap_map_of_eq_neg_succ
      (h := tateComplexConnectData (Rep.res e.toMonoidHom B))
      (h' := tateComplexConnectData A)
      (fK := groupHomology.chainsMap (MonoidHom.id H₁) φ.hom)
      (fL := groupCohomology.cochainsMap (MonoidHom.id H₁) φ.hom) (f_comm := _) n m hmn
  -- combine the two chain homology maps into the change-of-group functoriality map.
  have hcomb : HomologicalComplex.homologyMap (relabelChains e B) n
      ≫ HomologicalComplex.homologyMap (groupHomology.chainsMap (MonoidHom.id H₁) φ.hom) n
      = HomologicalComplex.homologyMap (groupHomology.chainsMap e.symm.toMonoidHom
          (resSymmResHom e B ≫ (Rep.resFunctor e.symm.toMonoidHom).map φ.hom)) n := by
    rw [← HomologicalComplex.homologyMap_comp, relabelChains_comp]
  -- The square in the uniform `homology` spelling (`tateCohomologyIsoOfCompatiblePair_hom`,
  -- `tateCohomologyIsoGroupHomology_eq`).
  have key : HomologicalComplex.homologyMap (relabelTate e B ≫ tateComplex.map φ.hom) m
        ≫ ((tateComplexConnectData A).homologyIsoNeg n m hmn).hom
      = ((tateComplexConnectData B).homologyIsoNeg n m hmn).hom
        ≫ HomologicalComplex.homologyMap (groupHomology.chainsMap e.symm.toMonoidHom
          (resSymmResHom e B ≫ (Rep.resFunctor e.symm.toMonoidHom).map φ.hom)) n := by
    rw [HomologicalComplex.homologyMap_comp, hrel, hcoeff]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hcomb]
  rw [tateCohomologyIsoOfCompatiblePair_hom, tateComplexIsoOfCompatiblePair_hom,
    tateCohomologyIsoGroupHomology_eq, tateCohomologyIsoGroupHomology_eq]
  -- Upstream seam (annotated `::upstream::`): the statement's objects are `tateCohomology _ m`
  -- and `groupHomology _ n`, `key`'s are `(tateComplex _).homology m` and
  -- `(inhomogeneousChains _).homology n`; Mathlib's plain defs must unfold.
  exact key

/-!
## Functoriality of the compatible-pair Tate isomorphism

The compatible pair `(e, φ)` acts functorially on Tate cohomology: the identity
compatible pair induces the identity, and compatible pairs compose.  These are
the coherences making a compatible pair act functorially; they are what the
conjugation use-case needs (inner conjugations act trivially, and `tateConj`
depends only on the coset `σH`).
-/

omit [Finite H₁] [Finite H₂] in
/-- The group-relabeling of **chains** along the identity isomorphism is the
identity chain map: reindexing `H₂ⁿ →₀ B` along `(refl).symm = refl` does
nothing.

blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20) -/
lemma relabelChains_refl (B : Rep k H₂) : relabelChains (MulEquiv.refl H₂) B = 𝟙 _ := by
  have hEq : ∀ n, (relabelChains (MulEquiv.refl H₂) B).f n =
      (Finsupp.mapDomain.linearEquiv B.V k
        (Equiv.piCongrRight fun _ : Fin n => (MulEquiv.refl H₂).symm.toEquiv)).toModuleIso.hom := by
    intro n
    apply ModuleCat.hom_ext
    simp only [relabelChains, groupHomology.chainsMap_f,
      resSymmResHom_hom_toLinearMap, Finsupp.mapRange.linearMap_id]
    rfl
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  rw [hEq n]
  have he : (Equiv.piCongrRight fun _ : Fin n => ((MulEquiv.refl H₂).symm.toEquiv))
      = Equiv.refl (Fin n → H₂) := by
    ext x i; simp
  rw [he]
  apply ModuleCat.hom_ext
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun a => ?_
  simp [Finsupp.mapDomain.linearEquiv]

/-- The group-relabeling of the Tate complex along the identity isomorphism is
the identity chain map. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
lemma relabelTate_refl (B : Rep k H₂) : relabelTate (MulEquiv.refl H₂) B = 𝟙 _ := by
  have ht := relabelChains_refl B
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  change (CochainComplex.ConnectData.map _ _ (relabelChains (MulEquiv.refl H₂) B)
    (relabelCochains (MulEquiv.refl H₂) B) _).f n = _
  obtain (n | n) := n
  · simp only [CochainComplex.ConnectData.map_f]
    rw [show relabelCochains (MulEquiv.refl H₂) B = 𝟙 _ from rfl]; rfl
  · simp only [CochainComplex.ConnectData.map_f]
    rw [ht]; rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Identity clause.**  For the identity group isomorphism `e = MulEquiv.refl H`
and the identity coefficient isomorphism, the compatible-pair Tate isomorphism
`tateCohomologyIsoOfCompatiblePair` is the identity on `tateCohomology B n`
(under the canonical identification `Rep.res (MulEquiv.refl H).toMonoidHom B = B`),
for every `n : ℤ`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
lemma tateCohomologyIsoOfCompatiblePair_refl (B : Rep k H₂) (n : ℤ) :
    tateCohomologyIsoOfCompatiblePair (MulEquiv.refl H₂) (Iso.refl B) n = Iso.refl _ := by
  refine Iso.ext ?_
  rw [Iso.refl_hom, tateCohomologyIsoOfCompatiblePair_hom, tateComplexIsoOfCompatiblePair_hom,
    relabelTate_refl, Iso.refl_hom]
  exact (congrArg (fun f => HomologicalComplex.homologyMap f n)
    ((Category.id_comp _).trans (tateComplex_map_id B))).trans
    (HomologicalComplex.homologyMap_id _ _)

set_option backward.isDefEq.respectTransparency false in
/-- **Identity-relabel compatible pair is the coefficient mapIso.**  For the
identity group relabel `MulEquiv.refl H₂` and a coefficient iso `φ : X ≅ Y` of
`Rep k H₂` (read as `Rep.res (MulEquiv.refl H₂).toMonoidHom X ≅ Y` through the
definitional identity `Rep.res (refl) X = X`), the compatible-pair Tate iso is
simply the Tate-cohomology image of `φ`.  This is the general bridge letting the
plain coefficient `mapIso` legs be folded into the compatible-pair calculus; it
is the coefficient-varying generalization of
`tateCohomologyIsoOfCompatiblePair_refl` (which is the `φ = Iso.refl` case). -/
-- blueprint.tex foundations:conj (Prop. 1.18) — CP(refl, φ) = mapIso φ
theorem tateCohomologyIsoOfCompatiblePair_refl_eq_mapIso
    {X Y : Rep k H₂} (φ : X ≅ Y) (n : ℤ) :
    tateCohomologyIsoOfCompatiblePair (MulEquiv.refl H₂)
        (φ : Rep.res (MulEquiv.refl H₂).toMonoidHom X ≅ Y) n
      = (_root_.tateCohomologyFunctor n).mapIso φ := by
  refine Iso.ext ?_
  rw [tateCohomologyIsoOfCompatiblePair_hom, Functor.mapIso_hom,
    tateComplexIsoOfCompatiblePair_hom, relabelTate_refl, Category.id_comp]
  rfl

/-- **Degree-`0` (invariants) group-relabeling map.**  For a group isomorphism
`e : H₁ ≃* H₂` and `X : Rep k H₂`, the map on degree-`0` group cohomology (the
invariants) `H⁰(H₂, X) ⟶ H⁰(H₁, Res_e X)` induced by the change-of-group
functoriality `groupCohomology.map e.toMonoidHom (𝟙 (Res_e X)) 0`, transported
across the invariants identifications `groupCohomology.H0Iso`.  Since `e` is an
isomorphism this is itself an isomorphism (the `H₂`-invariants and
`H₁`-invariants of the same underlying module coincide), but the plain morphism
form is what feeds the degree-`0` clause of the transported Tate cup product. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
noncomputable def relabelH0 (e : H₁ ≃* H₂) (X : Rep k H₂) :
    groupCohomology.H0 X ⟶ groupCohomology.H0 ((Rep.resFunctor e.toMonoidHom).obj X) :=
  groupCohomology.map e.toMonoidHom (𝟙 ((Rep.resFunctor e.toMonoidHom).obj X)) 0

-- Transparent wrapper (`PORT_STANDARD.md` §5): `groupCohomology.map` of the group relabeling and
-- the identity coefficient morphism in degree `0`.
attribute [implicit_reducible] relabelH0

set_option backward.isDefEq.respectTransparency false in
/-- **Degree-`0` intertwining of the compatible-pair Tate isomorphism.**  For a
group isomorphism `e : H₁ ≃* H₂` and `X : Rep k H₂`, the canonical
(identity-coefficient) compatible-pair Tate isomorphism at degree `0` intertwines
the tying map `tateH0ToTateZero : H⁰ ⟶ Ĥ⁰` with the invariants relabeling
`relabelH0 e X`.  This is the degree-`0` (norm-quotient) analogue of
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology` (`n ≥ 1`) and
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology` (`n ≤ -2`); the
degree-`0` comparison is the tying surjection `Ĥ⁰ = H⁰/N` rather than a plain
comparison isomorphism. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
-- Length (~50 lines): necessary as written — it is five short named steps (`hT`, `hseam`, `hnat`,
-- `hLHS`/`hRHS`, `key`) closing by `cancel_mono homologyι`. The only general piece is `hseam`
-- (opcycles-seam naturality for the relabeling), which belongs next to `tateSnakeSeamOpcycles`
-- in `TateCohomology.Tate`; it is not extracted here because its statement at the plain
-- `inhomogeneousCochains`/`tateComplex` spelling is itself the upstream object seam (see the
-- annotation). The strategy is direct, not circular; no earlier construction is wrong.
theorem tateH0ToTateZero_comp_tateCohomologyIsoOfCompatiblePair_zero (e : H₁ ≃* H₂)
    (X : Rep k H₂) :
    tateH0ToTateZero X ≫ (tateCohomologyIsoOfCompatiblePair e
        (Iso.refl ((Rep.resFunctor e.toMonoidHom).obj X)) 0).hom
      = relabelH0 e X ≫ tateH0ToTateZero ((Rep.resFunctor e.toMonoidHom).obj X) := by
  set Y := (Rep.resFunctor e.toMonoidHom).obj X with hY
  -- The compatible-pair Tate iso at degree `0`, for the identity coefficient
  -- isomorphism, is exactly the homology of the group-relabeling chain map.
  have hT : (tateCohomologyIsoOfCompatiblePair e (Iso.refl Y) 0).hom
      = HomologicalComplex.homologyMap (relabelTate e X) 0 := by
    rw [tateCohomologyIsoOfCompatiblePair_hom, tateComplexIsoOfCompatiblePair_hom, Iso.refl_hom,
      tateComplex_map_id, Category.comp_id]
  -- At degree `0` the relabeling of the Tate complex is the relabeling of the cochains.
  have hf0 : (relabelTate e X).f 0 = (relabelCochains e X).f 0 := rfl
  -- Seam-level naturality of the degree-`0` opcycles seam against the relabeling:
  -- the analogue (for the group relabeling) of `tateSnakeInputHomL₁.comm₁₂`.
  -- The `erw`s are the upstream seam: `tateSnakeSeamOpcycles` and
  -- `pOpcycles_tateSnakeSeamOpcycles` are typed at the `(cochainsFunctor k G).obj` /
  -- `(tateComplexFunctor k G).obj` object spelling, while `relabelTate`/`relabelCochains` live at
  -- `inhomogeneousCochains`/`tateComplex`; a local restatement of the lemma at the plain spelling
  -- is not type-correct at `.implicit` (§C18), so the bridge stays visible here.
  have hseam : tateSnakeSeamOpcycles X ≫ HomologicalComplex.opcyclesMap (relabelTate e X) 0
      = HomologicalComplex.opcyclesMap (relabelCochains e X) 0 ≫ tateSnakeSeamOpcycles Y := by
    apply (cancel_epi (((cochainsFunctor k H₂).obj X).pOpcycles 0)).1
    rw [pOpcycles_tateSnakeSeamOpcycles_assoc]
    rw [HomologicalComplex.p_opcyclesMap]
    rw [← Category.assoc]
    rw [HomologicalComplex.p_opcyclesMap, Category.assoc]
    erw [pOpcycles_tateSnakeSeamOpcycles]
    rw [hf0]
    rfl
  -- `relabelH0` is, definitionally, the degree-`0` homology of the cochain relabeling.
  have hrelH0 : relabelH0 e X = HomologicalComplex.homologyMap (relabelCochains e X) 0 := rfl
  -- The compatible-pair iso commutes with `homologyι` (homology naturality).
  have hnat : (tateCohomologyIsoOfCompatiblePair e (Iso.refl Y) 0).hom
        ≫ (tateComplex Y).homologyι 0
      = (tateComplex X).homologyι 0 ≫ HomologicalComplex.opcyclesMap (relabelTate e X) 0 := by
    rw [hT]
    exact HomologicalComplex.homologyι_naturality (relabelTate e X) 0
  -- Both tying maps are mono after post-composing with `homologyι`; compare there.
  have hLHS : (tateH0ToTateZero X ≫ (tateCohomologyIsoOfCompatiblePair e (Iso.refl Y) 0).hom)
        ≫ (tateComplex Y).homologyι 0
      = (inhomogeneousCochains X).homologyι 0 ≫
          tateSnakeSeamOpcycles X ≫ HomologicalComplex.opcyclesMap (relabelTate e X) 0 := by
    rw [Category.assoc, hnat, ← Category.assoc, tateH0ToTateZero_comp_homologyι, Category.assoc]
  have hRHS : (relabelH0 e X ≫ tateH0ToTateZero Y) ≫ (tateComplex Y).homologyι 0
      = (inhomogeneousCochains X).homologyι 0 ≫
          HomologicalComplex.opcyclesMap (relabelCochains e X) 0 ≫ tateSnakeSeamOpcycles Y := by
    rw [Category.assoc, tateH0ToTateZero_comp_homologyι, hrelH0, ← Category.assoc,
      HomologicalComplex.homologyι_naturality, Category.assoc]
  have key : (tateH0ToTateZero X ≫ (tateCohomologyIsoOfCompatiblePair e (Iso.refl Y) 0).hom)
        ≫ (tateComplex Y).homologyι 0
      = (relabelH0 e X ≫ tateH0ToTateZero Y) ≫ (tateComplex Y).homologyι 0 := by
    rw [hLHS, hRHS, hseam]
  exact (cancel_mono ((tateComplex Y).homologyι 0)).1 key

section Composition

variable {H₃ : Type u} [Group H₃] [Finite H₃]

/-- **Chain-level composition clause** for the compatible-pair Tate complex isomorphisms: the
composite of the two chain isos is the chain iso of the composite pair on `e₁.trans e₂`
(coefficients composed through the canonical identification
`Rep.res (e₁.trans e₂).toMonoidHom C = Rep.res e₁.toMonoidHom (Rep.res e₂.toMonoidHom C)`). -/
theorem tateComplexIsoOfCompatiblePair_hom_comp_hom (e₁ : H₁ ≃* H₂) (e₂ : H₂ ≃* H₃)
    {A : Rep k H₁} {B : Rep k H₂} {C : Rep k H₃}
    (φ₁ : Rep.res e₁.toMonoidHom B ≅ A) (φ₂ : Rep.res e₂.toMonoidHom C ≅ B) :
    (tateComplexIsoOfCompatiblePair e₂ φ₂).hom ≫ (tateComplexIsoOfCompatiblePair e₁ φ₁).hom =
      (tateComplexIsoOfCompatiblePair (e₁.trans e₂)
        ((Iso.refl _ : Rep.res (e₁.trans e₂).toMonoidHom C ≅
            Rep.res e₁.toMonoidHom (Rep.res e₂.toMonoidHom C))
          ≪≫ (Rep.resFunctor e₁.toMonoidHom).mapIso φ₂ ≪≫ φ₁)).hom := by
  refine HomologicalComplex.hom_ext _ _ fun m => ?_
  simp only [tateComplexIsoOfCompatiblePair, relabelTateIso, HomologicalComplex.comp_f,
    relabelTate]
  obtain (m | m) := m
  · -- cochains
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun g => funext fun y => ?_
    simp only [relabelCochains, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp]
    rfl
  · -- chains: relabeling composes (`chainsMap_comp`); read the identity off at degree `m`.
    have key : relabelChains (e₁.trans e₂) C ≫
          chainsMap (MonoidHom.id H₁)
            ((Iso.refl (Rep.res (e₁.trans e₂).toMonoidHom C)).hom ≫
              (Rep.resFunctor e₁.toMonoidHom).map φ₂.hom ≫ φ₁.hom)
        = relabelChains e₂ C ≫ chainsMap (MonoidHom.id H₂) φ₂.hom ≫
            relabelChains e₁ B ≫ chainsMap (MonoidHom.id H₁) φ₁.hom := by
      simp only [relabelChains, ← chainsMap_comp]
      congr 1
    have key2 := congrArg (fun h => HomologicalComplex.Hom.f h m) key
    simp only [HomologicalComplex.comp_f] at key2
    exact key2.symm

/-- **Composition clause.**  For group isomorphisms `e₁ : H₁ ≃* H₂`,
`e₂ : H₂ ≃* H₃` and compatible coefficient isomorphisms
`φ₁ : Rep.res e₁.toMonoidHom B ≅ A`, `φ₂ : Rep.res e₂.toMonoidHom C ≅ B`, the
compatible-pair Tate isomorphism for the composite pair on `e₁.trans e₂`
(coefficients composed via the canonical identification
`Rep.res (e₁.trans e₂).toMonoidHom C = Rep.res e₁.toMonoidHom (Rep.res e₂.toMonoidHom C)`)
equals the composition of the two induced isomorphisms on Tate cohomology, for
every `n : ℤ`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
lemma tateCohomologyIsoOfCompatiblePair_trans (e₁ : H₁ ≃* H₂) (e₂ : H₂ ≃* H₃)
    {A : Rep k H₁} {B : Rep k H₂} {C : Rep k H₃}
    (φ₁ : Rep.res e₁.toMonoidHom B ≅ A) (φ₂ : Rep.res e₂.toMonoidHom C ≅ B) (n : ℤ) :
    tateCohomologyIsoOfCompatiblePair (e₁.trans e₂)
        ((Iso.refl _ : Rep.res (e₁.trans e₂).toMonoidHom C ≅
            Rep.res e₁.toMonoidHom (Rep.res e₂.toMonoidHom C))
          ≪≫ (Rep.resFunctor e₁.toMonoidHom).mapIso φ₂ ≪≫ φ₁) n =
      tateCohomologyIsoOfCompatiblePair e₂ φ₂ n ≪≫
        tateCohomologyIsoOfCompatiblePair e₁ φ₁ n := by
  -- Chain-level identity (`tateComplexIsoOfCompatiblePair_hom_comp_hom`): the composite-pair
  -- Tate chain iso factors as the composition of the two induced Tate chain isos.  Then apply
  -- the homology functor, which preserves composition.
  have hchain : tateComplexIsoOfCompatiblePair (e₁.trans e₂)
        ((Iso.refl _ : Rep.res (e₁.trans e₂).toMonoidHom C ≅
            Rep.res e₁.toMonoidHom (Rep.res e₂.toMonoidHom C))
          ≪≫ (Rep.resFunctor e₁.toMonoidHom).mapIso φ₂ ≪≫ φ₁) =
      tateComplexIsoOfCompatiblePair e₂ φ₂ ≪≫
        tateComplexIsoOfCompatiblePair e₁ φ₁ := by
    refine Iso.ext ?_
    rw [Iso.trans_hom]
    exact (tateComplexIsoOfCompatiblePair_hom_comp_hom e₁ e₂ φ₁ φ₂).symm
  simp only [tateCohomologyIsoOfCompatiblePair, hchain]
  exact Functor.mapIso_trans _ _ _

end Composition

section ResTop

variable {G : Type u} [Group G] [Finite G]

/-- **Coefficient isomorphism for the full-subgroup restriction.**  Restricting
`A : Rep k G` to the full subgroup `⊤` and relabeling back to `G` along
`Subgroup.topEquiv.symm : G ≃* ⊤` recovers `A`; the underlying linear map is the
identity, since `⊤.subtype (topEquiv.symm g) = g`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) -- H = ⊤ case
noncomputable def resTopCompIso (A : Rep k G) :
    Rep.res (Subgroup.topEquiv (G := G)).symm.toMonoidHom
        (Rep.res (⊤ : Subgroup G).subtype A) ≅ A :=
  Rep.mkIso <| Representation.Equiv.mk (LinearEquiv.refl k A.V)
    (fun g => by ext v; rfl)

/-- **The full-subgroup restriction isomorphism on Tate cohomology.**  For
`A : Rep k G` and every `n : ℤ`,
    `Ĥⁿ(⊤, Res^G_⊤ A) ≅ Ĥⁿ(G, A)`,
obtained from `tateCohomologyIsoOfCompatiblePair` for the group isomorphism
`Subgroup.topEquiv.symm : G ≃* ⊤` and the coefficient isomorphism
`resTopCompIso A`.  This is the `H = ⊤` specialisation of the change-of-group
restriction, used to transfer axiom (ii) of a class module from the restricted
representation on `⊤` back to the full group. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) -- H = ⊤ case
noncomputable def tateCohomologyResTopIso [Finite ↥(⊤ : Subgroup G)] (A : Rep k G)
    (n : ℤ) :
    tateCohomology (Rep.res (⊤ : Subgroup G).subtype A) n ≅ tateCohomology A n :=
  tateCohomologyIsoOfCompatiblePair (Subgroup.topEquiv (G := G)).symm
    (resTopCompIso A) n

end ResTop

end TateCohomology
