/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import CFT.RepresentationTheory.Homological.TateCohomology.CochainComplex

public import CFT.Algebra.Homology.HomologyIsoSc


/-!
# Foundations: Tate cohomology `Ĥⁿ(G, A)` and the Tate long exact sequence

For a **finite** group `G` and a `G`-module `A`, this module exposes a thin,
well-namespaced (`TateCohomology`) API over the Mathlib Tate-cohomology
declarations, so that every downstream Tate-layer foundations module
(dimension shifting, `cor`/`res`, `foundations:tate-cor-res`, Shapiro, …)
builds on stable names.

* Mathlib's `tateCohomology` — the Tate cohomology `Ĥⁿ(G, A)`, `n ∈ ℤ`,
  defined as the `n`-th homology of the *complete standard resolution*
  (Mathlib's `tateComplex`, obtained by gluing the inhomogeneous chain and
  cochain complexes along the norm map `Rep.tateNorm`).
  -- blueprint.tex foundations:tate-def (Def. 1.11)

* The blueprint's low-degree / degree identifications:
  - `Ĥⁿ(G, A) ≅ Hⁿ(G, A)` for `n ≥ 1` (`tateCohomologyIsoGroupCohomology`);
  - `Ĥ⁻ⁿ⁻¹(G, A) ≅ Hₙ(G, A)` (group homology) for `n ≥ 1`
    (`tateCohomologyIsoGroupHomology`);
  - `Ĥ⁰ ≅ Aᴳ / N_G A` and `Ĥ⁻¹ ≅ ₙA / I_G A` are recovered only up to a
    *constructed isomorphism* (built in `foundations-5-1`); they are **not**
    defeq to `(tateComplex A).homology 0 / -1` (see the `Reuse` note below).

* Mathlib's `TateCohomology.δ` and the exactness lemmas
  `TateCohomology.exact₁ / exact₃` — together with `tate_exact₂`, proved here —
  assemble the **Tate long exact sequence**, unbounded in both directions, with
  `δ` natural (`TateCohomology.δ_naturality`).
  -- blueprint.tex foundations:tate-les (Thm. 1.12)

## Reuse

Per `skeleton.md`, both nodes are `reuse` over
`Mathlib/RepresentationTheory/Homological/TateCohomology/Basic.lean`:

* the definition wraps `tateCohomology` / `tateCohomologyFunctor`, built from
  `tateComplex` and `Rep.tateNorm`. The blueprint's complete standard
  resolution `X_•(G, ℤ)` with `X_n = X_{-1-n} = ℤ[G^{n+1}]` and the norm gluing
  `∂₀ : X₀ → X₋₁` is realised in Mathlib by `tateComplexConnectData`, which glues
  `inhomogeneousChains` (degrees `< 0`) to `inhomogeneousCochains`
  (degrees `≥ 0`) via `Rep.tateNorm` (the map induced by `a ↦ ∑_{σ∈G} σ • a`).
  The explicit isomorphisms `Ĥ⁰ ≅ ker ∂₁ / im N_G = Aᴳ / N_G A` and
  `Ĥ⁻¹ ≅ ker N_G / im ∂₋₁ = ₙA / I_G A` are not provided by Mathlib and are
  built in task `foundations-5-1`, along with the tying exact sequence
  `0 → Ĥ⁻¹ → H₀ → H⁰ → Ĥ⁰ → 0`.

* the long exact sequence wraps `TateCohomology.δ`, `TateCohomology.exact₁`,
  `TateCohomology.exact₃`, and `TateCohomology.δ_naturality`.

We do **not** re-define the Tate complex, the norm map, or the connecting
homomorphism here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits groupCohomology groupHomology

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- `Fintype` out of `[Finite]`: this module carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- every statement below stays defeq-interchangeable with the `Fintype.ofFinite _` spelling used
-- by the neighbouring modules (same pattern as
-- `CFT/ProfiniteCohomology/TateShapiroNegDeltaRHS.lean`).
noncomputable local instance instFintypeOfFiniteLocal_RepresentationTheory_Homological_TateCohomology_Tate (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- `tateCohomology A n` is by definition the `n`-th homology of
the complete standard resolution `tateComplex A`. -/
theorem tateCohomology_def (A : Rep k G) (n : ℤ) :
    tateCohomology A n = (tateComplex A).homology n :=
  rfl

/-- For `n ≥ 1` Tate cohomology agrees with ordinary group cohomology:
`Ĥⁿ(G, A) ≅ Hⁿ(G, A)`. Wrapper over `TateCohomology.isoGroupCohomology`,
evaluated at `A`.
-- blueprint.tex foundations:tate-def (Def. 1.11): `Ĥⁿ = Hⁿ` for `n ≥ 1`. -/
noncomputable def tateCohomologyIsoGroupCohomology (A : Rep k G) (n : ℕ) [NeZero n] :
    tateCohomology A (n : ℤ) ≅ groupCohomology A n :=
  (TateCohomology.isoGroupCohomology n).app A

-- Transparent wrapper (`PORT_STANDARD.md` §5): the `.app A` of Mathlib's natural isomorphism
-- `TateCohomology.isoGroupCohomology n`.  Tagging it removes the transparency seam of
-- `TateCohomology.TateGroupIso.tateCohomologyIsoGroupCohomology_eq`; see
-- `dashboard/definitions/TateCohomology.tateCohomologyIsoGroupCohomology.json`.
attribute [implicit_reducible] tateCohomologyIsoGroupCohomology

/-- For `n ≥ 1` the `(-n-1)`-th Tate cohomology agrees with group homology:
`Ĥ⁻ⁿ⁻¹(G, A) ≅ Hₙ(G, A)`. Wrapper over `TateCohomology.isoGroupHomology`,
evaluated at `A`.
-- blueprint.tex foundations:tate-def (Def. 1.11): `Ĥⁿ ≅ H₋ₙ₋₁` for `n ≤ -2`. -/
noncomputable def tateCohomologyIsoGroupHomology (A : Rep k G) (m : ℤ) (n : ℕ)
    (hmn : m = -(n + 1)) [NeZero n] :
    tateCohomology A m ≅ groupHomology A n :=
  (TateCohomology.isoGroupHomology m n hmn).app A

-- Transparent wrapper (a natural-iso component: `(TateCohomology.isoGroupHomology m n hmn).app A`),
-- so the tag removes the seams its consumers would otherwise carry (PORT_STANDARD §2/§5; task
-- port-profinitecohomology-l01-7-1); written as an `attribute` line rather than
-- `@[implicit_reducible]` on the `def` so that the signature text compared by
-- `scripts/port_gate_check.py sigdiff` is untouched.
attribute [implicit_reducible] tateCohomologyIsoGroupHomology

/-- Exactness of the Tate long exact sequence at `Ĥⁿ(G, B)` (the *middle*):
`Ĥⁿ(G, A) --f--> Ĥⁿ(G, B) --g--> Ĥⁿ(G, C)` is exact. Transported from the
general homology-sequence middle exactness `homology_exact₂` of
`map_tateComplexFunctor_shortExact hS` so that the maps read as functor maps.
Mathlib's `TateCohomology` API provides `exact₁`/`exact₃` but not `exact₂`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12)
theorem tate_exact₂ {S : ShortComplex (Rep k G)} (hS : S.ShortExact) (n : ℤ) :
    (ShortComplex.mk ((tateCohomologyFunctor n).map S.f)
      ((tateCohomologyFunctor n).map S.g)
      (by
        have : (tateCohomologyFunctor (R := k) (G := G) n).PreservesZeroMorphisms := by
          dsimp only [_root_.tateCohomologyFunctor]
          infer_instance
        rw [← Functor.map_comp, S.zero, Functor.map_zero])).Exact :=
  (TateCohomology.map_tateComplexFunctor_shortExact hS).homology_exact₂ n

/-!
### Low-degree identifications and the tying exact sequence

Mathlib's `TateCohomology` API stops short of the blueprint's *explicit*
descriptions in the bottom two degrees:

* `Ĥ⁰(G, A) ≅ Aᴳ / N_G A`   (fixed points modulo the norm image), and
* `Ĥ⁻¹(G, A) ≅ ₙA / I_G A`  (the norm kernel modulo the augmentation submodule),

tied together by the four-term exact sequence
`0 → Ĥ⁻¹(G,A) → H₀(G,A) → H⁰(G,A) → Ĥ⁰(G,A) → 0`, whose middle map is the norm
`N_G : A_G → Aᴳ` induced by `a ↦ ∑_{σ∈G} σ • a`.  These are the `build`
remainder flagged in the `foundations:tate-def` reuse remark.

The engine is the norm map `A_G → Aᴳ` on (co)invariants; the blueprint's two
quotients are then its **cokernel** (`Aᴳ / N_G A`) and its **kernel**
(`ₙA / I_G A`, using that `I_G A ⊆ ker N_G`), and the tying sequence is the
standard kernel/cokernel four-term sequence transported along Mathlib's
`groupHomology.H0Iso` (`H₀ ≅ A_G`) and `groupCohomology.H0Iso` (`H⁰ ≅ Aᴳ`).
-/

-- blueprint.tex foundations:tate-def (Def. 1.11): the norm `N_G : A_G → Aᴳ`.
/-- The norm map `N_G : A_G → Aᴳ` descending to the coinvariants and landing in
the invariants. It is induced by `Representation.norm A.ρ` (`a ↦ ∑_{σ∈G} σ • a`),
which lands in the invariants (`Representation.self_norm_apply`) and kills the
augmentation submodule (`norm_self_apply`), hence descends from `A_G`. -/
noncomputable def normCoinvariantsToInvariants (A : Rep k G) :
    (Rep.coinvariantsFunctor k G).obj A ⟶ ModuleCat.of k A.ρ.invariants :=
  ModuleCat.ofHom <| Representation.Coinvariants.lift A.ρ
    (A.ρ.norm.codRestrict A.ρ.invariants fun x => by
      rw [Representation.mem_invariants]; intro g; exact A.ρ.self_norm_apply g x)
    (fun g => by ext x; exact A.ρ.norm_self_apply g x)

attribute [implicit_reducible] normCoinvariantsToInvariants


/-- `normCoinvariantsToInvariants` sends the class of `a` in `A_G` to the norm `N_G a`. -/
lemma normCoinvariantsToInvariants_coinvariantsMk (A : Rep k G) (a : A.V) :
    ((normCoinvariantsToInvariants A).hom (((Rep.coinvariantsMk k G).app A).hom a) : A.V) =
      A.ρ.norm a := by
  rw [Rep.coinvariantsMk_app_hom, normCoinvariantsToInvariants, ModuleCat.hom_ofHom,
    Representation.Coinvariants.lift_mk, LinearMap.codRestrict_apply]

/-- **Naturality of the norm** `N_G : A_G → Aᴳ`: the map
`normCoinvariantsToInvariants` is a natural transformation
`Rep.coinvariantsFunctor k G ⟶ Rep.invariantsFunctor k G`. For a `G`-hom
`φ : A ⟶ B` the square with `coinvariantsFunctor.map φ` and `invariantsFunctor.map φ`
commutes, because the norm `∑_σ ρ σ` commutes with the `G`-equivariant `φ`.
Shared single source of truth consumed by both `Induced.lean` and
`AcyclicResolution.lean`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): naturality of the norm `N_G`
lemma normCoinvariantsToInvariants_naturality {A B : Rep k G} (φ : A ⟶ B) :
    (Rep.coinvariantsFunctor k G).map φ ≫ normCoinvariantsToInvariants B
      = normCoinvariantsToInvariants A ≫ (Rep.invariantsFunctor k G).map φ := by
  have : Mono (ModuleCat.ofHom B.ρ.invariants.subtype) :=
    (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)
  rw [← cancel_mono (ModuleCat.ofHom B.ρ.invariants.subtype)]
  apply Rep.coinvariantsFunctor_hom_ext
  ext x
  change B.ρ.norm (φ.hom x) = φ.hom (A.ρ.norm x)
  simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun σ _ => (Rep.hom_comm_apply φ σ x).symm

-- blueprint.tex foundations:tate-def (Def. 1.11): the norm on group (co)homology.
/-- The norm map `N_G : H₀(G, A) → H⁰(G, A)`, i.e. `A_G → Aᴳ`, obtained by
transporting `normCoinvariantsToInvariants` along `groupHomology.H0Iso`
(`H₀ ≅ A_G`) and `groupCohomology.H0Iso` (`H⁰ ≅ Aᴳ`). This is the middle map of
the tying exact sequence. -/
noncomputable def tateH0Norm (A : Rep k G) :
    groupHomology.H0 A ⟶ groupCohomology.H0 A :=
  (groupHomology.H0Iso A).hom ≫ normCoinvariantsToInvariants A ≫
    (groupCohomology.H0Iso A).inv

attribute [implicit_reducible] tateH0Norm

-- (`omit` keeps the binder list byte-identical to the statement this moved from, without
-- duplicating the section's `[Finite G]`.)
omit [Finite G] in
/-- The definitional presentation of `TateCohomology.tateH0Norm` as the concrete norm
`M_G → M^G` conjugated by the degree-0 identifications, stated as an API lemma: it is the
intended unfolding point of the definition, so consumers rewrite with it instead of
unfolding `tateH0Norm` inside their own proofs (PORT_STANDARD.md rule 2,
`dashboard/definitions/TateCohomology.tateH0Norm.json`).  Moved here from
`CFT/Foundations/Induced.lean`, next to the definition it unfolds, by task
`port-classformations-l01-2-1-1`. -/
theorem tateH0Norm_eq_H0Iso_comp [Finite G] (A : Rep.{u} k G) :
    tateH0Norm A = (groupHomology.H0Iso A).hom ≫ normCoinvariantsToInvariants A ≫
      (groupCohomology.H0Iso A).inv := rfl


-- blueprint.tex foundations:tate-def (Def. 1.11): naturality of the norm on (co)homology.
/-- **Naturality of `tateH0Norm`.** For a `G`-hom `φ : A ⟶ B`, the abstract norm
`N_G : H₀ → H⁰` commutes with the functorial maps on group (co)homology. This is
assembled from `normCoinvariantsToInvariants_naturality` (naturality of the
concrete norm `A_G → Aᴳ`) sandwiched between the Mathlib naturality squares of
`groupHomology.H0Iso` (`H₀ ≅ A_G`) and `groupCohomology.H0Iso` (`H⁰ ≅ Aᴳ`),
namely `groupHomology.map_id_comp_H0Iso_hom` and
`groupCohomology.map_id_comp_H0Iso_hom`. Consumed by the naturality of
`tateH0ToTateZero` (foundations-16-1-4-1). -/
lemma tateH0Norm_naturality {A B : Rep k G} (φ : A ⟶ B) :
    groupHomology.map (MonoidHom.id G) φ 0 ≫ tateH0Norm B
      = tateH0Norm A ≫ groupCohomology.map (MonoidHom.id G) φ 0 := by
  dsimp only [tateH0Norm]
  rw [groupHomology.map_id_comp_H0Iso_hom_assoc,
    reassoc_of% (normCoinvariantsToInvariants_naturality φ)]
  rw [← cancel_mono (groupCohomology.H0Iso B).hom]
  simp only [Category.assoc, groupCohomology.map_id_comp_H0Iso_hom,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-!
#### Homological core: computing `Ĥ⁰` and `Ĥ⁻¹`

Mathlib's `CochainComplex.ConnectData` API computes the homology of `tateComplex`
in every degree **except** the two connecting degrees `0` and `-1`
(`Mathlib/Algebra/Homology/Embedding/Connect.lean` flags this as a TODO).  We
discharge those two computations here.

The degree-0 short complex of `tateComplex A` is
`K.X 0  --tateNorm-->  L.X 0  --d₀₁-->  L.X 1`, so `Ĥ⁰ = ker d₀₁ / im tateNorm`.
Since `ker d₀₁ ≅ Aᴳ` and `im tateNorm` in `Aᴳ` is the norm image, we get
`Ĥ⁰ ≅ Aᴳ / N_G A = cokernel (tateH0Norm A)`.
-/

section LowDegreeCore

variable (A : Rep k G)

/-- The degree-`0` short complex `K.X 0 --tateNorm--> L.X 0 --d₀₁--> L.X 1` of the
Tate complex (`tateComplex A` around the connecting degree `0`). -/
noncomputable abbrev tateSC0 : ShortComplex (ModuleCat k) :=
  (tateComplex A).sc' (-1) 0 1

lemma tateSC0_f : (tateSC0 A).f = Rep.tateNorm A := by
  rw [HomologicalComplex.shortComplexFunctor'_obj_f, tateComplex_d_neg_one]

lemma tateSC0_g : (tateSC0 A).g = (inhomogeneousCochains A).d 0 1 := by
  rw [HomologicalComplex.shortComplexFunctor'_obj_g, CochainComplex.ConnectData.cochainComplex_d,
    CochainComplex.ConnectData.d_zero_one]

/-- The bridge isomorphism `ker d₀₁ ≅ Aᴳ` identifying the categorical kernel of the
degree-`(0→1)` differential of the Tate complex with the invariants. -/
noncomputable def tateKer0Iso :
    kernel (tateSC0 A).g ≅ ModuleCat.of k A.ρ.invariants :=
  kernelIsoOfEq (tateSC0_g A) ≪≫
    kernel.mapIso _ (d₀₁ A) (cochainsIso₀ A) (cochainsIso₁ A) (comp_d₀₁_eq A).symm ≪≫
    ModuleCat.kernelIsoKer (d₀₁ A) ≪≫
    (LinearEquiv.ofEq _ _ (d₀₁_ker_eq_invariants A)).toModuleIso

attribute [implicit_reducible] tateKer0Iso


attribute [local implicit_reducible]
    CochainComplex.ConnectData.cochainComplex
    CochainComplex.ConnectData.X in
lemma tateKer0Iso_hom_subtype :
    (tateKer0Iso A).hom ≫ ModuleCat.ofHom A.ρ.invariants.subtype =
      kernel.ι (tateSC0 A).g ≫ (cochainsIso₀ A).hom := by
  have hofEq : (LinearEquiv.ofEq _ _ (d₀₁_ker_eq_invariants A)).toModuleIso.hom ≫
      ModuleCat.ofHom A.ρ.invariants.subtype =
      ModuleCat.ofHom (LinearMap.ker (d₀₁ A).hom).subtype := by
    ext x; rfl
  dsimp only [tateKer0Iso]
  simp only [Iso.trans_hom, Category.assoc, kernel.mapIso_hom]
  rw [hofEq, ModuleCat.kernelIsoKer_hom_ker_subtype, kernel.lift_ι,
    kernelIsoOfEq_hom_comp_ι_assoc]

/-- The canonical epimorphism `K.X 0 ↠ A_G` from the zeroth chains onto the
coinvariants (the group-homology `H₀` presentation). -/
noncomputable def tateAlpha0 :
    (inhomogeneousChains A).X 0 ⟶ (Rep.coinvariantsFunctor k G).obj A :=
  (chainsIso₀ A).hom ≫ (Rep.coinvariantsMk k G).app A

attribute [implicit_reducible] tateAlpha0


instance : Epi (tateAlpha0 A) := by
  unfold tateAlpha0; infer_instance

@[reassoc]
lemma normMk_subtype :
    (Rep.coinvariantsMk k G).app A ≫ normCoinvariantsToInvariants A ≫
        ModuleCat.ofHom A.ρ.invariants.subtype =
      ModuleCat.ofHom (Representation.norm A.ρ) := by
  ext x
  rfl

lemma tateNorm_eq' : Rep.tateNorm A =
    (chainsIso₀ A).hom ≫ ModuleCat.ofHom (Representation.norm A.ρ) ≫
      (cochainsIso₀ A).inv := rfl

lemma tateNorm_cochains :
    Rep.tateNorm A ≫ (cochainsIso₀ A).hom =
      (chainsIso₀ A).hom ≫ ModuleCat.ofHom (Representation.norm A.ρ) := by
  rw [tateNorm_eq']
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

lemma tateAlpha0_norm_subtype :
    tateAlpha0 A ≫ normCoinvariantsToInvariants A ≫
        ModuleCat.ofHom A.ρ.invariants.subtype =
      (chainsIso₀ A).hom ≫ ModuleCat.ofHom (Representation.norm A.ρ) := by
  rw [tateAlpha0, Category.assoc, normMk_subtype]

-- `[local implicit_reducible]` seam, replacing a `respectTransparency false` flag (§G5, honest):
-- the `tateSC0.X₁ ≡ (inhomogeneousChains).X 0` defeq crosses `shortComplexFunctor'` (now
-- `implicit_reducible` globally upstream as of the master bump — no local set needed) + the
-- `ConnectData` dispatch (propose upstream).  Floor: reducible + local implicit seam (gate-verified).
attribute [local implicit_reducible]
    CochainComplex.ConnectData.cochainComplex
    CochainComplex.ConnectData.X in
lemma tateW0 :
    kernel.lift (tateSC0 A).g (tateSC0 A).f (tateSC0 A).zero ≫ (tateKer0Iso A).hom =
      (Iso.refl _).hom ≫ (tateAlpha0 A ≫ normCoinvariantsToInvariants A) := by
  have : Mono (ModuleCat.ofHom A.ρ.invariants.subtype) :=
    (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)
  rw [← cancel_mono (ModuleCat.ofHom A.ρ.invariants.subtype),
    Category.assoc, tateKer0Iso_hom_subtype, ← Category.assoc, kernel.lift_ι]
  change Rep.tateNorm A ≫ (cochainsIso₀ A).hom =
    (tateAlpha0 A ≫ normCoinvariantsToInvariants A) ≫
      ModuleCat.ofHom A.ρ.invariants.subtype
  rw [tateNorm_cochains, Category.assoc, tateAlpha0_norm_subtype]

/-- The cokernel of the concrete norm `A_G → Aᴳ` agrees with the cokernel of the
abstract norm `tateH0Norm : H₀ → H⁰`, since the latter differs from the former by
the isomorphisms `H₀ ≅ A_G` and `H⁰ ≅ Aᴳ`. -/
noncomputable def cokernelTateToNorm0 :
    cokernel (tateH0Norm A) ≅ cokernel (normCoinvariantsToInvariants A) :=
  cokernelEpiComp (groupHomology.H0Iso A).hom
      (normCoinvariantsToInvariants A ≫ (groupCohomology.H0Iso A).inv) ≪≫
    (cokernel.mapIso _ (normCoinvariantsToInvariants A) (Iso.refl _)
      (groupCohomology.H0Iso A)
      (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.refl_hom,
        Category.id_comp]) :
      cokernel (normCoinvariantsToInvariants A ≫ (groupCohomology.H0Iso A).inv) ≅
        cokernel (normCoinvariantsToInvariants A))

attribute [implicit_reducible] cokernelTateToNorm0


/-!
The degree-`(-1)` short complex of `tateComplex A` is
`K.X 1 --d₁₀--> K.X 0 --tateNorm--> L.X 0`, so `Ĥ⁻¹ = ker tateNorm / im d₁₀`.
Dually to degree `0`: `coker d₁₀ ≅ A_G` and the descended map is the norm, giving
`Ĥ⁻¹ ≅ ker (tateH0Norm A)`.
-/

/-- The degree-`(-1)` short complex `K.X 1 --d₁₀--> K.X 0 --tateNorm--> L.X 0` of the
Tate complex (around the connecting degree `-1`). -/
noncomputable abbrev tateSC1 : ShortComplex (ModuleCat k) :=
  (tateComplex A).sc' (-2) (-1) 0

lemma tateSC1_f : (tateSC1 A).f = (inhomogeneousChains A).d 1 0 := by
  rw [HomologicalComplex.shortComplexFunctor'_obj_f, CochainComplex.ConnectData.cochainComplex_d,
    CochainComplex.ConnectData.d_sub_two_sub_one]

lemma tateSC1_g : (tateSC1 A).g = Rep.tateNorm A := by
  rw [HomologicalComplex.shortComplexFunctor'_obj_g, tateComplex_d_neg_one]

/-- The bridge isomorphism `coker d₁₀ ≅ A_G` identifying the categorical cokernel of
the degree-`(-2→-1)` differential of the Tate complex with the coinvariants. -/
noncomputable def tateCoker0Iso :
    cokernel (tateSC1 A).f ≅ (Rep.coinvariantsFunctor k G).obj A :=
  cokernelIsoOfEq (tateSC1_f A) ≪≫
    cokernel.mapIso _ (d₁₀ A) (chainsIso₁ A) (chainsIso₀ A) (comp_d₁₀_eq A).symm ≪≫
    ModuleCat.cokernelIsoRangeQuotient (d₁₀ A) ≪≫
    (Submodule.quotEquivOfEq _ _ (range_d₁₀_eq_coinvariantsKer A)).toModuleIso

attribute [implicit_reducible] tateCoker0Iso


omit [Finite G] in
private lemma rangeMkQ_quotEquiv :
    ModuleCat.ofHom (LinearMap.range (d₁₀ A).hom).mkQ ≫
      (Submodule.quotEquivOfEq _ _ (range_d₁₀_eq_coinvariantsKer A)).toModuleIso.hom =
      (Rep.coinvariantsMk k G).app A := by
  ext x; rfl

omit [Finite G] in
private lemma piD10_coinv :
    cokernel.π (d₁₀ A) ≫ (ModuleCat.cokernelIsoRangeQuotient (d₁₀ A)).hom ≫
      (Submodule.quotEquivOfEq _ _ (range_d₁₀_eq_coinvariantsKer A)).toModuleIso.hom =
      (Rep.coinvariantsMk k G).app A := by
  rw [← Category.assoc, ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom,
    rangeMkQ_quotEquiv]

attribute [local implicit_reducible]
    CochainComplex.ConnectData.cochainComplex
    CochainComplex.ConnectData.X in
private lemma tateCoker0Iso_pi :
    cokernel.π (tateSC1 A).f ≫ (tateCoker0Iso A).hom =
      (chainsIso₀ A).hom ≫ (Rep.coinvariantsMk k G).app A := by
  dsimp only [tateCoker0Iso]
  simp only [Iso.trans_hom, cokernel.mapIso_hom]
  rw [π_comp_cokernelIsoOfEq_hom_assoc, cokernel.π_desc_assoc, Category.assoc]
  change (chainsIso₀ A).hom ≫ cokernel.π (d₁₀ A) ≫
      (ModuleCat.cokernelIsoRangeQuotient (d₁₀ A)).hom ≫
      (Submodule.quotEquivOfEq _ _ (range_d₁₀_eq_coinvariantsKer A)).toModuleIso.hom =
    (chainsIso₀ A).hom ≫ (Rep.coinvariantsMk k G).app A
  exact congrArg (fun m => (chainsIso₀ A).hom ≫ m) (piD10_coinv A)

private lemma coinvNormSubtypeCochains :
    (chainsIso₀ A).hom ≫ (Rep.coinvariantsMk k G).app A ≫ normCoinvariantsToInvariants A ≫
        ModuleCat.ofHom A.ρ.invariants.subtype ≫ (cochainsIso₀ A).inv =
      Rep.tateNorm A := by
  rw [normMk_subtype_assoc, ← tateNorm_eq']

lemma tateDescEq :
    cokernel.desc (tateSC1 A).f (tateSC1 A).g (tateSC1 A).zero =
      (tateCoker0Iso A).hom ≫ (normCoinvariantsToInvariants A ≫
        (ModuleCat.ofHom A.ρ.invariants.subtype ≫ (cochainsIso₀ A).inv)) := by
  refine (cancel_epi (cokernel.π (tateSC1 A).f)).1 ?_
  rw [cokernel.π_desc]
  change Rep.tateNorm A =
    cokernel.π (tateSC1 A).f ≫ (tateCoker0Iso A).hom ≫ normCoinvariantsToInvariants A ≫
      ModuleCat.ofHom A.ρ.invariants.subtype ≫ (cochainsIso₀ A).inv
  rw [reassoc_of% tateCoker0Iso_pi]
  dsimp only [tateSC1, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', tateComplex,
    CochainComplex.ConnectData.cochainComplex, CochainComplex.ConnectData.X_negOne]
  rw [Category.assoc]
  exact (coinvNormSubtypeCochains A).symm

/-- Dual to `cokernelTateToNorm0`: the kernel of the abstract norm agrees with the
kernel of the concrete norm `A_G → Aᴳ`. -/
noncomputable def kernelTateToNorm1 :
    kernel (tateH0Norm A) ≅ kernel (normCoinvariantsToInvariants A) :=
  kernelIsIsoComp (groupHomology.H0Iso A).hom
      (normCoinvariantsToInvariants A ≫ (groupCohomology.H0Iso A).inv) ≪≫
    kernelCompMono (normCoinvariantsToInvariants A) (groupCohomology.H0Iso A).inv

attribute [implicit_reducible] kernelTateToNorm1


attribute [local implicit_reducible]
    CochainComplex.ConnectData.cochainComplex
    CochainComplex.ConnectData.X in
-- blueprint.tex foundations:tate-def (Def. 1.11): naturality of the `tateKer0Iso` bridge iso.
/-- **Naturality of `tateKer0Iso`.** The bridge iso `ker d₀₁ ≅ Aᴳ` is natural in
`A`: for `φ : A ⟶ B` the square with the induced `kernel.map` (along the Tate chain
map `tateComplex.map φ` in degrees `0, 1`) and `(invariantsFunctor k G).map φ`
commutes. Proved via `cancel_mono` against the invariants inclusion, reducing to
naturality of `cochainsIso₀` (`cochainsMap_f_0_comp_cochainsIso₀`) and the
compatibility `tateKer0Iso_hom_subtype`. -/
lemma tateKer0Iso_naturality {A B : Rep k G} (φ : A ⟶ B) :
    kernel.map (tateSC0 A).g (tateSC0 B).g ((tateComplex.map φ).f 0)
        ((tateComplex.map φ).f 1) (((tateComplex.map φ).comm 0 1).symm)
        ≫ (tateKer0Iso B).hom
      = (tateKer0Iso A).hom ≫ (Rep.invariantsFunctor k G).map φ := by
  have : Mono (ModuleCat.ofHom B.ρ.invariants.subtype) :=
    (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)
  have hinv : (Rep.invariantsFunctor k G).map φ ≫ ModuleCat.ofHom B.ρ.invariants.subtype
      = ModuleCat.ofHom A.ρ.invariants.subtype ≫ φ.toModuleCatHom := by
    ext x; rfl
  have hstep : (tateComplex.map φ).f 0 ≫ (cochainsIso₀ B).hom
      = (cochainsIso₀ A).hom ≫ φ.toModuleCatHom :=
    cochainsMap_f_0_comp_cochainsIso₀ (MonoidHom.id G) φ
  have hrhs : (tateKer0Iso A).hom ≫ (Rep.invariantsFunctor k G).map φ
        ≫ ModuleCat.ofHom B.ρ.invariants.subtype
      = kernel.ι (tateSC0 A).g ≫ (cochainsIso₀ A).hom ≫ φ.toModuleCatHom := by
    rw [hinv, ← Category.assoc, tateKer0Iso_hom_subtype]
    -- erw: `rw` fails on the `≫` object `(tateSC0 A).X₂` vs `(inhomogeneousCochains A).X 0`
    -- (`ConnectData.X`)
    rw [Category.assoc]
  rw [← cancel_mono (ModuleCat.ofHom B.ρ.invariants.subtype),
    Category.assoc, tateKer0Iso_hom_subtype, ← Category.assoc, kernel.lift_ι,
    Category.assoc]
  -- erw: `rw [hstep]` fails: `kernel.lift_ι` leaves the `≫` objects at `(tateSC0 _).X₂`,
  -- `hstep` is typed at `(tateComplex _).X 0` (`shortComplexFunctor'`, `ConnectData.X`)
  rw [hstep]
  exact hrhs.symm

-- blueprint.tex foundations:tate-def (Def. 1.11): naturality of the `tateAlpha0` bridge epi.
omit [Finite G] in
/-- **Naturality of `tateAlpha0`.** The canonical epi `K.X 0 ↠ A_G` is natural in
`A`: for `φ : A ⟶ B` the square with `(chainsMap (.id G) φ).f 0` and
`(coinvariantsFunctor k G).map φ` commutes. Assembled from naturality of
`chainsIso₀` (`chainsMap_f_0_comp_chainsIso₀`) and of the natural transformation
`Rep.coinvariantsMk`. -/
lemma tateAlpha0_naturality {A B : Rep k G} (φ : A ⟶ B) :
    (chainsMap (MonoidHom.id G) φ).f 0 ≫ tateAlpha0 B
      = tateAlpha0 A ≫ (Rep.coinvariantsFunctor k G).map φ := by
  dsimp only [tateAlpha0]
  rw [chainsMap_f_0_comp_chainsIso₀_assoc, Category.assoc,
    show φ.toModuleCatHom = (forget₂ (Rep k G) (ModuleCat k)).map φ from rfl,
    (Rep.coinvariantsMk k G).naturality φ]

-- blueprint.tex foundations:tate-def (Def. 1.11): the induced short-complex map on `tateSC0`.
/-- The short-complex map `tateSC0 A ⟶ tateSC0 B` induced by `φ : A ⟶ B`, i.e.
`(tateComplex.map φ)` restricted to degrees `-1, 0, 1`. Its components `τ₁, τ₂, τ₃`
are `(tateComplex.map φ).f (-1), .f 0, .f 1` but carry the `ShortComplex` object
types `(tateSC0 _).X₁/X₂/X₃`, avoiding the degree-`(-1)` object defeq that the
`ConnectData`-built `tateComplex` hides. -/
noncomputable abbrev tateSC0Map {A B : Rep k G} (φ : A ⟶ B) : tateSC0 A ⟶ tateSC0 B :=
  (HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ) (-1) 0 1).map
    (tateComplex.map φ)

-- blueprint.tex foundations:tate-def (Def. 1.11): source-square witness for the SC0
-- `cokernel.mapIso` factor.
/-- **Naturality square of the `kernel.lift` presenting `tateSC0`'s homology.** For
`φ : A ⟶ B`, the canonical map `K.X (-1) ⟶ ker d₀₁` (the `f` argument of the
`cokernel.mapIso` factor of `tateCohomologyIsoNormQuotient`) commutes with the
Tate chain map `(tateSC0Map φ).τ₁` on the source and the induced `kernel.map` on
the target. Proved by `cancel_mono` against `kernel.ι`, reducing to the
short-complex commutation `(tateSC0Map φ).comm₁₂`. -/
lemma kernelLift_tateSC0_naturality {A B : Rep k G} (φ : A ⟶ B) :
    kernel.lift (tateSC0 A).g (tateSC0 A).f (tateSC0 A).zero ≫
        kernel.map (tateSC0 A).g (tateSC0 B).g ((tateComplex.map φ).f 0)
          ((tateComplex.map φ).f 1) (((tateComplex.map φ).comm 0 1).symm)
      = (tateSC0Map φ).τ₁ ≫
        kernel.lift (tateSC0 B).g (tateSC0 B).f (tateSC0 B).zero := by
  refine (cancel_mono (kernel.ι (tateSC0 B).g)).1 ?_
  simp only [Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc]
  rw [(tateSC0Map φ).comm₁₂]
  rfl

-- blueprint.tex foundations:tate-def (Def. 1.11): target-square witness for the SC0
-- cokernel factors.
/-- **Naturality square of `tateAlpha0 ≫ N`.** For `φ : A ⟶ B`, the composite
`K.X 0 ↠ A_G → Aᴳ` (`tateAlpha0 A ≫ normCoinvariantsToInvariants A`) commutes
with `(chainsMap (.id G) φ).f 0` on the source and `(invariantsFunctor k G).map φ`
on the target. Assembled from `tateAlpha0_naturality` and
`normCoinvariantsToInvariants_naturality`. -/
lemma tateAlpha0Norm_naturality {A B : Rep k G} (φ : A ⟶ B) :
    (tateAlpha0 A ≫ normCoinvariantsToInvariants A) ≫ (Rep.invariantsFunctor k G).map φ
      = (chainsMap (MonoidHom.id G) φ).f 0 ≫
        (tateAlpha0 B ≫ normCoinvariantsToInvariants B) := by
  rw [Category.assoc, ← normCoinvariantsToInvariants_naturality φ,
    ← Category.assoc, ← tateAlpha0_naturality φ, Category.assoc]

-- blueprint.tex foundations:tate-def (Def. 1.11): naturality of the SC0 `cokernel.mapIso`
-- factor (factor 3) of `tateCohomologyIsoNormQuotient`.
-- Same `[local implicit_reducible]` seam as `tateW0` (§G5): the SC0 defeq crosses
-- `shortComplexFunctor'` (now `implicit_reducible` globally upstream — no local set needed) +
-- `ConnectData` dispatch. Floor: reducible + seam.
attribute [local implicit_reducible]
    CochainComplex.ConnectData.cochainComplex
    CochainComplex.ConnectData.X in
/-- **Naturality of the `cokernel.mapIso` factor.** The iso
`cokernel (kernel.lift (tateSC0).g (tateSC0).f _) ≅ cokernel (tateAlpha0 ≫ N)`
built from `tateKer0Iso`/`tateW0` intertwines the `cokernel.map` induced by the
Tate chain map (`kernelLift_tateSC0_naturality`) with the one induced by
`tateAlpha0Norm_naturality`. Reduces by `cancel_epi` on `cokernel.π` to
`tateKer0Iso_naturality`. -/
lemma cokernelMapIso_tateSC0_naturality {A B : Rep k G} (φ : A ⟶ B) :
    cokernel.map
        (kernel.lift (tateSC0 A).g (tateSC0 A).f (tateSC0 A).zero)
        (kernel.lift (tateSC0 B).g (tateSC0 B).f (tateSC0 B).zero)
        (tateSC0Map φ).τ₁
        (kernel.map (tateSC0 A).g (tateSC0 B).g ((tateComplex.map φ).f 0)
          ((tateComplex.map φ).f 1) (((tateComplex.map φ).comm 0 1).symm))
        (kernelLift_tateSC0_naturality φ)
      ≫ (cokernel.mapIso _ (tateAlpha0 B ≫ normCoinvariantsToInvariants B) (Iso.refl _)
          (tateKer0Iso B) (tateW0 B)).hom
    = (cokernel.mapIso _ (tateAlpha0 A ≫ normCoinvariantsToInvariants A) (Iso.refl _)
        (tateKer0Iso A) (tateW0 A)).hom
      ≫ cokernel.map (tateAlpha0 A ≫ normCoinvariantsToInvariants A)
          (tateAlpha0 B ≫ normCoinvariantsToInvariants B)
          ((chainsMap (MonoidHom.id G) φ).f 0)
          ((Rep.invariantsFunctor k G).map φ)
          (tateAlpha0Norm_naturality φ) := by
  refine (cancel_epi (cokernel.π
    (kernel.lift (tateSC0 A).g (tateSC0 A).f (tateSC0 A).zero))).1 ?_
  simp only [cokernel.mapIso_hom, Category.assoc, cokernel.π_desc, cokernel.π_desc_assoc,
    Iso.refl_hom]
  rw [reassoc_of% (tateKer0Iso_naturality φ)]

-- blueprint.tex foundations:tate-def (Def. 1.11): naturality of the `cokernelEpiComp`
-- factor (factor 4) of `tateCohomologyIsoNormQuotient`.
/-- **Naturality of the `cokernelEpiComp` factor.** The iso
`cokernel (tateAlpha0 ≫ N) ≅ cokernel N` (`cokernelEpiComp (tateAlpha0) (N)`)
intertwines the `cokernel.map` induced by `tateAlpha0Norm_naturality` with the one
induced by `normCoinvariantsToInvariants_naturality`. Reduces by `cancel_epi` on
`cokernel.π` to `cokernel.π_desc`. -/
lemma cokernelEpiComp_tateAlpha0_naturality {A B : Rep k G} (φ : A ⟶ B) :
    cokernel.map (tateAlpha0 A ≫ normCoinvariantsToInvariants A)
        (tateAlpha0 B ≫ normCoinvariantsToInvariants B)
        ((chainsMap (MonoidHom.id G) φ).f 0)
        ((Rep.invariantsFunctor k G).map φ)
        (tateAlpha0Norm_naturality φ)
      ≫ (cokernelEpiComp (tateAlpha0 B) (normCoinvariantsToInvariants B)).hom
    = (cokernelEpiComp (tateAlpha0 A) (normCoinvariantsToInvariants A)).hom
      ≫ cokernel.map (normCoinvariantsToInvariants A) (normCoinvariantsToInvariants B)
          ((Rep.coinvariantsFunctor k G).map φ)
          ((Rep.invariantsFunctor k G).map φ)
          (normCoinvariantsToInvariants_naturality φ).symm := by
  refine (cancel_epi (cokernel.π
    (tateAlpha0 A ≫ normCoinvariantsToInvariants A))).1 ?_
  simp only [cokernelEpiComp_hom, Category.assoc, cokernel.π_desc, cokernel.π_desc_assoc]

end LowDegreeCore

section FrontFactorNaturality

/-!
### Naturality of the homological front factors of `tateCohomologyIsoNormQuotient`

The first two factors of `tateCohomologyIsoNormQuotient` are the *generic*
Mathlib homology identifications `HomologicalComplex.homologyIsoSc'` and
`ShortComplex.homologyIsoCokernelLift`; both are natural in the (short) complex.
We record that naturality abstractly (so it is reusable) and then package the
combined front-factor square for the Tate complex, as needed to prove
naturality of `tateH0ToTateZero` (see `foundations-16-1-4-1-4`).
-/

open CategoryTheory Limits

-- Naturality of `HomologicalComplex.homologyIsoSc'` is provided by the shared
-- helper `HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom` (single
-- source of truth, general `CategoryWithHomology` form).
open HomologicalComplex (homologyMap_comp_homologyIsoSc'_hom)

-- Naturality of `ShortComplex.homologyIsoCokernelLift` in the short complex.
-- A morphism `ψ : S ⟶ S'` induces the cokernel map on the `cokernel (kernel.lift g f)`
-- presentations of homology, obtained from a `LeftHomologyMapData` on the
-- canonical kernel/cokernel left-homology data.
lemma homologyMap_comp_homologyIsoCokernelLift_hom
    {C : Type*} [Category C] [Abelian C] {S S' : ShortComplex C}
    (ψ : S ⟶ S')
    (hcomm : kernel.lift S.g S.f S.zero ≫ kernel.map S.g S'.g ψ.τ₂ ψ.τ₃ ψ.comm₂₃.symm
        = ψ.τ₁ ≫ kernel.lift S'.g S'.f S'.zero) :
    ShortComplex.homologyMap ψ ≫ S'.homologyIsoCokernelLift.hom
      = S.homologyIsoCokernelLift.hom ≫
        cokernel.map (kernel.lift S.g S.f S.zero) (kernel.lift S'.g S'.f S'.zero)
          ψ.τ₁ (kernel.map S.g S'.g ψ.τ₂ ψ.τ₃ ψ.comm₂₃.symm) hcomm := by
  let γ : ShortComplex.LeftHomologyMapData ψ
      (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel S)
      (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel S') :=
    { φK := kernel.map S.g S'.g ψ.τ₂ ψ.τ₃ ψ.comm₂₃.symm
      φH := cokernel.map _ _ ψ.τ₁ _ hcomm
      commi := kernel.lift_ι _ _ _
      commf' := hcomm
      commπ := cokernel.π_desc _ _ _ }
  -- `homologyIsoCokernelLift = (ofHasKernelOfHasCokernel _).homologyIso` (defeq).
  exact γ.homologyMap_comm

-- The combined front-factor square for the Tate complex in degree `0`:
-- `homologyMap (tateComplex.map φ) 0` conjugated through the two generic
-- factors `homologyIsoSc'` and `homologyIsoCokernelLift` is the induced
-- `cokernel.map` on the degree-0 short complex `tateSC0`.
-- blueprint.tex foundations:tate-def (Def. 1.11): naturality of the front
-- factors of `Ĥ⁰(G, A) ≅ Aᴳ / N_G A`.
lemma tateFrontFactors_naturality {A B : Rep k G} (φ : A ⟶ B)
    (hcomm : kernel.lift (tateSC0 A).g (tateSC0 A).f (tateSC0 A).zero ≫
          kernel.map (tateSC0 A).g (tateSC0 B).g
            ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) _ (-1) 0 1).map
              (tateComplex.map φ)).τ₂
            ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) _ (-1) 0 1).map
              (tateComplex.map φ)).τ₃
            ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) _ (-1) 0 1).map
              (tateComplex.map φ)).comm₂₃.symm
        = ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) _ (-1) 0 1).map
              (tateComplex.map φ)).τ₁ ≫
          kernel.lift (tateSC0 B).g (tateSC0 B).f (tateSC0 B).zero) :
    HomologicalComplex.homologyMap (tateComplex.map φ) 0 ≫
        ((tateComplex B).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).hom ≫
          (tateSC0 B).homologyIsoCokernelLift.hom
      = ((tateComplex A).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).hom ≫
          (tateSC0 A).homologyIsoCokernelLift.hom ≫
          cokernel.map (kernel.lift (tateSC0 A).g (tateSC0 A).f (tateSC0 A).zero)
            (kernel.lift (tateSC0 B).g (tateSC0 B).f (tateSC0 B).zero)
            ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) _ (-1) 0 1).map
              (tateComplex.map φ)).τ₁
            (kernel.map (tateSC0 A).g (tateSC0 B).g
              ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) _ (-1) 0 1).map
                (tateComplex.map φ)).τ₂
              ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) _ (-1) 0 1).map
                (tateComplex.map φ)).τ₃
              ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) _ (-1) 0 1).map
                (tateComplex.map φ)).comm₂₃.symm)
            hcomm := by
  rw [reassoc_of%
    (homologyMap_comp_homologyIsoSc'_hom (tateComplex.map φ) (-1) 0 1 (by simp) (by simp)),
    homologyMap_comp_homologyIsoCokernelLift_hom
      ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) _ (-1) 0 1).map (tateComplex.map φ))
      hcomm]

end FrontFactorNaturality
-- blueprint.tex foundations:tate-def (Def. 1.11): compatibility of `cokernelTateToNorm0`
-- with the cokernel projections.
/-- The cokernel projection along the abstract norm `tateH0Norm` composed with the
identification `cokernelTateToNorm0` factors through the concrete-norm cokernel
projection via `groupCohomology.H0Iso`: `π ≫ (cokernelTateToNorm0 A).hom =
(H0Iso A).hom ≫ π`. Both sides of `cokernelTateToNorm0` are built from
`cokernel.desc`/`cokernel.map`, so this reduces to `cokernel.π_desc`. -/
@[reassoc]
lemma π_comp_cokernelTateToNorm0_hom (A : Rep k G) :
    cokernel.π (tateH0Norm A) ≫ (cokernelTateToNorm0 A).hom =
      (groupCohomology.H0Iso A).hom ≫ cokernel.π (normCoinvariantsToInvariants A) := by
  dsimp only [cokernelTateToNorm0, tateH0Norm]
  simp only [Iso.trans_hom, cokernel.mapIso_hom, cokernelEpiComp_hom, Iso.refl_hom,
    cokernel.π_desc, cokernel.π_desc_assoc]

-- blueprint.tex foundations:tate-def (Def. 1.11): naturality of `cokernelTateToNorm0`.
/-- **Naturality of `cokernelTateToNorm0`.** For `φ : A ⟶ B`, the identification
`cokernelTateToNorm0` between `cokernel (tateH0Norm)` and
`cokernel (normCoinvariantsToInvariants)` intertwines the `cokernel.map` induced
by the abstract norm naturality square (`tateH0Norm_naturality`) with the one
induced by the concrete norm naturality square
(`normCoinvariantsToInvariants_naturality`). This is the final factor
`(cokernelTateToNorm0 A).symm` of `tateCohomologyIsoNormQuotient`. -/
lemma cokernelTateToNorm0_naturality {A B : Rep k G} (φ : A ⟶ B) :
    cokernel.map (tateH0Norm A) (tateH0Norm B)
        (groupHomology.map (MonoidHom.id G) φ 0)
        (groupCohomology.map (MonoidHom.id G) φ 0) (tateH0Norm_naturality φ).symm
      ≫ (cokernelTateToNorm0 B).hom
    = (cokernelTateToNorm0 A).hom ≫
      cokernel.map (normCoinvariantsToInvariants A) (normCoinvariantsToInvariants B)
        ((Rep.coinvariantsFunctor k G).map φ) ((Rep.invariantsFunctor k G).map φ)
        (normCoinvariantsToInvariants_naturality φ).symm := by
  refine (cancel_epi (cokernel.π (tateH0Norm A))).1 ?_
  simp only [cokernel.π_desc, cokernel.π_desc_assoc, π_comp_cokernelTateToNorm0_hom,
    π_comp_cokernelTateToNorm0_hom_assoc,
    groupCohomology.map_id_comp_H0Iso_hom_assoc, Category.assoc]

-- blueprint.tex foundations:tate-def (Def. 1.11): `Ĥ⁰(G, A) ≅ Aᴳ / N_G A`.
/-- **Degree-0 Tate identification.** `Ĥ⁰(G, A) ≅ Aᴳ / N_G A`, realised as the
cokernel of the norm map `N_G : H₀(G, A) → H⁰(G, A)` (whose image in `Aᴳ` is
exactly `N_G A`). -/
noncomputable def tateCohomologyIsoNormQuotient (A : Rep k G) :
    tateCohomology A 0 ≅ cokernel (tateH0Norm A) :=
  (tateComplex A).homologyIsoSc' (-1) 0 1 (by simp) (by simp) ≪≫
    (tateSC0 A).homologyIsoCokernelLift ≪≫
    cokernel.mapIso _ (tateAlpha0 A ≫ normCoinvariantsToInvariants A) (Iso.refl _)
      (tateKer0Iso A) (tateW0 A) ≪≫
    cokernelEpiComp (tateAlpha0 A) (normCoinvariantsToInvariants A) ≪≫
    (cokernelTateToNorm0 A).symm

attribute [implicit_reducible] tateCohomologyIsoNormQuotient


-- blueprint.tex foundations:tate-def (Def. 1.11): `Ĥ⁻¹(G, A) ≅ ₙA / I_G A`.
/-- **Degree-(-1) Tate identification.** `Ĥ⁻¹(G, A) ≅ ₙA / I_G A`, realised as
the kernel of the norm map `N_G : H₀(G, A) → H⁰(G, A)`: an element `[a] ∈ A_G`
maps to `N_G a`, which vanishes iff `a ∈ ₙA = ker N_G`, and `I_G A ⊆ ker N_G`, so
the kernel is `ₙA / I_G A`. -/
noncomputable def tateCohomologyNegOneIso (A : Rep k G) :
    tateCohomology A (-1) ≅ kernel (tateH0Norm A) :=
  haveI : Mono (ModuleCat.ofHom A.ρ.invariants.subtype) :=
    (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)
  (tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
    (tateSC1 A).homologyIsoKernelDesc ≪≫
    kernelIsoOfEq (tateDescEq A) ≪≫
    kernelIsIsoComp (tateCoker0Iso A).hom (normCoinvariantsToInvariants A ≫
      (ModuleCat.ofHom A.ρ.invariants.subtype ≫ (cochainsIso₀ A).inv)) ≪≫
    kernelCompMono (normCoinvariantsToInvariants A)
      (ModuleCat.ofHom A.ρ.invariants.subtype ≫ (cochainsIso₀ A).inv) ≪≫
    (kernelTateToNorm1 A).symm

attribute [implicit_reducible] tateCohomologyNegOneIso


/-- **Degree-(-1) Tate identification, concrete kernel form.** `Ĥ⁻¹(G, A)` is
isomorphic to the (linear-map) kernel of the concrete norm
`N_G : A_G → Aᴳ` (`normCoinvariantsToInvariants A`), i.e. `ₙA / I_G A`, packaged as
the `ModuleCat` object on `LinearMap.ker (normCoinvariantsToInvariants A).hom`.
This peels off the `H₀ ≅ A_G`/`H⁰ ≅ Aᴳ` bookkeeping of `tateH0Norm`, exposing the
kernel of the concrete norm for cardinality computations (the cyclic Herbrand
bridge). -/
@[implicit_reducible]
noncomputable def tateCohomologyNegOneIsoKerNorm (A : Rep k G) :
    tateCohomology A (-1) ≅
      ModuleCat.of k (LinearMap.ker (normCoinvariantsToInvariants A).hom) :=
  tateCohomologyNegOneIso A ≪≫
    kernelIsIsoComp (groupHomology.H0Iso A).hom
      (normCoinvariantsToInvariants A ≫ (groupCohomology.H0Iso A).inv) ≪≫
    kernelCompMono (normCoinvariantsToInvariants A) (groupCohomology.H0Iso A).inv ≪≫
    ModuleCat.kernelIsoKer (normCoinvariantsToInvariants A)

/-- **Concrete `#Ĥ⁻¹` as an additive Herbrand index.** For additive endomorphisms
`N, D` of `A` that realise the norm `∑_g ρ g` (via `hN`) and the augmentation
submodule `I_G A = Coinvariants.ker` as `im D` (via `hD`), the order of
`ker (N_G : A_G → Aᴳ)` equals the order of `ker N / im D`.  This is the first
isomorphism theorem applied to the surjection `ker N ↠ ker N_G`, `x ↦ [x]`, whose
kernel is `im D ∩ ker N`.  Stated with the additive `N, D` supplied by the caller
so the `Rep ℤ` module diamond never intervenes; the cyclic Herbrand bridge
specialises it with `N = normEnd`, `D = dEnd σ`. -/
theorem natCard_ker_normCoinvariants_eq (A : Rep k G) (N D : A.V →+ A.V)
    (hN : ∀ y : A.V, N y = A.ρ.norm y)
    (hD : ∀ y : A.V, y ∈ D.range ↔ y ∈ Representation.Coinvariants.ker A.ρ) :
    Nat.card (LinearMap.ker (normCoinvariantsToInvariants A).hom)
      = Nat.card (N.ker ⧸ (D.range.addSubgroupOf N.ker)) := by
  classical
  set nrm := (normCoinvariantsToInvariants A).hom with hnrm
  have hval : ∀ y : A.V,
      ((nrm (Representation.Coinvariants.mk A.ρ y)).1 : A.V) = A.ρ.norm y := fun _ => rfl
  have hmem : ∀ x : N.ker,
      Representation.Coinvariants.mk A.ρ (x : A.V) ∈ LinearMap.ker nrm := by
    intro x
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [hval, ZeroMemClass.coe_zero, ← hN]
    exact AddMonoidHom.mem_ker.1 x.2
  let φ : N.ker →+ LinearMap.ker nrm :=
    { toFun := fun x => ⟨Representation.Coinvariants.mk A.ρ (x : A.V), hmem x⟩
      map_zero' := Subtype.ext (map_zero (Representation.Coinvariants.mk A.ρ))
      map_add' := fun x y => Subtype.ext (map_add (Representation.Coinvariants.mk A.ρ) _ _) }
  have hsurj : Function.Surjective φ := by
    rintro ⟨c, hc⟩
    obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective A.ρ c
    have hy : N y = 0 := by
      have hz : ((nrm (Representation.Coinvariants.mk A.ρ y)).1 : A.V) = 0 := by
        rw [(LinearMap.mem_ker).1 hc]; rfl
      rw [hval] at hz; rw [hN]; exact hz
    exact ⟨⟨y, AddMonoidHom.mem_ker.2 hy⟩, by apply Subtype.ext; rfl⟩
  have hker : φ.ker = D.range.addSubgroupOf N.ker := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    constructor
    · intro hx
      have hmk : Representation.Coinvariants.mk A.ρ (x : A.V) = 0 := Subtype.ext_iff.1 hx
      exact (hD _).2 ((Representation.Coinvariants.mk_eq_zero A.ρ).1 hmk)
    · intro hx
      exact Subtype.ext ((Representation.Coinvariants.mk_eq_zero A.ρ).2 ((hD _).1 hx))
  rw [← hker]
  exact (Nat.card_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv).symm

/-- The map `Ĥ⁻¹(G, A) → H₀(G, A)` of the tying exact sequence: the degree-(-1)
identification followed by the kernel inclusion. -/
noncomputable def tateNegOneToH0 (A : Rep k G) :
    tateCohomology A (-1) ⟶ groupHomology.H0 A :=
  (tateCohomologyNegOneIso A).hom ≫ kernel.ι (tateH0Norm A)

attribute [implicit_reducible] tateNegOneToH0


attribute [local implicit_reducible] CategoryTheory.ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel CategoryTheory.ShortComplex.homologyIsoKernelDesc CategoryTheory.ShortComplex.rightHomologyIsoKernelDesc in
/-- Generic homological fact: the composite
`homology → kernel(cokernel.desc S.f S.g S.zero) → cokernel S.f`, precomposed with
the homology projection `homologyπ`, is the tautological cycle-to-cokernel map
`iCycles ≫ cokernel.π S.f`. Used to unwind `homologyIsoKernelDesc` on an explicit
cycle class. -/
private lemma homologyπ_homologyIsoKernelDesc_hom_ι {C : Type*} [Category C]
    [Limits.HasZeroMorphisms C] (S : ShortComplex C) [S.HasHomology]
    [HasCokernel S.f] [HasKernel (cokernel.desc S.f S.g S.zero)] :
    S.homologyπ ≫ S.homologyIsoKernelDesc.hom ≫
        kernel.ι (cokernel.desc S.f S.g S.zero)
      = S.iCycles ≫ cokernel.π S.f := by
  set h := ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel S with hh
  have e1 : S.rightHomologyIsoKernelDesc.hom ≫ h.ι
      = S.rightHomologyι ≫ h.opcyclesIso.hom :=
    h.rightHomologyIso_hom_comp_ι
  have e2 : S.rightHomologyIso.inv ≫ S.rightHomologyι = S.homologyι := by
    rw [← S.rightHomologyIso_hom_comp_homologyι, Iso.inv_hom_id_assoc]
  have e3 : S.homologyIsoKernelDesc.hom ≫ h.ι
      = S.homologyι ≫ h.opcyclesIso.hom := by
    unfold ShortComplex.homologyIsoKernelDesc
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, e1, reassoc_of% e2]
  -- Work entirely in `h.Q` (defeq to `cokernel S.f`) to avoid type-ascription churn.
  have E : S.homologyπ ≫ S.homologyIsoKernelDesc.hom ≫ h.ι = S.iCycles ≫ h.p := by
    rw [e3, S.homology_π_ι_assoc, h.pOpcycles_comp_opcyclesIso_hom]
  exact E

set_option backward.isDefEq.respectTransparency false in
/-- For a short complex of modules, `moduleCatHomologyIso.inv` sends the quotient
class of a kernel element `x` to the homology-projection of the corresponding
abstract cycle. -/
private lemma moduleCatHomologyIso_inv_mk (S : ShortComplex (ModuleCat k)) [S.HasHomology]
    (x : LinearMap.ker S.g.hom) :
    S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk x)
      = S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom x) :=
  -- Mathlib v4.36 (leanprover-community/mathlib4#45589) spells the elementwise
  -- `moduleCatCyclesIso_inv_π` via `ConcreteCategory.hom`, so the former terminal `rw … ; rfl`
  -- no longer keys against the goal's `ModuleCat.Hom.hom`; the goal is that lemma flipped.
  (ShortComplex.moduleCatCyclesIso_inv_π_apply S x).symm

attribute [local implicit_reducible] HomologicalComplex.homologyFunctor tateComplexFunctor tateCohomologyFunctor CochainComplex.ConnectData.cochainComplex CochainComplex.ConnectData.X in
-- blueprint.tex foundations:tate-def (Def. 1.11): the degree-(-1) tying map factored.
/-- **`tateNegOneToH0` factored through the front homology identifications.** Peels
`tateCohomologyNegOneIso` down to the leading `homologyIsoSc'`,
`homologyIsoKernelDesc`, and the descended kernel inclusion into `coker (tateSC1).f`,
followed by the bridge `tateCoker0Iso` and `H0Iso.inv`. Used as the `hmor2` step of
`tateNegOneToH0_moduleCatHomologyClass`. -/
private lemma tateNegOneToH0_eq (A : Rep k G) :
    tateNegOneToH0 A
      = ((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).hom ≫
          (tateSC1 A).homologyIsoKernelDesc.hom ≫
          kernel.ι (cokernel.desc (tateSC1 A).f (tateSC1 A).g (tateSC1 A).zero) ≫
          (tateCoker0Iso A).hom ≫ (groupHomology.H0Iso A).inv := by
  have hmono1 : Mono (ModuleCat.ofHom A.ρ.invariants.subtype) :=
    (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)
  have hmono2 : Mono (ModuleCat.ofHom A.ρ.invariants.subtype ≫ (cochainsIso₀ A).inv) :=
    mono_comp _ _
  have hk5 : (kernelTateToNorm1 A).symm.hom ≫ kernel.ι (tateH0Norm A)
      = kernel.ι (normCoinvariantsToInvariants A) ≫ (groupHomology.H0Iso A).inv := by
    simp only [kernelTateToNorm1, Iso.trans_symm, Iso.symm_hom, Iso.trans_hom,
      kernelIsIsoComp_inv, kernelCompMono_inv, Category.assoc, tateH0Norm, kernel.lift_ι,
      kernel.lift_ι_assoc, IsIso.Iso.inv_hom]
  have hk4 : (kernelCompMono (normCoinvariantsToInvariants A)
          (ModuleCat.ofHom A.ρ.invariants.subtype ≫ (cochainsIso₀ A).inv)).hom
        ≫ kernel.ι (normCoinvariantsToInvariants A)
      = kernel.ι (normCoinvariantsToInvariants A ≫
          ModuleCat.ofHom A.ρ.invariants.subtype ≫ (cochainsIso₀ A).inv) := by
    simp only [kernelCompMono_hom, kernel.lift_ι]
  have hk3 : (kernelIsIsoComp (tateCoker0Iso A).hom (normCoinvariantsToInvariants A ≫
          ModuleCat.ofHom A.ρ.invariants.subtype ≫ (cochainsIso₀ A).inv)).hom
        ≫ kernel.ι (normCoinvariantsToInvariants A ≫
          ModuleCat.ofHom A.ρ.invariants.subtype ≫ (cochainsIso₀ A).inv)
      = kernel.ι ((tateCoker0Iso A).hom ≫ normCoinvariantsToInvariants A ≫
          ModuleCat.ofHom A.ρ.invariants.subtype ≫ (cochainsIso₀ A).inv)
          ≫ (tateCoker0Iso A).hom := by
    simp only [kernelIsIsoComp_hom, kernel.lift_ι]
  have hk2 : (kernelIsoOfEq (tateDescEq A)).hom
        ≫ kernel.ι ((tateCoker0Iso A).hom ≫ normCoinvariantsToInvariants A ≫
          ModuleCat.ofHom A.ρ.invariants.subtype ≫ (cochainsIso₀ A).inv)
      = kernel.ι (cokernel.desc (tateSC1 A).f (tateSC1 A).g (tateSC1 A).zero) := by
    rw [kernelIsoOfEq_hom_comp_ι]
  unfold tateNegOneToH0 tateCohomologyNegOneIso
  simp only [Iso.trans_hom, Category.assoc]
  rw [hk5, reassoc_of% hk4]
  -- erw: `rw` fails on the implicit kernel object `(tateSC1 A).X₃` vs
  -- `(inhomogeneousCochains A).X 0` (`ConnectData.X`); plain `rw [kernelIsIsoComp_hom, …]` too
  rw [reassoc_of% hk3, reassoc_of% hk2]

attribute [local implicit_reducible] HomologicalComplex.homologyFunctor tateComplexFunctor tateCohomologyFunctor CochainComplex.ConnectData.cochainComplex CochainComplex.ConnectData.X in
-- blueprint.tex foundations:tate-def (Def. 1.11): value of the tying map on the
-- `Ĥ⁻¹`-class of a norm-kernel cycle.
/-- **`tateNegOneToH0` on a norm-kernel cycle class.** For `a : A.V` with
`N_G a = 0` (`Representation.norm A.ρ a = 0`), the element `a` is a cycle of the
degree-`(-1)` short complex `(tateComplex A).sc' (-2) (-1) 0` of the Tate complex
(whose `g` is `Rep.tateNorm A`), and its homology class, transported into
`Ĥ⁻¹(G,A) = tateCohomology A (-1)` by `homologyIsoSc'`, is sent by the tying map
`tateNegOneToH0 A : Ĥ⁻¹ → H₀` to the `H₀`-class `[a]` (`H0Iso.inv` of the
coinvariants class of `a`).

The homology class is packaged concretely via `ShortComplex.moduleCatHomologyIso`
as the quotient class of the kernel element `⟨(chainsIso₀ A).inv a, _⟩` (the cycle
condition `(chainsIso₀ A).inv a ∈ ker (tateComplex A).sc'.g` follows from
`N_G a = 0`), so that the downstream diagram chase `profinite-cup-1-1-2-1-1-1` can
transport it across `tateComplexScNegOneIso` / `normShortComplex.moduleCatHomologyIso`. -/
lemma tateNegOneToH0_moduleCatHomologyClass (A : Rep k G) (a : A.V)
    (ha : Representation.norm A.ρ a = 0) :
    (tateNegOneToH0 A).hom
        (((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv.hom
          (((tateComplex A).sc' (-2) (-1) 0).moduleCatHomologyIso.inv.hom
            (Submodule.Quotient.mk
              ⟨(chainsIso₀ A).inv.hom a, by
                have h : (Rep.tateNorm A).hom ((chainsIso₀ A).inv.hom a) = 0 := by
                  rw [tateNorm_eq', ModuleCat.hom_comp, ModuleCat.hom_comp,
                    ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.comp_apply,
                    ModuleCat.hom_inv_apply, ha, map_zero]
                exact LinearMap.mem_ker.mpr h⟩)))
      = (groupHomology.H0Iso A).inv.hom (((Rep.coinvariantsMk k G).app A).hom a) := by
  set hs := (tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp) with hhs
  -- `tateNegOneToH0` factored through the leading `homologyIsoSc'` and the descended kernel.
  have hmor2 : tateNegOneToH0 A
        = hs.hom ≫ (tateSC1 A).homologyIsoKernelDesc.hom ≫
            kernel.ι (cokernel.desc (tateSC1 A).f (tateSC1 A).g (tateSC1 A).zero) ≫
            (tateCoker0Iso A).hom ≫ (groupHomology.H0Iso A).inv :=
    tateNegOneToH0_eq A
  -- Precompose with `homologyπ` and apply the generic homological fact.
  have hfull :
      (tateSC1 A).homologyπ ≫ hs.inv ≫ tateNegOneToH0 A
        = (tateSC1 A).iCycles ≫ cokernel.π (tateSC1 A).f ≫ (tateCoker0Iso A).hom ≫
            (groupHomology.H0Iso A).inv := by
    rw [hmor2, Iso.inv_hom_id_assoc,
      reassoc_of% (homologyπ_homologyIsoKernelDesc_hom_ι (tateSC1 A))]
  -- Applied version of `hfull` on an arbitrary cycle.
  have happ : ∀ z : (tateSC1 A).cycles,
      (tateNegOneToH0 A).hom (hs.inv.hom ((tateSC1 A).homologyπ.hom z))
        = (groupHomology.H0Iso A).inv.hom ((tateCoker0Iso A).hom.hom
            ((cokernel.π (tateSC1 A).f).hom ((tateSC1 A).iCycles.hom z))) := by
    intro z
    have h := congrArg (fun m => m.hom z) hfull
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  -- Value of `chainsIso₀.inv ≫ cokernel.π ≫ tateCoker0Iso.hom` is the coinvariants projection.
  have hval0 : (chainsIso₀ A).inv ≫ cokernel.π (tateSC1 A).f ≫ (tateCoker0Iso A).hom
      = (Rep.coinvariantsMk k G).app A := by
    -- erw: `rw` fails on the source object `(tateSC1 A).X₂` vs `(inhomogeneousChains A).X 0`
    -- (`ConnectData.X`)
    rw [tateCoker0Iso_pi]
    rw [Iso.inv_hom_id_assoc]
  -- Rewrite the input class, apply `happ`, reduce the cycle, and evaluate (up to defeq).
  -- Mathlib v4.36 (leanprover-community/mathlib4#45589) spells `moduleCatCyclesIso_inv_iCycles`
  -- elementwise via `ConcreteCategory.hom`, so a direct `rw` misses the goal's `ModuleCat.Hom.hom`;
  -- apply it through a goal-spelled ∀-`have` that `rw` keys against and instantiates by matching.
  rw [moduleCatHomologyIso_inv_mk, happ]
  have hcyc : ∀ (x : LinearMap.ker (tateSC1 A).g.hom),
      (tateSC1 A).iCycles.hom ((tateSC1 A).moduleCatCyclesIso.inv.hom x) = (x : (tateSC1 A).X₂) :=
    fun x => ShortComplex.moduleCatCyclesIso_inv_iCycles_apply (tateSC1 A) x
  rw [hcyc]
  exact congrArg (groupHomology.H0Iso A).inv.hom (congrArg (fun m => m.hom a) hval0)

/-- **Naturality of `ShortComplex.homologyIsoKernelDesc` in the short complex.** The
kernel-side (right-homology) analogue of `homologyMap_comp_homologyIsoCokernelLift_hom`:
a morphism `ψ : S ⟶ S'` induces the `kernel.map` on the
`kernel (cokernel.desc S.f S.g _)` presentations of homology, obtained from a
`RightHomologyMapData` on the canonical cokernel/kernel right-homology data. -/
lemma homologyMap_comp_homologyIsoKernelDesc_hom
    {C : Type*} [Category C] [Abelian C] {S S' : ShortComplex C}
    (ψ : S ⟶ S')
    (hcomm : cokernel.desc S.f S.g S.zero ≫ ψ.τ₃
        = cokernel.map S.f S'.f ψ.τ₁ ψ.τ₂ ψ.comm₁₂.symm ≫ cokernel.desc S'.f S'.g S'.zero) :
    ShortComplex.homologyMap ψ ≫ S'.homologyIsoKernelDesc.hom
      = S.homologyIsoKernelDesc.hom ≫
        kernel.map (cokernel.desc S.f S.g S.zero) (cokernel.desc S'.f S'.g S'.zero)
          (cokernel.map S.f S'.f ψ.τ₁ ψ.τ₂ ψ.comm₁₂.symm) ψ.τ₃ hcomm := by
  let γ : ShortComplex.RightHomologyMapData ψ
      (ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel S)
      (ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel S') :=
    { φQ := cokernel.map S.f S'.f ψ.τ₁ ψ.τ₂ ψ.comm₁₂.symm
      φH := kernel.map (cokernel.desc S.f S.g S.zero) (cokernel.desc S'.f S'.g S'.zero)
              (cokernel.map S.f S'.f ψ.τ₁ ψ.τ₂ ψ.comm₁₂.symm) ψ.τ₃ hcomm
      commp := cokernel.π_desc _ _ _
      commg' := hcomm.symm
      commι := kernel.lift_ι _ _ _ }
  -- `homologyIsoKernelDesc = (ofHasCokernelOfHasKernel _).homologyIso` (defeq).
  exact γ.homologyMap_comm

attribute [local implicit_reducible]
    CochainComplex.ConnectData.cochainComplex
    CochainComplex.ConnectData.X in
-- blueprint.tex foundations:tate-def (Def. 1.11): naturality of the `tateCoker0Iso` bridge iso.
/-- **Naturality of `tateCoker0Iso`.** The bridge iso `coker d₁₀ ≅ A_G` is natural
in `A`: for `φ : A ⟶ B` the square with the `cokernel.map` induced by the
degree-`(-2,-1)` Tate chain map and `(coinvariantsFunctor k G).map φ` commutes.
Reduces by `cancel_epi` on `cokernel.π (tateSC1 A).f` to
`tateCoker0Iso_pi`, `chainsMap_f_0_comp_chainsIso₀`, and naturality of
`Rep.coinvariantsMk`. -/
lemma tateCoker0Iso_naturality {A B : Rep k G} (φ : A ⟶ B) :
    cokernel.map
        ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ) (-2) (-1) 0).obj
          (tateComplex A)).f
        ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ) (-2) (-1) 0).obj
          (tateComplex B)).f
        ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ) (-2) (-1) 0).map
          (tateComplex.map φ)).τ₁
        ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ) (-2) (-1) 0).map
          (tateComplex.map φ)).τ₂
        ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ) (-2) (-1) 0).map
          (tateComplex.map φ)).comm₁₂.symm
      ≫ (tateCoker0Iso B).hom
    = (tateCoker0Iso A).hom ≫ (Rep.coinvariantsFunctor k G).map φ := by
  refine (cancel_epi (cokernel.π (tateSC1 A).f)).1 ?_
  rw [← Category.assoc, cokernel.π_desc, Category.assoc, tateCoker0Iso_pi,
    reassoc_of% tateCoker0Iso_pi]
  -- erw: `rw` fails on the `≫` objects `(tateSC1 B).X₂` (`sc'`/`shortComplexFunctor'`,
  -- `ConnectData.X`) vs `(inhomogeneousChains B).X 0`; `dsimp only` cannot respell them
  erw [chainsMap_f_0_comp_chainsIso₀_assoc (MonoidHom.id G) φ]
  rw [show φ.toModuleCatHom = (forget₂ (Rep k G) (ModuleCat k)).map φ from rfl,
    (Rep.coinvariantsMk k G).naturality φ]

attribute [local implicit_reducible] HomologicalComplex.homologyFunctor tateCohomologyFunctor tateComplexFunctor in
-- blueprint.tex foundations:tate-def (Def. 1.11): naturality of the degree-(-1) tying map.
/-- **Naturality of `tateNegOneToH0`.** For `φ : A ⟶ B` in `Rep k G`, the
degree-`(-1)` tying map `Ĥ⁻¹(G,A) → H₀(G,A)` intertwines
`(tateCohomologyFunctor (-1)).map φ` with `groupHomology.map (MonoidHom.id G) φ 0`.
The negative-seam analogue of `tateH0ToTateZero_naturality`: assembled from the
factored form `tateNegOneToH0_eq` by chaining naturality of the front
identifications (`homologyMap_comp_homologyIsoSc'_hom`,
`homologyMap_comp_homologyIsoKernelDesc_hom`), the descended kernel inclusion
(`kernel.lift_ι`), the bridge iso (`tateCoker0Iso_naturality`), and
`groupHomology.H0Iso` (`groupHomology.map_id_comp_H0Iso_hom`). -/
lemma tateNegOneToH0_naturality {A B : Rep k G} (φ : A ⟶ B) :
    (tateCohomologyFunctor (-1)).map φ ≫ tateNegOneToH0 B
      = tateNegOneToH0 A ≫ groupHomology.map (MonoidHom.id G) φ 0 := by
  -- `(tateCohomologyFunctor (-1)).map φ = homologyMap (tateComplex.map φ) (-1)` (defeq).
  change HomologicalComplex.homologyMap (tateComplex.map φ) (-1) ≫ tateNegOneToH0 B
      = tateNegOneToH0 A ≫ groupHomology.map (MonoidHom.id G) φ 0
  -- `cokernel.desc` commutation feeding the kernel-desc naturality.
  have hcomm : cokernel.desc (tateSC1 A).f (tateSC1 A).g (tateSC1 A).zero
        ≫ ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ)
            (-2) (-1) 0).map (tateComplex.map φ)).τ₃
      = cokernel.map (tateSC1 A).f (tateSC1 B).f
          ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ)
            (-2) (-1) 0).map (tateComplex.map φ)).τ₁
          ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ)
            (-2) (-1) 0).map (tateComplex.map φ)).τ₂
          ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ)
            (-2) (-1) 0).map (tateComplex.map φ)).comm₁₂.symm
        ≫ cokernel.desc (tateSC1 B).f (tateSC1 B).g (tateSC1 B).zero := by
    refine (cancel_epi (cokernel.π (tateSC1 A).f)).1 ?_
    rw [← Category.assoc, cokernel.π_desc, ← Category.assoc, cokernel.π_desc, Category.assoc,
      cokernel.π_desc]
    exact ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ)
      (-2) (-1) 0).map (tateComplex.map φ)).comm₂₃.symm
  -- `H0Iso` naturality (inverse form).
  have h5 : (Rep.coinvariantsFunctor k G).map φ ≫ (groupHomology.H0Iso B).inv
      = (groupHomology.H0Iso A).inv ≫ groupHomology.map (MonoidHom.id G) φ 0 := by
    rw [Iso.comp_inv_eq, Category.assoc, groupHomology.map_id_comp_H0Iso_hom,
      Iso.inv_hom_id_assoc]
  rw [tateNegOneToH0_eq A, tateNegOneToH0_eq B,
    reassoc_of% (HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom
      (tateComplex.map φ) (-2) (-1) 0 (by simp) (by simp)),
    reassoc_of% (homologyMap_comp_homologyIsoKernelDesc_hom
      ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ)
        (-2) (-1) 0).map (tateComplex.map φ)) hcomm),
    reassoc_of% (kernel.lift_ι (cokernel.desc (tateSC1 B).f (tateSC1 B).g (tateSC1 B).zero) _ _)]
  simp only [Category.assoc]
  rw [reassoc_of% (tateCoker0Iso_naturality φ), h5]

/-- Cokernel-side dual of `homologyπ_homologyIsoKernelDesc_hom_ι`: precomposing the
cokernel presentation `homologyIsoCokernelLift` with `homologyπ` is the composite
`cyclesIso.hom ≫ cokernel.π (kernel.lift S.g S.f S.zero)`, where `cyclesIso`
identifies `S.cycles` with the categorical `kernel S.g`.  Used to unwind
`tateCohomologyIsoNormQuotient` on an explicit cycle class. -/
private lemma homologyπ_homologyIsoCokernelLift_hom {C : Type*} [Category C]
    [Limits.HasZeroMorphisms C] (S : ShortComplex C) [S.HasHomology]
    [HasKernel S.g] [HasCokernel (kernel.lift S.g S.f S.zero)] :
    S.homologyπ ≫ S.homologyIsoCokernelLift.hom
      = (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel S).cyclesIso.hom
          ≫ cokernel.π (kernel.lift S.g S.f S.zero) := by
  exact (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel S).homologyπ_comp_homologyIso_hom

attribute [local implicit_reducible] HomologicalComplex.homologyFunctor tateComplexFunctor tateCohomologyFunctor CochainComplex.ConnectData.cochainComplex CochainComplex.ConnectData.X ComplexShape.up ComplexShape.up' CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel in
-- blueprint.tex foundations:tate-def (Def. 1.11): value of the degree-0
-- identification on the class of an explicit invariant cocycle.
-- Consumed by finrec-3-2-1-3-1-1-2-1-2-3 (target-side column value lemma).
/-- **`tateCohomologyIsoNormQuotient` on an invariant cocycle class.**
Let `a : A' ⟶ Aᴿ` be a morphism into the invariants and
`x₁ = a ≫ (subtype ≫ (cochainsIso₀ A).inv)` the corresponding degree-`0`
cochain of `tateComplex A`; it is a cocycle (`hx₁'`).  Its homology class,
represented by `liftCycles x₁ 1 _ hx₁' ≫ homologyπ 0`, is transported by the
degree-`0` identification `tateCohomologyIsoNormQuotient A : Ĥ⁰ ≅ Aᴿ / N_G A`
to the cokernel class `cokernel.π (tateH0Norm A) ∘ H0Iso.inv` of `a`.

This is the degree-`0` (cokernel-side) analogue of
`tateNegOneToH0_moduleCatHomologyClass`, and mirrors the factorisation of
`tateH0ToTateZero` / `cokernelπ_comp_tateδ_zero`.  Keyed on the
`liftCycles … ≫ homologyπ 0` representative so the `-1 → 0` bridge assembly
can feed the RHS of `tateδ_negOne_δ_eq` directly. -/
lemma tateCohomologyIsoNormQuotient_hom_liftCycles {A' : ModuleCat k} (A : Rep k G)
    (x₁ : A' ⟶ (tateComplex A).X 0)
    (a : A' ⟶ ModuleCat.of k A.ρ.invariants)
    (hx : x₁ = a ≫ ModuleCat.ofHom A.ρ.invariants.subtype ≫ (cochainsIso₀ A).inv)
    (hx₁' : x₁ ≫ (tateComplex A).d 0 1 = 0) :
    (tateComplex A).liftCycles x₁ 1 ((ComplexShape.up ℤ).next_eq' (by rfl)) hx₁'
        ≫ (tateComplex A).homologyπ 0 ≫ (tateCohomologyIsoNormQuotient A).hom
      = a ≫ (groupCohomology.H0Iso A).inv ≫ cokernel.π (tateH0Norm A) := by
  have : Mono (ModuleCat.ofHom A.ρ.invariants.subtype) :=
    (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)
  -- The "value" of the cycle in the invariants: the composite of the cycle with the
  -- cycles-side bridge isos lands on `a`.
  have key :
      (tateComplex A).liftCycles x₁ 1 ((ComplexShape.up ℤ).next_eq' (by rfl)) hx₁'
          ≫ ((tateComplex A).cyclesIsoSc' (-1) 0 1 (by simp) (by simp)).hom
          ≫ (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (tateSC0 A)).cyclesIso.hom
          ≫ (tateKer0Iso A).hom = a := by
    rw [← cancel_mono (ModuleCat.ofHom A.ρ.invariants.subtype)]
    simp only [Category.assoc]
    -- erw: `rw` fails on the `≫` objects `(tateSC0 A).X₂` vs `(tateComplex A).X 0` vs
    -- `(inhomogeneousCochains A).X 0` (`shortComplexFunctor'`, `ConnectData.X`)
    rw [tateKer0Iso_hom_subtype]
    rw [← ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel_i (tateSC0 A)]
    -- erw: `rw` fails on the `≫` objects `(tateSC0 A).X₂` vs `(tateComplex A).X 0`
    -- (`shortComplexFunctor'`, `ConnectData.X`)
    rw [ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i_assoc,
      HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc, HomologicalComplex.liftCycles_i_assoc]
    rw [hx]
    -- erw: after `rw [hx]` the `≫` objects mix `(tateComplex A).X 0` and
    -- `(inhomogeneousCochains A).X 0` (`ConnectData.X`); `rw` does not match
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- The cokernel-side collapse `cokernel.π(N_G) ≫ cokernelTateToNorm0⁻¹`.
  have hπinv : cokernel.π (normCoinvariantsToInvariants A) ≫ (cokernelTateToNorm0 A).inv
      = (groupCohomology.H0Iso A).inv ≫ cokernel.π (tateH0Norm A) := by
    rw [Iso.comp_inv_eq, Category.assoc, π_comp_cokernelTateToNorm0_hom, Iso.inv_hom_id_assoc]
  -- The `cokernel.mapIso`/`cokernelEpiComp` factors of `tateCohomologyIsoNormQuotient`,
  -- read off on `cokernel.π (kernel.lift …)`.
  have hME : cokernel.π (kernel.lift (tateSC0 A).g (tateSC0 A).f (tateSC0 A).zero)
        ≫ (cokernel.mapIso (kernel.lift (tateSC0 A).g (tateSC0 A).f (tateSC0 A).zero)
              (tateAlpha0 A ≫ normCoinvariantsToInvariants A) (Iso.refl _) (tateKer0Iso A)
              (tateW0 A)).hom
        ≫ (cokernelEpiComp (tateAlpha0 A) (normCoinvariantsToInvariants A)).hom
      = (tateKer0Iso A).hom ≫ cokernel.π (normCoinvariantsToInvariants A) := by
    rw [Limits.cokernel.mapIso_hom, Limits.cokernel.π_desc_assoc, Limits.cokernelEpiComp_hom,
      Category.assoc, Limits.cokernel.π_desc]
  -- Unwind `tateCohomologyIsoNormQuotient` on the explicit cycle and glue the pieces.
  dsimp only [tateCohomologyIsoNormQuotient]
  simp only [Iso.trans_hom, Iso.symm_hom]
  -- erw: `rw` fails on the `≫` objects `(tateSC0 A).Xᵢ` vs `(tateComplex A).X i`
  -- (`shortComplexFunctor'`, `ConnectData.X`)
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    reassoc_of% (homologyπ_homologyIsoCokernelLift_hom (tateSC0 A)), reassoc_of% hME,
    reassoc_of% key, hπinv]

/-- The map `H⁰(G, A) → Ĥ⁰(G, A)` of the tying exact sequence: the cokernel
projection followed by the inverse of the degree-0 identification. -/
noncomputable def tateH0ToTateZero (A : Rep k G) :
    groupCohomology.H0 A ⟶ tateCohomology A 0 :=
  cokernel.π (tateH0Norm A) ≫ (tateCohomologyIsoNormQuotient A).inv

attribute [implicit_reducible] tateH0ToTateZero


-- blueprint.tex foundations:tate-def (Def. 1.11): naturality of the degree-0
-- identification `tateCohomologyIsoNormQuotient` (foundations-16-1-4-1-4).
attribute [local implicit_reducible] HomologicalComplex.homologyFunctor tateComplexFunctor tateCohomologyFunctor CochainComplex.ConnectData.cochainComplex CochainComplex.ConnectData.X in
/-- **Naturality of `tateCohomologyIsoNormQuotient` (hom direction).** For
`φ : A ⟶ B`, the degree-0 identification `Ĥ⁰(G,A) ≅ Aᴳ / N_G A` intertwines
`homologyMap (tateComplex.map φ) 0` with the `cokernel.map` induced by the
abstract-norm naturality square (`tateH0Norm_naturality`). Assembled by chaining
the five factor naturality lemmas: `tateFrontFactors_naturality`
(homologyIsoSc' + homologyIsoCokernelLift), `cokernelMapIso_tateSC0_naturality`,
`cokernelEpiComp_tateAlpha0_naturality`, and `cokernelTateToNorm0_naturality`. -/
lemma tateCohomologyIsoNormQuotient_hom_naturality {A B : Rep k G} (φ : A ⟶ B) :
    HomologicalComplex.homologyMap (tateComplex.map φ) 0
        ≫ (tateCohomologyIsoNormQuotient B).hom
      = (tateCohomologyIsoNormQuotient A).hom
        ≫ cokernel.map (tateH0Norm A) (tateH0Norm B)
            (groupHomology.map (MonoidHom.id G) φ 0)
            (groupCohomology.map (MonoidHom.id G) φ 0) (tateH0Norm_naturality φ).symm := by
  -- The hcomm witness shared by the front-factor lemma.
  have hcomm := kernelLift_tateSC0_naturality φ
  dsimp only [tateCohomologyIsoNormQuotient]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  -- Front factors: move `homologyMap` past `homologyIsoSc' ≫ homologyIsoCokernelLift`.
  rw [reassoc_of% (tateFrontFactors_naturality φ hcomm)]
  -- `cokernel.mapIso` factor.
  -- erw: `rw` fails because the lemma's statement elaborated `Iso.refl` at the unfolded
  -- object `↧((Fin 0 → G) →₀ ↑B)` while the goal has `(tateSC0 B).X₁` (`ConnectData.X`)
  erw [reassoc_of% (cokernelMapIso_tateSC0_naturality φ)]
  -- `cokernelEpiComp` factor.
  rw [reassoc_of% (cokernelEpiComp_tateAlpha0_naturality φ)]
  -- Final `cokernelTateToNorm0` factor, in the inverse direction.
  have htail : cokernel.map (normCoinvariantsToInvariants A) (normCoinvariantsToInvariants B)
        ((Rep.coinvariantsFunctor k G).map φ) ((Rep.invariantsFunctor k G).map φ)
        (normCoinvariantsToInvariants_naturality φ).symm ≫ (cokernelTateToNorm0 B).inv
      = (cokernelTateToNorm0 A).inv ≫ cokernel.map (tateH0Norm A) (tateH0Norm B)
          (groupHomology.map (MonoidHom.id G) φ 0)
          (groupCohomology.map (MonoidHom.id G) φ 0) (tateH0Norm_naturality φ).symm := by
    rw [Iso.comp_inv_eq, Category.assoc, cokernelTateToNorm0_naturality,
      Iso.inv_hom_id_assoc]
  rw [htail]
  rfl

-- blueprint.tex foundations:tate-def (Def. 1.11): naturality of the seam quotient
-- `tateH0ToTateZero` (foundations-16-1-4-1-4).
-- GENUINE-DEFAULT flag (§G5): `rw`-keying on `homologyMap (tateComplex.map φ) 0` needs default;
-- an `implicit_reducible` seam over-unfolds `ConnectData` and breaks the rw patterns. Keep.
attribute [local implicit_reducible] HomologicalComplex.homologyFunctor tateCohomologyFunctor tateComplexFunctor in
/-- **Naturality of `tateH0ToTateZero`.** The tying-sequence surjection
`H⁰(G,A) → Ĥ⁰(G,A)` is natural in `A`: for `φ : A ⟶ B` in `Rep k G`,
`homologyMap (cochainsMap (.id G) φ) 0 ≫ tateH0ToTateZero B
  = tateH0ToTateZero A ≫ homologyMap (tateComplex.map φ) 0`. Derived from
`tateCohomologyIsoNormQuotient_hom_naturality` by cancelling the epi
`cokernel.π (tateH0Norm A)`. -/
theorem tateH0ToTateZero_naturality {A B : Rep k G} (φ : A ⟶ B) :
    HomologicalComplex.homologyMap (cochainsMap (MonoidHom.id G) φ) 0
        ≫ tateH0ToTateZero B
      = tateH0ToTateZero A
        ≫ HomologicalComplex.homologyMap (tateComplex.map φ) 0 := by
  -- Convert iso-hom naturality into iso-inv naturality.
  have hiso : (tateCohomologyIsoNormQuotient A).inv
        ≫ HomologicalComplex.homologyMap (tateComplex.map φ) 0
      = cokernel.map (tateH0Norm A) (tateH0Norm B)
          (groupHomology.map (MonoidHom.id G) φ 0)
          (groupCohomology.map (MonoidHom.id G) φ 0) (tateH0Norm_naturality φ).symm
        ≫ (tateCohomologyIsoNormQuotient B).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
      tateCohomologyIsoNormQuotient_hom_naturality]
  rw [tateH0ToTateZero, tateH0ToTateZero, Category.assoc, hiso]
  -- `cokernel.π (tateH0Norm A) ≫ cokernel.map … = (H⁰ map) ≫ cokernel.π (tateH0Norm B)`.
  have hpi : cokernel.π (tateH0Norm A) ≫ cokernel.map (tateH0Norm A) (tateH0Norm B)
        (groupHomology.map (MonoidHom.id G) φ 0)
        (groupCohomology.map (MonoidHom.id G) φ 0) (tateH0Norm_naturality φ).symm
      = groupCohomology.map (MonoidHom.id G) φ 0 ≫ cokernel.π (tateH0Norm B) :=
    cokernel.π_desc _ _ _
  rw [reassoc_of% hpi]

/-- Composition `Ĥ⁻¹ → H₀ → H⁰` in the tying sequence is zero. -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
theorem tateNegOneToH0_comp_tateH0Norm (A : Rep k G) :
    tateNegOneToH0 A ≫ tateH0Norm A = 0 := by
  -- `tateNegOneToH0 = negOneIso.hom ≫ kernel.ι`, so this reduces to `kernel.condition`.
  unfold tateNegOneToH0
  rw [Category.assoc, kernel.condition, comp_zero]

/-- Composition `H₀ → H⁰ → Ĥ⁰` in the tying sequence is zero. -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
theorem tateH0Norm_comp_tateH0ToTateZero (A : Rep k G) :
    tateH0Norm A ≫ tateH0ToTateZero A = 0 := by
  -- `tateH0ToTateZero = cokernel.π ≫ iso.inv`, so this reduces to `cokernel.condition`.
  unfold tateH0ToTateZero
  rw [← Category.assoc, cokernel.condition, zero_comp]

/-- **Tying exact sequence, left end.** `Ĥ⁻¹(G,A) → H₀(G,A) → H⁰(G,A)` is exact,
and the first map is a monomorphism (so `0 → Ĥ⁻¹ → H₀ → H⁰`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
theorem tateTyingExactLeft (A : Rep k G) :
    (ShortComplex.mk _ _ (tateNegOneToH0_comp_tateH0Norm A)).Exact ∧
      Mono (tateNegOneToH0 A) := by
  refine ⟨?_, ?_⟩
  · -- The complex `Ĥ⁻¹ → H₀ → H⁰` is isomorphic to the standard exact kernel
    -- sequence `kernel(N) → H₀ → H⁰` via the degree-(-1) identification, an iso;
    -- exactness transports along that iso of short complexes.
    refine ShortComplex.exact_of_iso ?_ (ShortComplex.kernelSequence_exact (tateH0Norm A))
    refine ShortComplex.isoMk (tateCohomologyNegOneIso A).symm (Iso.refl _) (Iso.refl _) ?_ ?_
    · simp [ShortComplex.kernelSequence, tateNegOneToH0]
    · simp [ShortComplex.kernelSequence, tateNegOneToH0]
  · unfold tateNegOneToH0
    infer_instance

/-- **Tying exact sequence, right end.** `H₀(G,A) → H⁰(G,A) → Ĥ⁰(G,A)` is exact,
and the last map is an epimorphism (so `H₀ → H⁰ → Ĥ⁰ → 0`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
theorem tateTyingExactRight (A : Rep k G) :
    (ShortComplex.mk _ _ (tateH0Norm_comp_tateH0ToTateZero A)).Exact ∧
      Epi (tateH0ToTateZero A) := by
  refine ⟨?_, ?_⟩
  · -- The complex `H₀ → H⁰ → Ĥ⁰` is isomorphic to the standard exact cokernel
    -- sequence `H₀ → H⁰ → cokernel(N)` via the degree-0 identification.
    refine ShortComplex.exact_of_iso ?_ (ShortComplex.cokernelSequence_exact (tateH0Norm A))
    refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (tateCohomologyIsoNormQuotient A).symm ?_ ?_
    · simp [ShortComplex.cokernelSequence, tateH0ToTateZero]
    · simp [ShortComplex.cokernelSequence, tateH0ToTateZero]
  · unfold tateH0ToTateZero
    infer_instance

/-!
### Degree-0 seam of the Tate connecting map

Mathlib's `tateCohomologyIsoGroupCohomology` (over `TateCohomology.isoGroupCohomology`)
identifies `Ĥⁿ ≅ Hⁿ` only for `n ≥ 1` — the *positive* range. Degree `0` is the
seam of Tate cohomology: `tateComplex` glues the inhomogeneous chains and cochains
along the norm `Rep.tateNorm`, and `δ₁ = TateCohomology.δ hS 0 : Ĥ⁰(G,X₃) → Ĥ¹(G,X₁)` is not
covered by that positive interface.

The following seam-compatibility square relates the *ordinary* degree-0 connecting
map `groupCohomology.δ hS 0 1 rfl` to the Tate connecting map, via the tying-sequence
surjection `tateH0ToTateZero X₃ : H⁰ ⟶ Ĥ⁰` and the positive-range identification
`tateCohomologyIsoGroupCohomology X₁ 1 : Ĥ¹ ≅ H¹`. Conceptually it is naturality of
the snake connecting map along the chain map `inhomogeneousCochains A ⟶ tateComplex A`
that is the identity in degrees `≥ 0` and zero in negative degrees: `TateCohomology.δ` is the
`SnakeInput.δ` of `map_tateComplexFunctor_shortExact hS`, `groupCohomology.δ` the
snake `δ` of `map_cochainsFunctor_shortExact hS`, and in the `0→1` window the two
complexes agree above the seam and differ only by the norm quotient at degree `0`
which `tateH0ToTateZero` packages
(`cokernel.π (tateH0Norm) ≫ (tateCohomologyIsoNormQuotient).inv`).

With this square in hand, `groupCohomology.δ₀_apply` gives the cochain
representative `σ ↦ (∂y)(σ)` for the ordinary `δ`, so consumers can read off
`δ₁(1̄)` on cochains.
-/

-- blueprint.tex foundations:tate-les (Thm. 1.12): cycles-at-1 seam iso.
/-- Per-object cycles identification at degree `1` between the inhomogeneous
cochains complex and the Tate complex. The Tate complex agrees with the cochains
complex in degrees `≥ 0` (they differ only at the norm seam `d (-1) 0`), so their
degree-`1` cycles are canonically isomorphic. Mirrors
`CochainComplex.ConnectData.homologyIsoPos` (Mathlib `Connect.lean`) but on cycles,
via `restrictionCyclesIso` on the `≥ 0` restriction composed with
`cyclesMap (restrictionGEIso).hom`. -/
noncomputable def tateCyclesIsoPosOne (A : Rep k G) :
    (tateComplex A).cycles 1 ≅ (inhomogeneousCochains A).cycles 1 :=
  ((tateComplexConnectData A).cochainComplex.restrictionCyclesIso
      (ComplexShape.embeddingUpIntGE 0) 1 2 (by simp) (j' := (1 : ℤ)) (k' := (2 : ℤ))
      (by simp) (by simp) (by simp)).symm ≪≫
    HomologicalComplex.cyclesMapIso (tateComplexConnectData A).restrictionGEIso 1

attribute [implicit_reducible] tateCyclesIsoPosOne


attribute [local implicit_reducible]
    CochainComplex.ConnectData.cochainComplex
    CochainComplex.ConnectData.X in
/-- Naturality of `tateCyclesIsoPosOne`: for `φ : X ⟶ Y` in `Rep k G`, the
degree-`1` cycles iso commutes with the induced `cyclesMap`s on the cochains and
Tate complexes. -/
lemma tateCyclesIsoPosOne_inv_naturality {X Y : Rep k G} (φ : X ⟶ Y) :
    HomologicalComplex.cyclesMap (cochainsMap (MonoidHom.id G) φ) 1 ≫
        (tateCyclesIsoPosOne Y).inv
      = (tateCyclesIsoPosOne X).inv ≫
        HomologicalComplex.cyclesMap (tateComplex.map φ) 1 := by
  rw [← cancel_mono ((tateComplex Y).iCycles 1)]
  simp only [tateCyclesIsoPosOne, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    HomologicalComplex.cyclesMapIso_inv, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.restrictionCyclesIso_hom_iCycles]
  simp only [HomologicalComplex.cyclesMap_i_assoc,
    HomologicalComplex.restrictionCyclesIso_hom_iCycles_assoc]
  simp

attribute [local implicit_reducible]
    CochainComplex.ConnectData.cochainComplex
    CochainComplex.ConnectData.X in
/-- Compatibility of `tateCyclesIsoPosOne` with the cycles inclusions: since the
Tate complex agrees with the cochains complex in degrees `≥ 0`, the inverse cycles
iso composed with the Tate `iCycles 1` is the cochains `iCycles 1`. -/
lemma tateCyclesIsoPosOne_inv_iCycles (A : Rep k G) :
    (tateCyclesIsoPosOne A).inv ≫ ((tateComplexFunctor k G).obj A).iCycles 1
      = ((cochainsFunctor k G).obj A).iCycles 1 := by
  change (tateCyclesIsoPosOne A).inv ≫ (tateComplex A).iCycles 1
      = (inhomogeneousCochains A).iCycles 1
  simp only [tateCyclesIsoPosOne, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    HomologicalComplex.cyclesMapIso_inv,
    HomologicalComplex.restrictionCyclesIso_hom_iCycles]
  simp only [HomologicalComplex.cyclesMap_i_assoc]
  simp

-- blueprint.tex foundations:tate-les (Thm. 1.12): snake column f₂ (cycles at 1).
/-- The second column `f₂ : S1.L₂ ⟶ S2.L₂` of the `0→1` snake-input morphism
`φ : S1.Hom S2` from the cochains snake input to the Tate snake input (see
`foundations-16-1`). At degree `1`, cochains and Tate cycles agree up to the
canonical iso `tateCyclesIsoPosOne`; the two ShortComplex naturality squares are
`tateCyclesIsoPosOne_inv_naturality` at `S.f`/`S.g`. -/
noncomputable def snakeInputHomF2 {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    (HomologicalComplex.HomologySequence.snakeInput
        (map_cochainsFunctor_shortExact hS) 0 1 rfl).L₂ ⟶
      (HomologicalComplex.HomologySequence.snakeInput
        (TateCohomology.map_tateComplexFunctor_shortExact hS) 0 1 rfl).L₂ :=
  ShortComplex.homMk
    (tateCyclesIsoPosOne S.X₁).inv
    (tateCyclesIsoPosOne S.X₂).inv
    (tateCyclesIsoPosOne S.X₃).inv
    (tateCyclesIsoPosOne_inv_naturality S.f).symm
    (tateCyclesIsoPosOne_inv_naturality S.g).symm

/-!
### Snake-input column `f₁` (opcycles at degree `0`)

This is the first column of the `0 → 1` snake-input morphism (cochains → Tate)
of `foundations-16-1`. Both `L₁` columns are `(opcyclesFunctor _ _ 0).mapShortComplex.obj`.
At degree `0` the cochains complex has no predecessor (`d = 0`), so its opcycles
is `X 0` (the iso `CochainComplex.opcycles₀Iso`); the Tate complex has predecessor
`Rep.tateNorm` (`tateComplex_d_neg_one`), so its opcycles is `coker (Rep.tateNorm)`.
-/

set_option backward.isDefEq.respectTransparency false in
/-- The degree-`0` seam quotient `((cochainsFunctor k G).obj A).opcycles 0 ⟶
((tateComplexFunctor k G).obj A).opcycles 0`: the cochains complex has no
predecessor at degree `0` so its `opcycles` is `X 0`, and the map is the Tate-side
`pOpcycles` (the quotient by `im (Rep.tateNorm)`). Uses the KEY DEFEQ
`(tateComplex A).X 0 = (inhomogeneousCochains A).X 0`. The functor-`obj` phrasing
keeps the source/target objects syntactically equal to the `snakeInput` columns. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12): snake column f₁ (opcycles at 0).
noncomputable def tateSnakeSeamOpcycles (A : Rep k G) :
    ((cochainsFunctor k G).obj A).opcycles 0 ⟶ ((tateComplexFunctor k G).obj A).opcycles 0 :=
  ((cochainsFunctor k G).obj A).descOpcycles
    (((tateComplexFunctor k G).obj A).pOpcycles 0) _ rfl (by
      rw [((cochainsFunctor k G).obj A).shape, zero_comp]
      simp [ComplexShape.up])

attribute [implicit_reducible] tateSnakeSeamOpcycles


attribute [local implicit_reducible] CochainComplex.ConnectData.cochainComplex CochainComplex.ConnectData.X tateComplexFunctor groupCohomology.cochainsFunctor in
@[reassoc]
lemma pOpcycles_tateSnakeSeamOpcycles (A : Rep k G) :
    ((cochainsFunctor k G).obj A).pOpcycles 0 ≫ tateSnakeSeamOpcycles A
      = ((tateComplexFunctor k G).obj A).pOpcycles 0 := by
  simp [tateSnakeSeamOpcycles]

attribute [local implicit_reducible] CochainComplex.ConnectData.cochainComplex CochainComplex.ConnectData.X tateComplexFunctor groupCohomology.cochainsFunctor in
/-- The `comm₁₂` seam square at a single object `A`: the opcycles seam followed by
the Tate `opcyclesToCycles 0 1` equals the cochains `opcyclesToCycles 0 1`
followed by the cycles seam iso `(tateCyclesIsoPosOne A).inv`. Both sides classify
the (defeq) degree-`0→1` differential in the degree-`1` cycles. -/
lemma tateSnakeSeam_opcyclesToCycles (A : Rep k G) :
    tateSnakeSeamOpcycles A ≫ ((tateComplexFunctor k G).obj A).opcyclesToCycles 0 1
      = ((cochainsFunctor k G).obj A).opcyclesToCycles 0 1 ≫ (tateCyclesIsoPosOne A).inv := by
  apply (cancel_epi (((cochainsFunctor k G).obj A).pOpcycles 0)).1
  rw [pOpcycles_tateSnakeSeamOpcycles_assoc,
    HomologicalComplex.pOpcycles_opcyclesToCycles, ← Category.assoc,
    HomologicalComplex.pOpcycles_opcyclesToCycles,
    ← cancel_mono (((tateComplexFunctor k G).obj A).iCycles 1)]
  rw [Category.assoc, tateCyclesIsoPosOne_inv_iCycles,
    HomologicalComplex.toCycles_i, HomologicalComplex.toCycles_i]
  exact tateComplex_d_ofNat A 0

/-- **Snake column `f₁` (opcycles at degree `0`).** The first column of the
`0 → 1` snake-input morphism from the cochains snake input to the Tate snake
input (see `foundations-16-1`). Each `τ` is `tateSnakeSeamOpcycles`; the
naturality squares follow from `pOpcycles` naturality (`p_opcyclesMap`). -/
-- blueprint.tex foundations:tate-les (Thm. 1.12): snake column f₁ (opcycles at 0).
noncomputable def tateSnakeInputHomL₁ {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    (HomologicalComplex.HomologySequence.snakeInput
        (groupCohomology.map_cochainsFunctor_shortExact hS) 0 1 rfl).L₁ ⟶
      (HomologicalComplex.HomologySequence.snakeInput
        (TateCohomology.map_tateComplexFunctor_shortExact hS) 0 1 rfl).L₁ where
  τ₁ := tateSnakeSeamOpcycles S.X₁
  τ₂ := tateSnakeSeamOpcycles S.X₂
  τ₃ := tateSnakeSeamOpcycles S.X₃
  comm₁₂ := by
    change tateSnakeSeamOpcycles S.X₁
        ≫ HomologicalComplex.opcyclesMap ((tateComplexFunctor k G).map S.f) 0
      = HomologicalComplex.opcyclesMap ((cochainsFunctor k G).map S.f) 0
        ≫ tateSnakeSeamOpcycles S.X₂
    apply (cancel_epi (((cochainsFunctor k G).obj S.X₁).pOpcycles 0)).1
    conv_rhs => rw [HomologicalComplex.p_opcyclesMap_assoc, pOpcycles_tateSnakeSeamOpcycles]
    conv_lhs => rw [pOpcycles_tateSnakeSeamOpcycles_assoc]
    exact HomologicalComplex.p_opcyclesMap ((tateComplexFunctor k G).map S.f) 0
  comm₂₃ := by
    change tateSnakeSeamOpcycles S.X₂
        ≫ HomologicalComplex.opcyclesMap ((tateComplexFunctor k G).map S.g) 0
      = HomologicalComplex.opcyclesMap ((cochainsFunctor k G).map S.g) 0
        ≫ tateSnakeSeamOpcycles S.X₃
    apply (cancel_epi (((cochainsFunctor k G).obj S.X₂).pOpcycles 0)).1
    conv_rhs => rw [HomologicalComplex.p_opcyclesMap_assoc, pOpcycles_tateSnakeSeamOpcycles]
    conv_lhs => rw [pOpcycles_tateSnakeSeamOpcycles_assoc]
    exact HomologicalComplex.p_opcyclesMap ((tateComplexFunctor k G).map S.g) 0

/-- **Snake column `f₀` (homology at degree 0).** The zeroth column of the
`0 → 1` snake-input morphism `φ : S1.Hom S2` (see `foundations-16-1`), from the
cochains snake input `S1` to the Tate snake input `S2`. Both `S1.L₀` and `S2.L₀`
are short complexes in `ModuleCat k` whose objects are the degree-0 homologies of
`inhomogeneousCochains`/`tateComplex` applied to `S.X₁/S.X₂/S.X₃`; the three `τ`
components are the tying-sequence surjection `tateH0ToTateZero`
(`cokernel.π (tateH0Norm) ≫ (tateCohomologyIsoNormQuotient).inv`), using the
defeqs `groupCohomology.H0 A = (inhomogeneousCochains A).homology 0` and
`tateCohomology A 0 = (tateComplex A).homology 0`.

This is the nontrivial column: unlike the degree-≥1 columns it is not an
isomorphism but the norm-quotient seam map `H⁰ ↠ Ĥ⁰`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12): snake column f₀ at degree 0.
noncomputable def tateSnakeInputHomL₀ {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    (HomologicalComplex.HomologySequence.snakeInput
        (groupCohomology.map_cochainsFunctor_shortExact hS) 0 1 rfl).L₀ ⟶
      (HomologicalComplex.HomologySequence.snakeInput
        (TateCohomology.map_tateComplexFunctor_shortExact hS) 0 1 rfl).L₀ where
  τ₁ := tateH0ToTateZero S.X₁
  τ₂ := tateH0ToTateZero S.X₂
  τ₃ := tateH0ToTateZero S.X₃
  -- Naturality of `tateH0ToTateZero` along `S.f` / `S.g`; see foundations-16-1-4-1.
  comm₁₂ := by
    exact (tateH0ToTateZero_naturality S.f).symm
  comm₂₃ := by
    exact (tateH0ToTateZero_naturality S.g).symm

/-- **Snake-input morphism, third column (homology at degree `1`).** For a short
exact sequence `hS` in `Rep k G` with `G` finite, this is the third column
`f₃ : S1.L₃ ⟶ S2.L₃` of the snake-input morphism `φ : S1.Hom S2` between the
degree-`0→1` snake inputs of the cochains complex (`S1`) and the Tate complex
(`S2`), where `L₃` is the homology-at-`1` short complex
`(homologyFunctor _ _ 1).mapShortComplex.obj S`. Each `τ`-component is the
positive-range identification
`((tateComplexConnectData A).homologyIsoPos 1 1 rfl).inv :
(inhomogeneousCochains A).homology 1 ⟶ (tateComplex A).homology 1`, which is the
component of `TateCohomology.isoGroupCohomology 1` (Mathlib
`TateCohomology/Basic.lean:232`), i.e. `(tateCohomologyIsoGroupCohomology A 1).inv`.
Since each `L₃` is definitionally `S.map (– ⋙ homologyFunctor _ _ 1)`
(`groupCohomology.functor 1` on the cochains side, `tateCohomologyFunctor 1` on the
Tate side), the whole column is `S.mapNatTrans (isoGroupCohomology 1).inv`, and the
two naturality squares are supplied for free by `mapNatTrans` (they are the
`homologyMap_map_of_eq_succ` naturality baked into `isoGroupCohomology`). -/
-- blueprint.tex foundations:tate-les (Thm. 1.12): snake-input morphism, column f₃.
noncomputable def snakeInputHomL₃ {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    (HomologicalComplex.HomologySequence.snakeInput
        (groupCohomology.map_cochainsFunctor_shortExact hS) 0 1 rfl).L₃ ⟶
      (HomologicalComplex.HomologySequence.snakeInput
        (TateCohomology.map_tateComplexFunctor_shortExact hS) 0 1 rfl).L₃ :=
  -- Each `L₃` is definitionally `S.map (– ⋙ homologyFunctor _ _ 1)`: on the cochains
  -- side `groupCohomology.functor k G 1`, on the Tate side `tateCohomologyFunctor 1`.
  -- The whole column is therefore `S.mapNatTrans` of the inverse of the positive-range
  -- natural iso `TateCohomology.isoGroupCohomology 1`, whose components are the
  -- `homologyIsoPos 1 1 rfl .inv` handles; the two naturality squares come for free.
  haveI : (_root_.tateCohomologyFunctor (R := k) (G := G) (1 : ℤ)).PreservesZeroMorphisms := by
    dsimp only [_root_.tateCohomologyFunctor]; infer_instance
  S.mapNatTrans (TateCohomology.isoGroupCohomology (R := k) (G := G) 1).inv

-- blueprint.tex foundations:tate-les (Thm. 1.12): comm₂₃ per-object square.
/-- **Per-object `comm₂₃` square.** The degree-`1` cycles iso `tateCyclesIsoPosOne`
is compatible with `homologyπ 1` and the degree-`1` homology iso
`homologyIsoPos`: postcomposing the cycles iso with the Tate `homologyπ` equals
precomposing the cochains `homologyπ` with the homology iso. Both isos are built
from `restrictionCyclesIso`/`restrictionHomologyIso` on the `≥ 0` restriction and
from `restrictionGEIso`, so this reduces to
`homologyπ_restrictionHomologyIso_hom` and `homologyπ` naturality. This is the
component square underlying `comm₂₃` of `tateSnakeInputHom`. -/
lemma tateCyclesIsoPosOne_inv_homologyπ (A : Rep k G) :
    (tateCyclesIsoPosOne A).inv ≫ (tateComplex A).homologyπ 1
      = (inhomogeneousCochains A).homologyπ 1 ≫
        ((tateComplexConnectData A).homologyIsoPos 1 1 rfl).inv := by
  dsimp only [tateCyclesIsoPosOne, CochainComplex.ConnectData.homologyIsoPos]
  simp only [Iso.trans_inv, Iso.symm_inv, HomologicalComplex.cyclesMapIso_inv,
    HomologicalComplex.homologyMapIso_inv, Category.assoc]
  rw [HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.homologyπ_restrictionHomologyIso_hom]
  -- remaining discrepancy is only `2` vs `1 + 1` and `tateComplex`/`cochainComplex`,
  -- both defeq (proof-irrelevant index witnesses).

-- blueprint.tex foundations:tate-les (Thm. 1.12): cycles seam iso at general degree `n ≥ 1`.
/-- **General-degree cycles seam iso.**  Per-object cycles identification at any
degree `n ≥ 1` between the inhomogeneous cochains complex and the Tate complex.
The Tate complex agrees with the cochains complex in degrees `≥ 0` (they differ
only at the norm seam `d (-1) 0`), so their degree-`n` cycles are canonically
isomorphic.  This is the general-`n` analogue of `tateCyclesIsoPosOne` (which is
the `n = 1` case), built the same way: `restrictionCyclesIso` on the `≥ 0`
restriction composed with `cyclesMap (restrictionGEIso).hom`. -/
noncomputable def tateCyclesIsoPos (A : Rep k G) (n : ℕ) :
    (tateComplex A).cycles (n : ℤ) ≅ (inhomogeneousCochains A).cycles n :=
  ((tateComplexConnectData A).cochainComplex.restrictionCyclesIso
      (ComplexShape.embeddingUpIntGE 0) n (n + 1) (by simp) (j' := (n : ℤ)) (k' := (n : ℤ) + 1)
      (by simp) (by simp) (by simp)).symm ≪≫
    HomologicalComplex.cyclesMapIso (tateComplexConnectData A).restrictionGEIso n

attribute [implicit_reducible] tateCyclesIsoPos


-- blueprint.tex foundations:tate-les (Thm. 1.12): general-degree comm₂₃ per-object square.
/-- **General-degree `homologyπ` compatibility of the cycles seam iso.**  The
degree-`n` cycles iso `tateCyclesIsoPos` (`n ≥ 1`) is compatible with `homologyπ n`
and the degree-`n` homology iso `homologyIsoPos`: postcomposing the cycles iso
with the Tate `homologyπ` equals precomposing the cochains `homologyπ` with the
homology iso.  General-`n` analogue of `tateCyclesIsoPosOne_inv_homologyπ`. -/
lemma tateCyclesIsoPos_inv_homologyπ (A : Rep k G) (n : ℕ) [NeZero n] :
    (tateCyclesIsoPos A n).inv ≫ (tateComplex A).homologyπ (n : ℤ)
      = (inhomogeneousCochains A).homologyπ n ≫
        ((tateComplexConnectData A).homologyIsoPos n (n : ℤ) rfl).inv := by
  dsimp only [tateCyclesIsoPos, CochainComplex.ConnectData.homologyIsoPos]
  simp only [Iso.trans_inv, Iso.symm_inv, HomologicalComplex.cyclesMapIso_inv,
    HomologicalComplex.homologyMapIso_inv, Category.assoc]
  rw [HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.homologyπ_restrictionHomologyIso_hom]

/-- Auxiliary (abelian category): the inverse of `homologyIsoCokernelLift`
composed with `homologyι` is the cokernel descent of `kernel.ι S.g ≫ S.pOpcycles`.
Unwinds via the concrete left-homology data `ofHasKernelOfHasCokernel`, whose
`homologyIso` is defeq to `homologyIsoCokernelLift`. -/
lemma homologyIsoCokernelLift_inv_comp_homologyι {C : Type*} [Category C] [Abelian C]
    (S : ShortComplex C) :
    S.homologyIsoCokernelLift.inv ≫ S.homologyι =
      cokernel.desc (kernel.lift S.g S.f S.zero) (kernel.ι S.g ≫ S.pOpcycles)
        (by rw [← Category.assoc, kernel.lift_ι, S.f_pOpcycles]) := by
  let h : S.LeftHomologyData := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel S
  have key : h.π ≫ h.homologyIso.inv ≫ S.homologyι = h.i ≫ S.pOpcycles := by
    rw [← Category.assoc, h.π_comp_homologyIso_inv, Category.assoc, S.homology_π_ι,
      ← Category.assoc, h.cyclesIso_inv_comp_iCycles]
  refine (cancel_epi (cokernel.π (kernel.lift S.g S.f S.zero))).1 ?_
  rw [cokernel.π_desc]
  exact key

attribute [local implicit_reducible]
    CochainComplex.ConnectData.cochainComplex
    CochainComplex.ConnectData.X in
/-- The bridge iso `tateKer0Iso` inverse composed with the categorical kernel
inclusion unwinds to `subtype ≫ (cochainsIso₀).inv`, the transpose of
`tateKer0Iso_hom_subtype`. -/
lemma tateKer0Iso_inv_kernelι (A : Rep k G) :
    (tateKer0Iso A).inv ≫ kernel.ι (tateSC0 A).g
      = ModuleCat.ofHom A.ρ.invariants.subtype ≫ (cochainsIso₀ A).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, tateKer0Iso_hom_subtype, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

-- blueprint.tex foundations:tate-def (Def. 1.11): the `H⁰`-side factor identity.
set_option backward.isDefEq.respectTransparency false in
/-- **Factor identity for the seam.** The cochains homology projection followed by
the three iso factors `groupCohomology.H0Iso`, `tateKer0Iso.inv` and the kernel
inclusion equals the cochains cycles inclusion `iCycles 0`. Combines
`groupCohomology.π_comp_H0Iso_hom`, `tateKer0Iso_inv_kernelι` and
`cocyclesIso₀_hom_comp_f`. -/
@[reassoc]
lemma homologyπ_H0Iso_tateKer0Iso_inv_kernelι (A : Rep k G) :
    (inhomogeneousCochains A).homologyπ 0 ≫ (groupCohomology.H0Iso A).hom
        ≫ (tateKer0Iso A).inv ≫ kernel.ι (tateSC0 A).g
      = (inhomogeneousCochains A).iCycles 0 := by
  rw [tateKer0Iso_inv_kernelι, groupCohomology.π_comp_H0Iso_hom_assoc,
    ← groupCohomology.shortComplexH0_f, ← Category.assoc,
    groupCohomology.cocyclesIso₀_hom_comp_f, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

-- blueprint.tex foundations:tate-les (Thm. 1.12): seam square v₀₁ (homology↔opcycles at 0).
-- GENUINE-DEFAULT flag (§G5): the `(by rfl : …)` bridges `(cochainsFunctor k G).obj A ≡`
-- `inhomogeneousCochains A` (functor-.obj defeq) across several steps — needs default, not a
-- reducible seam. Manual seamcheck deferred. Keep.
set_option backward.isDefEq.respectTransparency false in
/-- **Per-object `comm₀₁` seam square.** At each representation `A`, the tying
surjection `tateH0ToTateZero A : H⁰ ↠ Ĥ⁰` followed by the Tate-side homology→opcycles
map `(tateComplex A).homologyι 0` equals the cochains-side homology→opcycles map
`(inhomogeneousCochains A).homologyι 0` followed by the degree-`0` opcycles seam
`tateSnakeSeamOpcycles A`. This is the `τ`-component of the `comm₀₁` square of
`tateSnakeInputHom` (`v₀₁ = natTransHomologyι`); the assembly reduces to this via
`ShortComplex.hom_ext`. -/
lemma tateH0ToTateZero_comp_homologyι (A : Rep k G) :
    tateH0ToTateZero A ≫ (tateComplex A).homologyι 0
      = (inhomogeneousCochains A).homologyι 0 ≫ tateSnakeSeamOpcycles A := by
  refine (cancel_epi ((inhomogeneousCochains A).homologyπ 0)).1 ?_
  rw [HomologicalComplex.homology_π_ι_assoc,
    (by rfl : (inhomogeneousCochains A).pOpcycles 0
      = ((cochainsFunctor k G).obj A).pOpcycles 0),
    pOpcycles_tateSnakeSeamOpcycles]
  rw [tateH0ToTateZero, tateCohomologyIsoNormQuotient]
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc,
    HomologicalComplex.homologyIsoSc'_inv_ι]
  rw [(by rfl : HomologicalComplex.pOpcycles ((tateComplexFunctor k G).obj A) 0
      = (tateComplex A).pOpcycles 0),
    ← HomologicalComplex.pOpcycles_opcyclesIsoSc'_inv (tateComplex A) (-1) 0 1
      (by simp) (by simp)]
  simp only [← Category.assoc]
  refine (cancel_mono (HomologicalComplex.opcyclesIsoSc' (tateComplex A) (-1) 0 1
    (by simp) (by simp)).inv).2 ?_
  -- Remaining goal (fully re-associated):
  --   (homologyπ_C 0 ≫ cokernel.π (tateH0Norm A) ≫ (cokernelTateToNorm0 A).hom
  --      ≫ (cokernelEpiComp (tateAlpha0 A) N).inv ≫ (cokernel.mapIso …).inv
  --      ≫ (tateSC0 A).homologyIsoCokernelLift.inv) ≫ (tateSC0 A).homologyι
  --     = iCycles_C 0 ≫ (tateSC0 A).pOpcycles
  -- Route for the crux (see task notes): homologyIsoCokernelLift.inv ≫ homologyι
  -- = cokernel.desc (kernel.lift g f) (kernel.ι g ≫ pOpcycles) via
  -- `LeftHomologyData.π_comp_homologyIso_inv` + `homology_π_ι`, then the four
  -- cokernel-iso factors collapse by `cokernel.π_desc`/`cokernel.map` +
  -- `π_comp_cokernelTateToNorm0_hom`.
  simp only [Category.assoc]
  rw [homologyIsoCokernelLift_inv_comp_homologyι]
  simp only [cokernel.mapIso_inv, Limits.cokernelEpiComp_inv, cokernel.map,
    cokernel.π_desc, cokernel.π_desc_assoc,
    Category.assoc, π_comp_cokernelTateToNorm0_hom_assoc]
  rw [homologyπ_H0Iso_tateKer0Iso_inv_kernelι_assoc]

/-- **The `0 → 1` snake-input morphism (cochains → Tate).** For a short exact
sequence `hS` in `Rep k G` with `G` finite, this assembles the four column
morphisms `tateSnakeInputHomL₀`/`tateSnakeInputHomL₁`/`snakeInputHomF2`/
`snakeInputHomL₃` (foundations-16-1 columns 4/3/2/1) into a morphism of snake inputs
`φ : S1.Hom S2` between the degree-`0→1` snake inputs of the cochains complex
(`S1`) and the Tate complex (`S2`). The three commutation squares relate the
columns via the snake-input vertical maps `v₀₁ = natTransHomologyι`,
`v₁₂ = natTransOpCyclesToCycles`, `v₂₃ = natTransHomologyπ`. This `φ` is the
handle `foundations-16-4` uses to prove `tateH0ToTateZero_comp_tateδ` via
`SnakeInput.δ` naturality. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12): the 0→1 snake-input morphism.
noncomputable def tateSnakeInputHom {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    (HomologicalComplex.HomologySequence.snakeInput
        (groupCohomology.map_cochainsFunctor_shortExact hS) 0 1 rfl).Hom
      (HomologicalComplex.HomologySequence.snakeInput
        (TateCohomology.map_tateComplexFunctor_shortExact hS) 0 1 rfl) where
  f₀ := tateSnakeInputHomL₀ hS
  f₁ := tateSnakeInputHomL₁ hS
  f₂ := snakeInputHomF2 hS
  f₃ := snakeInputHomL₃ hS
  comm₀₁ := by
    -- Reduce the `ShortComplex.Hom` equality to its three `τ` components; each is the
    -- per-object seam square `tateH0ToTateZero_comp_homologyι` (v₀₁ = natTransHomologyι).
    apply ShortComplex.hom_ext
    · exact tateH0ToTateZero_comp_homologyι S.X₁
    · exact tateH0ToTateZero_comp_homologyι S.X₂
    · exact tateH0ToTateZero_comp_homologyι S.X₃
  comm₁₂ := by
    apply ShortComplex.hom_ext
    · exact tateSnakeSeam_opcyclesToCycles S.X₁
    · exact tateSnakeSeam_opcyclesToCycles S.X₂
    · exact tateSnakeSeam_opcyclesToCycles S.X₃
  comm₂₃ := by
    apply ShortComplex.hom_ext <;>
      exact tateCyclesIsoPosOne_inv_homologyπ _

attribute [implicit_reducible] tateSnakeInputHom


/-- **Degree-0 homology column of the `0 → 1` snake-input morphism.** The `X₃`
component of the zeroth column `f₀` of `φ = tateSnakeInputHom hS` is the
norm-quotient seam map `tateH0ToTateZero S.X₃ = cokernel.π (tateH0Norm S.X₃) ≫
(tateCohomologyIsoNormQuotient S.X₃).inv`, the surjection `H⁰(G,X₃) ↠ Ĥ⁰(G,X₃)`.
By construction of the column `tateSnakeInputHomL₀` (foundations-16-1-4) this holds
definitionally: homology-at-0 of `tateComplex` is the norm cokernel, and the map
induced from the cochain complex there is exactly the norm-cokernel projection
packaged by `tateH0ToTateZero` via `tateCohomologyIsoNormQuotient`
(`tateCohomology A 0 ≅ cokernel (tateH0Norm A)`). This is the genuinely
nontrivial component identification of Route B (the other columns are isos). -/
-- blueprint.tex foundations:tate-les (Thm. 1.12): degree-0 column of the snake morphism.
theorem tateSnakeInputHom_f₀_τ₃ {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    (tateSnakeInputHom hS).f₀.τ₃ = tateH0ToTateZero S.X₃ :=
  rfl

/-- **Degree-`1` homology column of the `0 → 1` snake-input morphism.** The third
column `f₃` of `tateSnakeInputHom hS`, evaluated on the `X₁` component (`τ₁`),
is exactly the inverse of the positive-range identification
`tateCohomologyIsoGroupCohomology S.X₁ 1 : Ĥ¹(G, X₁) ≅ H¹(G, X₁)`.

By construction `snakeInputHomL₃ hS = S.mapNatTrans (isoGroupCohomology 1).inv`,
so its `τ₁`-component is `((isoGroupCohomology 1).inv).app S.X₁`, and by
`NatIso.app`/`Iso.app` bookkeeping this equals `((isoGroupCohomology 1).app S.X₁).inv`,
which is `(tateCohomologyIsoGroupCohomology S.X₁ 1).inv` by definition. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12): f₃ column = (Ĥ¹ ≅ H¹).inv at X₁.
-- Stated over the sorry-free column `snakeInputHomL₃ hS` (which is defeq to
-- `(tateSnakeInputHom hS).f₃`) so that `#print axioms` stays clean; the
-- `tateSnakeInputHom` wrapper still carries `comm` sorrys (foundations-16-1-5-*).
theorem tateSnakeInputHom_f3_τ₁ {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    (snakeInputHomL₃ hS).τ₁
      = (tateCohomologyIsoGroupCohomology S.X₁ 1).inv := by
  rfl

/-- **Degree-0 seam compatibility of the Tate connecting map.** For a short exact
sequence `hS` in `Rep k G` with `G` finite, the Tate connecting map
`TateCohomology.δ hS 0 : Ĥ⁰(G,X₃) → Ĥ¹(G,X₁)` restricted along the tying surjection
`tateH0ToTateZero X₃ : H⁰(G,X₃) → Ĥ⁰(G,X₃)` agrees with the ordinary degree-0
connecting map `groupCohomology.δ hS 0 1 rfl` transported into Tate cohomology by
the positive-range identification `(tateCohomologyIsoGroupCohomology X₁ 1).inv`.
This is the seam (degree `0 → 1`) analogue of the positive-range compatibility of
`TateCohomology.δ` with `groupCohomology.δ`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12): seam of `δ` at `0 → 1`.
theorem tateH0ToTateZero_comp_tateδ {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    tateH0ToTateZero S.X₃ ≫ TateCohomology.δ hS 0
      = groupCohomology.δ hS 0 1 rfl ≫ (tateCohomologyIsoGroupCohomology S.X₁ 1).inv := by
  -- Naturality of the snake connecting map `δ` along the `0→1` snake-input
  -- morphism `φ = tateSnakeInputHom hS` (Mathlib `SnakeInput.naturality_δ`):
  --   `S1.δ ≫ φ.f₃.τ₁ = φ.f₀.τ₃ ≫ S2.δ`.
  -- Here `S1.δ = groupCohomology.δ hS 0 1 rfl` and `S2.δ = TateCohomology.δ hS 0` (both `rfl`,
  -- unfolding `ShortExact.δ` to the corresponding `snakeInput.δ`), the `f₀` column
  -- gives `φ.f₀.τ₃ = tateH0ToTateZero S.X₃` (foundations-16-2) and the `f₃` column
  -- gives `φ.f₃.τ₁ = (tateCohomologyIsoGroupCohomology S.X₁ 1).inv` (foundations-16-3).
  have h := ShortComplex.SnakeInput.naturality_δ (tateSnakeInputHom hS)
  rw [tateSnakeInputHom_f₀_τ₃ hS,
    show (tateSnakeInputHom hS).f₃.τ₁ = (tateCohomologyIsoGroupCohomology S.X₁ 1).inv from
      tateSnakeInputHom_f3_τ₁ hS] at h
  exact h.symm

/-- The cokernel of the norm `N_G : ℤ_G → ℤᴳ` on the *trivial* `G`-module `ℤ` is
`ℤ/(#G)ℤ = ZMod (#G)`, for an arbitrary **finite** group `G`.  For the trivial
action `ℤ_G = ℤᴳ = ℤ` and the norm is multiplication by `#G`, so
`coker(N_G) = ℤ/(#G)ℤ`.  This is the arithmetic input identifying
`Ĥ⁰(G,ℤ) = ℤᴳ/N_Gℤ` (`tateCohomologyIsoNormQuotient`) with `ZMod (#G)`.

The proof uses no commutativity of `G`, so this single foundations-level
declaration is the source of truth consumed both by the Cyclic periodicity
layer (`groupCohomology.cyclic_H2Z_isCyclic`) and by the Tate–Nakayama invariant
map (`TateCohomology.inv`, at `G = ↥H` for a general subgroup `H`). -/
-- blueprint.tex foundations:tate-def / cyclic:low-degree (Ĥ⁰(G,ℤ) = ℤ/#Gℤ)
noncomputable def cokernelTateH0NormTrivialIsoZMod (G : Type) [Group G] [Finite G] :
    cokernel (tateH0Norm (Rep.trivial ℤ G ℤ)) ≅
      ModuleCat.of ℤ (ZMod (Nat.card G)) := by
  classical
  -- Abbreviations for the trivial `G`-module `ℤ`.
  set A : Rep ℤ G := Rep.trivial ℤ G ℤ with hA
  -- `A_G = ℤ`: the coinvariants of the trivial module are the module itself.
  let hcoinv : A.ρ.Coinvariants ≃ₗ[ℤ] ℤ :=
    LinearEquiv.ofLinearMap
      (Representation.Coinvariants.lift A.ρ LinearMap.id
        (fun g => by ext; simp [Representation.isTrivial_apply]))
      (Representation.Coinvariants.mk A.ρ)
      (by ext; rfl)
      (by ext; rfl)
  -- `Aᴳ = ℤ`: every element of the trivial module is invariant.
  have hinvtop : A.ρ.invariants = ⊤ :=
    Submodule.eq_top_iff'.2 fun v => by
      rw [Representation.mem_invariants]; intro g; simp [Representation.isTrivial_apply]
  let hinv : A.ρ.invariants ≃ₗ[ℤ] ℤ :=
    (LinearEquiv.ofEq _ _ hinvtop).trans Submodule.topEquiv
  -- The norm `N_G` on the trivial module is multiplication by `n = #G`.
  set n : ℕ := Nat.card G with hn
  set mulN : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
    ModuleCat.ofHom ((n : ℤ) • LinearMap.id) with hmulN
  -- The commuting square: `N_G` corresponds to `n • ·` under `A_G ≅ ℤ` and `Aᴳ ≅ ℤ`.
  have hsq : normCoinvariantsToInvariants A ≫ hinv.toModuleIso.hom
      = hcoinv.toModuleIso.hom ≫ mulN := by
    apply Rep.coinvariantsFunctor_hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    have hnorm : A.ρ.norm (1 : ℤ) = (Fintype.card G : ℤ) := by
      change (Rep.trivial ℤ G ℤ).ρ.norm (1 : ℤ) = (Fintype.card G : ℤ)
      simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply,
        Representation.trivial_apply, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
    change A.ρ.norm (1 : ℤ) = (n : ℤ) • (1 : ℤ)
    rw [hnorm, zsmul_eq_mul, mul_one, hn]
    simp [Nat.card_eq_fintype_card]
  -- `cokernel N_G ≅ cokernel (n • ·)`.
  have hcok1 : cokernel (tateH0Norm A)
      ≅ cokernel (normCoinvariantsToInvariants A) :=
    cokernelEpiComp (groupHomology.H0Iso A).hom
        (normCoinvariantsToInvariants A ≫ (groupCohomology.H0Iso A).inv) ≪≫
      cokernel.mapIso _ (normCoinvariantsToInvariants A) (Iso.refl _)
        (groupCohomology.H0Iso A)
        (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.refl_hom,
          Category.id_comp])
  -- `cokernel (n • ·) ≅ ℤ / (n) ≅ ZMod n`.
  have hrange : LinearMap.range (mulN.hom) = Ideal.span {(n : ℤ)} := by
    ext y
    simp only [hmulN, ModuleCat.hom_ofHom, LinearMap.mem_range, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, smul_eq_mul, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨z, by ring⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, by ring⟩
  have hzmod : (ℤ ⧸ LinearMap.range mulN.hom) ≃ₗ[ℤ] ZMod n :=
    (Submodule.quotEquivOfEq _ _ hrange).trans
      (Int.quotientSpanNatEquivZMod n).toIntLinearEquiv
  exact hcok1 ≪≫ cokernel.mapIso _ mulN hcoinv.toModuleIso hinv.toModuleIso hsq ≪≫
    ModuleCat.cokernelIsoRangeQuotient mulN ≪≫ hzmod.toModuleIso

set_option backward.isDefEq.respectTransparency false in
/-- **Value of the trivial-module identification on a norm-quotient class.**  The
iso `cokernelTateH0NormTrivialIsoZMod G : coker N_G ≅ ZMod (#G)` sends the class
`cokernel.π (tateH0Norm _) (H0Iso.inv x)` of an invariant `x ∈ ℤᴳ = ℤ` to the
residue `(x : ℤ) : ZMod (#G)`.  Pure iso-tracing: each `cokernel.π`/quotient map
carries `x` to its residue and `Int.quotientSpanNatEquivZMod` sends `mk a ↦ a`.
This is the arithmetic base case behind the Tate–Nakayama invariant map. -/
-- blueprint.tex foundations:tate-def / tn:cup-delta-gamma (b)
theorem cokernelTateH0NormTrivialIsoZMod_apply (G : Type) [Group G] [Finite G]
    (x : (Rep.trivial ℤ G ℤ).ρ.invariants) :
    (cokernelTateH0NormTrivialIsoZMod G).hom.hom
      (Limits.cokernel.π (tateH0Norm (Rep.trivial ℤ G ℤ))
        ((groupCohomology.H0Iso (Rep.trivial ℤ G ℤ)).inv.hom x))
      = ((x : ℤ) : ZMod (Nat.card G)) := by
  classical
  let hcoinv : (Rep.trivial ℤ G ℤ).ρ.Coinvariants ≃ₗ[ℤ] ℤ :=
    LinearEquiv.ofLinearMap
      (Representation.Coinvariants.lift (Rep.trivial ℤ G ℤ).ρ LinearMap.id
        (fun g => by ext; simp))
      (Representation.Coinvariants.mk (Rep.trivial ℤ G ℤ).ρ)
      (by ext; rfl)
      (by ext; rfl)
  have hinvtop : (Rep.trivial ℤ G ℤ).ρ.invariants = ⊤ :=
    Submodule.eq_top_iff'.2 fun v => by
      rw [Representation.mem_invariants]; intro g; simp
  let hinv : (Rep.trivial ℤ G ℤ).ρ.invariants ≃ₗ[ℤ] ℤ :=
    (LinearEquiv.ofEq _ _ hinvtop).trans Submodule.topEquiv
  have hsq : normCoinvariantsToInvariants (Rep.trivial ℤ G ℤ) ≫ hinv.toModuleIso.hom
      = hcoinv.toModuleIso.hom ≫ ModuleCat.ofHom ((Nat.card G : ℤ) • LinearMap.id) := by
    apply Rep.coinvariantsFunctor_hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    have hnorm : (Rep.trivial ℤ G ℤ).ρ.norm (1 : ℤ) = (Fintype.card G : ℤ) := by
      simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply,
        Representation.trivial_apply, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
    change (Rep.trivial ℤ G ℤ).ρ.norm (1 : ℤ) = (Nat.card G : ℤ) • (1 : ℤ)
    rw [hnorm, zsmul_eq_mul, mul_one]
    simp [Nat.card_eq_fintype_card]
  have hrange : LinearMap.range ((ModuleCat.ofHom ((Nat.card G : ℤ) • LinearMap.id)).hom)
      = Ideal.span {(Nat.card G : ℤ)} := by
    ext y
    simp only [ModuleCat.hom_ofHom, LinearMap.mem_range, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, smul_eq_mul, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨z, by ring⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, by ring⟩
  let hzmod : (ℤ ⧸ LinearMap.range ((ModuleCat.ofHom ((Nat.card G : ℤ) • LinearMap.id)).hom))
      ≃ₗ[ℤ] ZMod (Nat.card G) :=
    (Submodule.quotEquivOfEq _ _ hrange).trans
      (Int.quotientSpanNatEquivZMod (Nat.card G)).toIntLinearEquiv
  have hcomp : Limits.cokernel.π (tateH0Norm (Rep.trivial ℤ G ℤ)) ≫
      (cokernelTateH0NormTrivialIsoZMod G).hom
      = (groupCohomology.H0Iso (Rep.trivial ℤ G ℤ)).hom ≫ hinv.toModuleIso.hom ≫
          Limits.cokernel.π (ModuleCat.ofHom ((Nat.card G : ℤ) • LinearMap.id)) ≫
          (ModuleCat.cokernelIsoRangeQuotient
            (ModuleCat.ofHom ((Nat.card G : ℤ) • LinearMap.id))).hom ≫
          hzmod.toModuleIso.hom := by
    unfold cokernelTateH0NormTrivialIsoZMod tateH0Norm
    simp only [eq_mpr_eq_cast, cast_eq, Iso.trans_hom, Category.assoc,
      Limits.cokernelEpiComp_hom, Limits.cokernel.mapIso_hom, Limits.cokernel.map,
      Limits.cokernel.π_desc_assoc]
    rfl
  rw [← ModuleCat.comp_apply, hcomp]
  -- Evaluate the explicit composite on `H0Iso.inv x`.
  simp only [CategoryTheory.comp_apply, Iso.inv_hom_id_apply]
  rw [ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom_apply]
  -- `hinv ⟨x, _⟩ = (x:ℤ)` (defeq); `hzmod ⟦(x:ℤ)⟧ = ((x:ℤ) : ZMod (#G))`.
  change hzmod (Submodule.Quotient.mk (x : ℤ)) = _
  simp only [hzmod, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  rfl

/-- **The generator `1 ∈ Ĥ⁰(G, ℤ)` maps to `1 ∈ ZMod (#G)`.**  Concretely, the
degree-`0` identification `Ĥ⁰(G,ℤ) = ℤᴳ/N_Gℤ = cokernel (tateH0Norm)` applied to the
class of the invariant `1 ∈ ℤᴳ` (i.e. `cokernel.π (tateH0Norm) (H0Iso⁻¹ ⟨1⟩)`),
followed by the arithmetic identification `cokernelTateH0NormTrivialIsoZMod`
(`ℤᴳ/N_Gℤ ≅ ZMod (#G)`), sends it to `1 ∈ ZMod (#G)`.  This is the normalization
input of the Tate–Nakayama invariant map (`TateCohomology.inv`): the fundamental
class maps to `1`. -/
-- blueprint.tex foundations:tate-def (Ĥ⁰(G,ℤ)=ℤ/#Gℤ sends class of 1 to 1); tn:cup-delta-gamma
theorem cokernelTateH0NormTrivialIsoZMod_hom_π_H0Iso_inv_one
    (G : Type) [Group G] [Finite G] :
    (cokernelTateH0NormTrivialIsoZMod G).hom.hom
        (cokernel.π (tateH0Norm (Rep.trivial ℤ G ℤ))
          ((groupCohomology.H0Iso (Rep.trivial ℤ G ℤ)).inv.hom
            ⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩))
      = (1 : ZMod (Nat.card G)) := by
  rw [cokernelTateH0NormTrivialIsoZMod_apply]
  exact Int.cast_one

/-!
### Degree `-1 → 0` seam: cycles/opcycles isos to the norm kernel/cokernel

The `(-1, 0)` window analogues of `tateCyclesIsoPosOne` / `tateSnakeSeamOpcycles`,
one degree lower.  Since the Tate complex's connecting differential is
`d (-1) 0 = Rep.tateNorm A` (`tateComplex_d_neg_one`), the degree-`(-1)` cycles are
the kernel of the norm and the degree-`0` opcycles are its cokernel; these are the
homology of the two-term norm complex `[A_G →N A^G]` at degrees `-1` and `0`.
-/

-- blueprint.tex foundations:tate-les (Thm. 1.12) / profinite-cohom:tate-les:
-- cycles-at-(-1) seam iso.
/-- **Cycles seam iso at degree `-1`.** The Tate complex's degree-`(-1)` cycles are
the kernel of the connecting differential `d (-1) 0 = Rep.tateNorm A`
(`tateComplex_d_neg_one`), i.e. `kernel (Rep.tateNorm A)` — the cycles of the
two-term norm complex `[A_G →N A^G]` at degree `-1`. Built from the generic
`cyclesIsoSc'` (choosing the `(-2, -1, 0)` slice `tateSC1`) followed by
`ShortComplex.cyclesIsoKernel` and the norm identification `tateSC1_g`. -/
noncomputable def tateCyclesIsoNegOne (A : Rep k G) :
    (tateComplex A).cycles (-1) ≅ kernel (Rep.tateNorm A) :=
  (tateComplex A).cyclesIsoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
    (tateSC1 A).cyclesIsoKernel ≪≫ kernelIsoOfEq (tateSC1_g A)

attribute [implicit_reducible] tateCyclesIsoNegOne

attribute [local implicit_reducible]
    CochainComplex.ConnectData.cochainComplex
    CochainComplex.ConnectData.X in
/-- Compatibility of `tateCyclesIsoNegOne` with the cycles inclusion: the seam iso
followed by `kernel.ι (Rep.tateNorm A)` is the Tate `iCycles (-1)`. Analogue of
`tateCyclesIsoPosOne_inv_iCycles`. -/
lemma tateCyclesIsoNegOne_hom_ι (A : Rep k G) :
    (tateCyclesIsoNegOne A).hom ≫ kernel.ι (Rep.tateNorm A)
      = (tateComplex A).iCycles (-1) := by
  rw [tateCyclesIsoNegOne, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    Category.assoc, kernelIsoOfEq_hom_comp_ι, ShortComplex.cyclesIsoKernel_hom,
    kernel.lift_ι, HomologicalComplex.cyclesIsoSc'_hom_iCycles]

/-- The `d`-form of `tateCyclesIsoNegOne_hom_ι`, phrased with the categorical
differential `(tateComplex A).d (-1) 0` (definitionally `Rep.tateNorm A`) so it
matches the `kernel.map`/`kernel.ι` forms in the naturality proof. -/
lemma tateCyclesIsoNegOne_hom_ι_d (A : Rep k G) :
    (tateCyclesIsoNegOne A).hom ≫ kernel.ι ((tateComplex A).d (-1) 0)
      = (tateComplex A).iCycles (-1) :=
  tateCyclesIsoNegOne_hom_ι A

attribute [local implicit_reducible] CochainComplex.ConnectData.cochainComplex CochainComplex.ConnectData.X CochainComplex.ConnectData.d tateComplexConnectData in
/-- **Naturality of `tateCyclesIsoNegOne`.** For `φ : A ⟶ B`, the degree-`(-1)`
cycles seam iso commutes with `cyclesMap` on the Tate side and `kernel.map` of the
norm on the kernel side. Analogue of `tateCyclesIsoPosOne_inv_naturality`. -/
lemma tateCyclesIsoNegOne_hom_naturality {A B : Rep k G} (φ : A ⟶ B) :
    HomologicalComplex.cyclesMap (tateComplex.map φ) (-1) ≫ (tateCyclesIsoNegOne B).hom
      = (tateCyclesIsoNegOne A).hom ≫
        kernel.map ((tateComplex A).d (-1) 0) ((tateComplex B).d (-1) 0)
          ((tateComplex.map φ).f (-1)) ((tateComplex.map φ).f 0)
          ((tateComplex.map φ).comm (-1) 0).symm := by
  refine (cancel_mono (kernel.ι ((tateComplex B).d (-1) 0))).1 ?_
  rw [Category.assoc, Category.assoc, tateCyclesIsoNegOne_hom_ι_d,
    HomologicalComplex.cyclesMap_i, kernel.lift_ι, ← Category.assoc,
    tateCyclesIsoNegOne_hom_ι_d]

-- blueprint.tex foundations:tate-les (Thm. 1.12) / profinite-cohom:tate-les:
-- opcycles-at-0 seam iso.
/-- **Opcycles seam iso at degree `0`.** The Tate complex's degree-`0` opcycles are
the cokernel of the connecting differential `d (-1) 0 = Rep.tateNorm A`
(`tateComplex_d_neg_one`), i.e. `cokernel (Rep.tateNorm A)` — the opcycles of the
two-term norm complex `[A_G →N A^G]` at degree `0`. Built from the generic
`opcyclesIsoSc'` (choosing the `(-1, 0, 1)` slice `tateSC0`) followed by
`ShortComplex.opcyclesIsoCokernel` and the norm identification `tateSC0_f`.
Analogue of `tateSnakeSeamOpcycles`. -/
noncomputable def tateOpcyclesIsoZero (A : Rep k G) :
    (tateComplex A).opcycles 0 ≅ cokernel (Rep.tateNorm A) :=
  (tateComplex A).opcyclesIsoSc' (-1) 0 1 (by simp) (by simp) ≪≫
    (tateSC0 A).opcyclesIsoCokernel ≪≫ cokernelIsoOfEq (tateSC0_f A)

attribute [implicit_reducible] tateOpcyclesIsoZero

attribute [local implicit_reducible]
    CochainComplex.ConnectData.cochainComplex
    CochainComplex.ConnectData.X in
/-- Compatibility of `tateOpcyclesIsoZero` with the opcycles projection: the Tate
`pOpcycles 0` followed by the seam iso is `cokernel.π (Rep.tateNorm A)`. Analogue
of `pOpcycles_tateSnakeSeamOpcycles`. -/
lemma pOpcycles_tateOpcyclesIsoZero (A : Rep k G) :
    (tateComplex A).pOpcycles 0 ≫ (tateOpcyclesIsoZero A).hom
      = cokernel.π (Rep.tateNorm A) := by
  rw [tateOpcyclesIsoZero, Iso.trans_hom, Iso.trans_hom,
    HomologicalComplex.pOpcycles_opcyclesIsoSc'_hom_assoc,
    ShortComplex.opcyclesIsoCokernel_hom, ShortComplex.p_descOpcycles_assoc,
    π_comp_cokernelIsoOfEq_hom]

attribute [local implicit_reducible] CochainComplex.ConnectData.cochainComplex CochainComplex.ConnectData.X CochainComplex.ConnectData.d tateComplexConnectData in
/-- **Naturality of `tateOpcyclesIsoZero`.** For `φ : A ⟶ B`, the degree-`0`
opcycles seam iso commutes with `opcyclesMap` on the Tate side and `cokernel.map`
of the norm on the cokernel side. -/
lemma tateOpcyclesIsoZero_naturality {A B : Rep k G} (φ : A ⟶ B) :
    HomologicalComplex.opcyclesMap (tateComplex.map φ) 0 ≫ (tateOpcyclesIsoZero B).hom
      = (tateOpcyclesIsoZero A).hom ≫
        cokernel.map ((tateComplex A).d (-1) 0) ((tateComplex B).d (-1) 0)
          ((tateComplex.map φ).f (-1)) ((tateComplex.map φ).f 0)
          ((tateComplex.map φ).comm (-1) 0).symm := by
  refine (cancel_epi ((tateComplex A).pOpcycles 0)).1 ?_
  rw [← Category.assoc, HomologicalComplex.p_opcyclesMap, Category.assoc,
    pOpcycles_tateOpcyclesIsoZero, ← Category.assoc, pOpcycles_tateOpcyclesIsoZero]
  exact (cokernel.π_desc ((tateComplex A).d (-1) 0) _ _).symm

/-!
### Degree `(-1,0)` window: the `opcyclesToCycles` seam-square (snake columns `L₁`/`L₂`)

The `(-1,0)` analogue of `tateSnakeSeam_opcyclesToCycles`, one degree window lower.
Here `HomologicalComplex.opcyclesToCycles (-1) 0 : opcycles (-1) ⟶ cycles 0`
relates the snake-input `L₁ = opcycles (-1)` and `L₂ = cycles 0` columns.  Since
`d (-1) 0 = Rep.tateNorm A` (`tateComplex_d_neg_one`), the degree-`(-1)` opcycles
are `coker d (-2) (-1) ≅ A_G` (`tateCoker0Iso`) and the degree-`0` cycles are
`ker d 0 1 ≅ Aᴳ` (`tateKer0Iso`); the induced `opcyclesToCycles` map is the norm
`normCoinvariantsToInvariants` read through those bridges.
-/

-- blueprint.tex foundations:tate-les (Thm. 1.12): opcycles-at-(-1) seam iso (L₁ column).
/-- **Opcycles seam iso at degree `-1` (snake column `L₁`).** The Tate complex's
degree-`(-1)` opcycles are the cokernel of the differential `d (-2) (-1)`, which
the bridge iso `tateCoker0Iso` identifies with the coinvariants `A_G`. Built from
the generic `opcyclesIsoSc'` (choosing the `(-2, -1, 0)` slice `tateSC1`) followed
by `ShortComplex.opcyclesIsoCokernel` and the bridge `tateCoker0Iso`. -/
noncomputable def tateOpcyclesIsoNegOne (A : Rep k G) :
    (tateComplex A).opcycles (-1) ≅ (Rep.coinvariantsFunctor k G).obj A :=
  (tateComplex A).opcyclesIsoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
    (tateSC1 A).opcyclesIsoCokernel ≪≫ tateCoker0Iso A

attribute [implicit_reducible] tateOpcyclesIsoNegOne

/-- Compatibility of `tateOpcyclesIsoNegOne` with the opcycles projection: the
Tate `pOpcycles (-1)` followed by the seam iso factors through `cokernel.π` and
the bridge `tateCoker0Iso`. -/
@[reassoc]
lemma pOpcycles_tateOpcyclesIsoNegOne (A : Rep k G) :
    (tateComplex A).pOpcycles (-1) ≫ (tateOpcyclesIsoNegOne A).hom
      = cokernel.π (tateSC1 A).f ≫ (tateCoker0Iso A).hom := by
  rw [tateOpcyclesIsoNegOne]
  simp only [Iso.trans_hom, ShortComplex.opcyclesIsoCokernel_hom,
    HomologicalComplex.pOpcycles_opcyclesIsoSc'_hom_assoc,
    ShortComplex.p_descOpcycles_assoc]

-- blueprint.tex foundations:tate-les (Thm. 1.12): value of the (-1) opcycles seam iso.
/-- **`pOpcycles (-1)` through the seam iso, coinvariants form.** The public
consequence of `pOpcycles_tateOpcyclesIsoNegOne` composed with the (private)
bridge value `tateCoker0Iso_pi`: the Tate `pOpcycles (-1)` followed by the seam
iso `tateOpcyclesIsoNegOne` equals `chainsIso₀ ≫ coinvariantsMk`, i.e. the
degree-`(-1)` opcycles projection sends a chain to its coinvariants class. This
exposes the seam iso in `chainsIso₀`/`coinvariantsMk` terms, letting downstream
files (which cannot see the private `tateSC1`/`tateCoker0Iso`) identify the
boundary seam column. -/
@[reassoc]
lemma pOpcycles_tateOpcyclesIsoNegOne_coinvariants (A : Rep k G) :
    (tateComplex A).pOpcycles (-1) ≫ (tateOpcyclesIsoNegOne A).hom
      = (chainsIso₀ A).hom ≫ (Rep.coinvariantsMk k G).app A := by
  rw [pOpcycles_tateOpcyclesIsoNegOne, tateCoker0Iso_pi]

attribute [local implicit_reducible] HomologicalComplex.homologyFunctor tateCohomologyFunctor tateComplexFunctor in
-- blueprint.tex foundations:tate-les (Thm. 1.12): comm₀₁ per-object seam at the (-1,0) window.
/-- **Per-object `comm₀₁` seam square at the `(-1,0)` window.** At each
representation `A`, the degree-`(-1)` tying map `tateNegOneToH0 A : Ĥ⁻¹ → H₀`
followed by the `H₀ ≅ A_G` identification equals the Tate homology→opcycles map
`(tateComplex A).homologyι (-1)` followed by the degree-`(-1)` opcycles seam iso
`tateOpcyclesIsoNegOne A`. Both send a degree-`(-1)` class to its coinvariants
representative in `A_G`. This is the component identity underlying the `comm₀₁`
square of the `(-1,0)` Tate → norm snake-input morphism; combined with the public
`kernelBridgeNegOne_hom_ι` it yields the objectwise `comm₀₁` equation. Proved from
the factored form `tateNegOneToH0_eq` by cancelling the shared bridge iso
`tateCoker0Iso`, then the epi `homologyπ (-1)`, reducing both sides to
`iCycles (-1) ≫ cokernel.π (tateSC1 A).f` via `homologyπ_homologyIsoKernelDesc_hom_ι`,
`cyclesIsoSc'_hom_iCycles`, `homology_π_ι` and `pOpcycles_opcyclesIsoSc'_hom`. -/
lemma tateNegOneToH0_H0Iso_hom (A : Rep k G) :
    tateNegOneToH0 A ≫ (groupHomology.H0Iso A).hom
      = (tateComplex A).homologyι (-1) ≫ (tateOpcyclesIsoNegOne A).hom := by
  rw [tateNegOneToH0_eq, tateOpcyclesIsoNegOne]
  simp only [Iso.trans_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine (cancel_mono (tateCoker0Iso A).inv).1 ?_
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine (cancel_epi ((tateComplex A).homologyπ (-1))).1 ?_
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc, homologyπ_homologyIsoKernelDesc_hom_ι,
    HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc, HomologicalComplex.homology_π_ι_assoc,
    HomologicalComplex.pOpcycles_opcyclesIsoSc'_hom_assoc]
  simp only [ShortComplex.opcyclesIsoCokernel_hom, ShortComplex.p_descOpcycles]

-- blueprint.tex foundations:tate-les (Thm. 1.12): cycles-at-0 seam iso (L₂ column).
/-- **Cycles seam iso at degree `0` (snake column `L₂`).** The Tate complex's
degree-`0` cycles are the kernel of the differential `d 0 1`, which the bridge iso
`tateKer0Iso` identifies with the invariants `Aᴳ`. Built from the generic
`cyclesIsoSc'` (choosing the `(-1, 0, 1)` slice `tateSC0`) followed by
`ShortComplex.cyclesIsoKernel` and the bridge `tateKer0Iso`. -/
noncomputable def tateCyclesIsoZero (A : Rep k G) :
    (tateComplex A).cycles 0 ≅ ModuleCat.of k A.ρ.invariants :=
  (tateComplex A).cyclesIsoSc' (-1) 0 1 (by simp) (by simp) ≪≫
    (tateSC0 A).cyclesIsoKernel ≪≫ tateKer0Iso A

attribute [implicit_reducible] tateCyclesIsoZero

attribute [local implicit_reducible]
    CochainComplex.ConnectData.cochainComplex
    CochainComplex.ConnectData.X in
/-- Compatibility of `tateCyclesIsoZero` with the invariants inclusion: the seam
iso followed by the invariants `subtype` is the Tate `iCycles 0` followed by
`cochainsIso₀`. -/
lemma tateCyclesIsoZero_hom_subtype (A : Rep k G) :
    (tateCyclesIsoZero A).hom ≫ ModuleCat.ofHom A.ρ.invariants.subtype
      = (tateComplex A).iCycles 0 ≫ (cochainsIso₀ A).hom := by
  rw [tateCyclesIsoZero]
  simp only [Iso.trans_hom, Category.assoc, tateKer0Iso_hom_subtype,
    ShortComplex.cyclesIsoKernel_hom, kernel.lift_ι_assoc,
    HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc]

attribute [local implicit_reducible]
    CochainComplex.ConnectData.cochainComplex
    CochainComplex.ConnectData.X in
/-- **The `(-1,0)` `opcyclesToCycles` seam-square (v₁₂ compatibility).** The
exact analogue of `tateSnakeSeam_opcyclesToCycles` one degree window lower: the
degree-`(-1)` opcycles bridge iso, composed with the Tate
`opcyclesToCycles (-1) 0`, equals the norm `normCoinvariantsToInvariants`
composed with the degree-`0` cycles bridge iso. This is the `comm₁₂` square the
`(-1,0)` snake-input morphism needs. -/
lemma tateSnakeSeam_opcyclesToCycles_negOne (A : Rep k G) :
    (tateOpcyclesIsoNegOne A).inv ≫ (tateComplex A).opcyclesToCycles (-1) 0
      = normCoinvariantsToInvariants A ≫ (tateCyclesIsoZero A).inv := by
  have : Mono (ModuleCat.ofHom A.ρ.invariants.subtype) :=
    (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    ← cancel_mono (ModuleCat.ofHom A.ρ.invariants.subtype),
    Category.assoc, tateCyclesIsoZero_hom_subtype, ← Category.assoc,
    HomologicalComplex.opcyclesToCycles_iCycles,
    ← cancel_epi ((tateComplex A).pOpcycles (-1))]
  simp only [Category.assoc, pOpcycles_tateOpcyclesIsoNegOne_assoc,
    reassoc_of% (tateCoker0Iso_pi A)]
  rw [← Category.assoc ((tateComplex A).pOpcycles (-1)),
    HomologicalComplex.p_fromOpcycles, tateComplex_d_neg_one, tateNorm_cochains]
  simp only [normMk_subtype]

/-!
### Horizontal naturality of the `(-1,0)` seam isos (snake columns `L₁`/`L₂`)

The two seam isos `tateOpcyclesIsoNegOne`/`tateCyclesIsoZero` are natural in `A`:
they intertwine the Tate `opcyclesMap`/`cyclesMap` (functorial in `A`) with the
coinvariants/invariants functor maps.  These are the horizontal naturality
squares consumed by the `comm₁₂`/`comm₂₃` fields of the middle columns `f₁`/`f₂`
of the `(-1,0)` Tate → norm-complex snake-input morphism.
-/

attribute [local implicit_reducible]
    CochainComplex.ConnectData.cochainComplex
    CochainComplex.ConnectData.X in
-- blueprint.tex foundations:tate-les (Thm. 1.12): naturality of the `(-1)` opcycles seam iso.
/-- **Naturality of `tateOpcyclesIsoNegOne`.** The bridge iso
`opcycles(-1) ≅ A_G` is natural in `A`: for `φ : A ⟶ B` the square with the Tate
`opcyclesMap` (at degree `-1`) and `(coinvariantsFunctor k G).map φ` commutes.
Reduces by `cancel_epi` on `pOpcycles (-1)` to `p_opcyclesMap`,
`pOpcycles_tateOpcyclesIsoNegOne`, `tateCoker0Iso_naturality` and
`cokernel.π_desc`. -/
lemma tateOpcyclesIsoNegOne_naturality {A B : Rep k G} (φ : A ⟶ B) :
    HomologicalComplex.opcyclesMap (tateComplex.map φ) (-1) ≫ (tateOpcyclesIsoNegOne B).hom
      = (tateOpcyclesIsoNegOne A).hom ≫ (Rep.coinvariantsFunctor k G).map φ := by
  refine (cancel_epi ((tateComplex A).pOpcycles (-1))).1 ?_
  rw [← Category.assoc, HomologicalComplex.p_opcyclesMap, Category.assoc,
    pOpcycles_tateOpcyclesIsoNegOne, tateCoker0Iso_pi,
    reassoc_of% pOpcycles_tateOpcyclesIsoNegOne, reassoc_of% tateCoker0Iso_pi]
  -- erw: `rw` fails on the `≫` objects `(tateSC1 B).X₂` (`sc'`/`shortComplexFunctor'`,
  -- `ConnectData.X`) vs `(inhomogeneousChains B).X 0`; `dsimp only` cannot respell them
  erw [chainsMap_f_0_comp_chainsIso₀_assoc (MonoidHom.id G) φ]
  rw [show φ.toModuleCatHom = (forget₂ (Rep k G) (ModuleCat k)).map φ from rfl,
    (Rep.coinvariantsMk k G).naturality φ]

attribute [local implicit_reducible]
    CochainComplex.ConnectData.cochainComplex
    CochainComplex.ConnectData.X in
-- blueprint.tex foundations:tate-les (Thm. 1.12): naturality of the `0` cycles seam iso.
/-- **Naturality of `tateCyclesIsoZero`.** The bridge iso `cycles(0) ≅ Aᴳ` is
natural in `A`: for `φ : A ⟶ B` the square with the Tate `cyclesMap` (at degree
`0`) and `(invariantsFunctor k G).map φ` commutes.  Proved via `cancel_mono`
against the invariants inclusion, reducing to `cyclesMap_i`,
`tateCyclesIsoZero_hom_subtype` and naturality of `cochainsIso₀`
(`cochainsMap_f_0_comp_cochainsIso₀`). -/
lemma tateCyclesIsoZero_naturality {A B : Rep k G} (φ : A ⟶ B) :
    HomologicalComplex.cyclesMap (tateComplex.map φ) 0 ≫ (tateCyclesIsoZero B).hom
      = (tateCyclesIsoZero A).hom ≫ (Rep.invariantsFunctor k G).map φ := by
  have : Mono (ModuleCat.ofHom B.ρ.invariants.subtype) :=
    (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)
  have hinv : (Rep.invariantsFunctor k G).map φ ≫ ModuleCat.ofHom B.ρ.invariants.subtype
      = ModuleCat.ofHom A.ρ.invariants.subtype ≫ φ.toModuleCatHom := by
    ext x; rfl
  have hstep : (tateComplex.map φ).f 0 ≫ (cochainsIso₀ B).hom
      = (cochainsIso₀ A).hom ≫ φ.toModuleCatHom :=
    cochainsMap_f_0_comp_cochainsIso₀ (MonoidHom.id G) φ
  have hrhs : (tateCyclesIsoZero A).hom ≫ (Rep.invariantsFunctor k G).map φ
        ≫ ModuleCat.ofHom B.ρ.invariants.subtype
      = (tateComplex A).iCycles 0 ≫ (cochainsIso₀ A).hom ≫ φ.toModuleCatHom := by
    rw [hinv, ← Category.assoc, tateCyclesIsoZero_hom_subtype]
    -- erw: `rw` fails on the `≫` object `(tateComplex A).X 0` vs `(inhomogeneousCochains A).X 0`
    -- (`ConnectData.X`)
    rw [Category.assoc]
  rw [← cancel_mono (ModuleCat.ofHom B.ρ.invariants.subtype),
    Category.assoc, tateCyclesIsoZero_hom_subtype, ← Category.assoc,
    HomologicalComplex.cyclesMap_i, Category.assoc]
  rw [hstep]
  exact hrhs.symm

end TateCohomology
