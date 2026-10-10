/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CtsDeltaWholeGroup


/-!
# Positive-factor continuous-cocycle representative bundle
(task `dual-5-2-2-4-3-compat-lc-3-3-1-2-1`)

For a short exact sequence `S : 0 → A' → A → A'' → 0` of **discrete** `G`-modules
(`G` profinite) and degree `1 ≤ m`, every class `ahat` of `tateProfinite S.X₃ m`
(taken at the `Ab`-level, matching child A's `toAb` convention) is represented by
a bundle `(z'', z, x)` of continuous inhomogeneous cochains:

* a continuous `m.toNat`-cocycle `z'' ∈ Cᵐ(G, A'')` whose `contClass` transports
  to `ahat` along `tateProfiniteContCohomologyIso.inv`;
* a continuous lift `z ∈ Cᵐ(G, A)` with `g ∘ z = z''`
  (`contCochainPost_surjective`, needing only surjectivity of `S.g` and
  discreteness of `A` — **no** `U`-invariant / layer SES);
* a continuous `(m+1)`-cochain `x ∈ C^{m+1}(G, A')` with `f ∘ x = ∂z` and `∂x = 0`
  (degreewise exactness of `inhomogCtsSES`).

This is exactly the input tuple consumed by child A's
`tateProfiniteδPosDisc_contClass` (`CtsDeltaWholeGroup.lean`), so a B-descend
step can feed the output of `tateProfinite_posDisc_contRepr` straight into it.

Faithful to blueprint `profinite-cup:cts-delta` (a)/(b). **No `U`-invariant /
layer SES** is used for `S`.

## Route

1. **Class → continuous cocycle `z''`.** Transport `ahat` to `contCohomology`
   via `tateProfiniteContCohomologyIso.hom`; `homologyπ` is epi, so its underlying
   map is surjective, yielding a cycle `c`.  Set `z'' := iCycles c`; then
   `contClass … z'' = homologyπ (cyclesMk z'')` recovers the transported class,
   and `iso.inv (…) = ahat`.  (Mirrors the `groupCohomology.π` / `iCocycles` /
   `cyclesMk` extraction in `ClassFormations/DeflationCupProjection.lean`, adapted
   to `contCochainComplex` and child A's `contClass`.)
2. **Continuous lift `z`.** `contCochainPost_surjective S.g …` applied to `z''`.
3. **`x` from degreewise exactness.** `∂z` is killed by `g_*` (chain map + `z''`
   cocycle), so lands in `range f_*` by degreewise exactness of `inhomogCtsSES`;
   the cocycle condition `∂x = 0` is `ShortExact.d_eq_zero_of_f_eq_d_apply`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep
open ContinuousCohomology

namespace ContinuousCohomology

universe u

variable {k : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (S : ShortComplex (Rep k G))

/-- Abbreviation for the concrete-category forgetful functor `ModuleCat k ⥤ Ab`,
definitionally equal to child A's (private) `toAb`. -/
noncomputable abbrev toAb := forget₂ (ModuleCat k) AddCommGrpCat

omit [TopologicalSpace k] [DiscreteTopology k] [TotallyDisconnectedSpace G] in
/-- **Class → continuous cocycle** (route step 1 of `tateProfinite_posDisc_contRepr`).
For a discrete `G`-module `M` and `1 ≤ m`, every class `ahat` of `tateProfinite M m`
(`Ab`-level) is `tateProfiniteContCohomologyIso.inv` of the `contClass` of a continuous
`m.toNat`-cocycle `z''`. -/
-- blueprint.tex profinite-cup:cts-delta (a) (class of a continuous cocycle representative)
theorem exists_contCocycle_tateProfinite (M : Rep k G) (hM : IsDiscrete M) (m : ℤ)
    (hm : 1 ≤ m) (hmn : m.toNat + 1 = (m + 1).toNat)
    (ahat : (toAb (k := k)).obj (tateProfinite M m)) :
    ∃ (z'' : contCochainSubmodule M m.toNat)
      (hz'' : (toAb (k := k)).map
        ((contCochainComplex M).d m.toNat (m + 1).toNat) z'' = 0),
      ahat = (tateProfiniteContCohomologyIso M hM m hm).inv.hom
               (contClass M m.toNat (m + 1).toNat hmn z'' hz'') := by
  -- `homologyπ` is epi, hence surjective on underlying sets: pick a cycle `c`.
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective
    ((contCochainComplex M).homologyπ m.toNat)).1 inferInstance
      ((tateProfiniteContCohomologyIso M hM m hm).hom.hom ahat)
  -- its underlying cochain `iCycles c` is a cocycle,
  have hz'' : (toAb (k := k)).map ((contCochainComplex M).d m.toNat (m + 1).toNat)
      (((contCochainComplex M).iCycles m.toNat).hom c) = 0 := by
    rw [ModuleCat.forget₂_map, AddCommGrpCat.ofHom_apply, AddMonoidHom.coe_ofClass,
      ← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.iCycles_d,
      ModuleCat.hom_zero, LinearMap.zero_apply]
  refine ⟨_, hz'', ?_⟩
  -- and `cyclesMk (iCycles c) = c`, since `iCycles` is mono.
  have hcyc : (contCochainComplex M).cyclesMk _ (m + 1).toNat
      ((ComplexShape.up ℕ).next_eq' hmn) hz'' = c := by
    apply (ModuleCat.mono_iff_injective ((contCochainComplex M).iCycles m.toNat)).1
      inferInstance
    have hmk := (contCochainComplex M).i_cyclesMk _ (m + 1).toNat
      ((ComplexShape.up ℕ).next_eq' hmn) hz''
    rwa [ModuleCat.forget₂_map, AddCommGrpCat.ofHom_apply, AddMonoidHom.coe_ofClass] at hmk
  rw [contClass, hcyc, ModuleCat.forget₂_map, AddCommGrpCat.ofHom_apply,
    AddMonoidHom.coe_ofClass, hc, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    Iso.hom_inv_id, ModuleCat.hom_id, LinearMap.id_apply]

/-- **`x` from degreewise exactness** (route step 3 of `tateProfinite_posDisc_contRepr`).
For `S` short exact of discrete `G`-modules, a continuous cochain `z ∈ Cⁱ(G, S.X₂)`
lifting a continuous cocycle `z''` along `S.g` has `∂z = f ∘ x` for a continuous
`j`-cocycle `x ∈ Cʲ(G, S.X₁)`. -/
-- blueprint.tex profinite-cup:cts-delta (b) (the `S.X₁`-cocycle `x` with `f ∘ x = ∂z`)
theorem exists_contCocycle_f_eq_d (hSE : S.ShortExact) (hd₁ : IsDiscrete S.X₁)
    (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃) (i j : ℕ)
    (z'' : contCochainSubmodule S.X₃ i)
    (hz'' : (toAb (k := k)).map ((contCochainComplex S.X₃).d i j) z'' = 0)
    (z : contCochainSubmodule S.X₂ i) (hlift : ∀ g, S.g.hom (z.val g) = z''.val g) :
    ∃ x : contCochainSubmodule S.X₁ j,
      (∀ g, S.f.hom (x.val g) = (((contCochainComplex S.X₂).d i j).hom z).val g) ∧
      (toAb (k := k)).map ((contCochainComplex S.X₁).d j (j + 1)) x = 0 := by
  have hSE' := inhomogCtsSES_shortExact S hSE hd₁ hd₂ hd₃
  -- degreewise exactness at degree `j`
  have hexact : Function.Exact ⇑((inhomogCtsSES S).f.f j).hom
      ⇑((inhomogCtsSES S).g.f j).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hSE' j).exact
  -- `g_*(z) = z''`
  have hgz : ((inhomogCtsSES S).g.f i).hom z = z'' :=
    Subtype.ext (funext fun g => (contCochainComplexMap_f_apply _ _ _ _ _ _).trans (hlift g))
  -- `g_*(∂z) = 0`: the chain map commutes with `d`, and `z''` is a cocycle
  have hgdz : ((inhomogCtsSES S).g.f j).hom (((contCochainComplex S.X₂).d i j).hom z) = 0 := by
    rw [ModuleCat.forget₂_map, AddCommGrpCat.ofHom_apply, AddMonoidHom.coe_ofClass] at hz''
    have hcomm : (contCochainComplex S.X₂).d i j ≫ (inhomogCtsSES S).g.f j =
        (inhomogCtsSES S).g.f i ≫ (contCochainComplex S.X₃).d i j :=
      ((inhomogCtsSES S).g.comm i j).symm
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, hcomm,
      ModuleCat.hom_comp, LinearMap.comp_apply, hgz]
    exact hz''
  obtain ⟨x, hx⟩ := (hexact _).mp hgdz
  have hfx : ∀ g, S.f.hom (x.val g) = (((contCochainComplex S.X₂).d i j).hom z).val g :=
    fun g => (contCochainComplexMap_f_apply _ _ _ _ _ _).symm.trans (congrArg (·.val g) hx)
  refine ⟨x, hfx, hSE'.d_eq_zero_of_f_eq_d_apply i j z x ?_ (j + 1)⟩
  rw [ModuleCat.forget₂_map, AddCommGrpCat.ofHom_apply, AddMonoidHom.coe_ofClass,
    ModuleCat.forget₂_map, AddCommGrpCat.ofHom_apply, AddMonoidHom.coe_ofClass]
  exact hx

/-- **Positive-factor continuous-cocycle representative bundle**
(`profinite-cup:cts-delta` (a)/(b)).

For `S` short exact of discrete `G`-modules and degree `1 ≤ m`, any class `ahat`
of `tateProfinite S.X₃ m` (`Ab`-level) has a continuous cocycle representative
`(z'', z, x)` with `z` lifting `z''` along `S.g` and `f ∘ x = ∂z`, satisfying
`ahat = tateProfiniteContCohomologyIso.inv (contClass z'')`.  This is exactly the
input tuple of `tateProfiniteδPosDisc_contClass`. -/
-- blueprint.tex profinite-cup:cts-delta (a)/(b) (continuous-cocycle representative bundle)
theorem tateProfinite_posDisc_contRepr (hSE : S.ShortExact) (hd₁ : IsDiscrete S.X₁)
    (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃) (m : ℤ) (hm : 1 ≤ m)
    (hmn : m.toNat + 1 = (m + 1).toNat)
    (ahat : (toAb (k := k)).obj (tateProfinite S.X₃ m)) :
    ∃ (z'' : contCochainSubmodule S.X₃ m.toNat)
      (hz'' : (toAb (k := k)).map
        ((contCochainComplex S.X₃).d m.toNat (m + 1).toNat) z'' = 0)
      (z : contCochainSubmodule S.X₂ m.toNat)
      (_hlift : ∀ g, S.g.hom (z.val g) = z''.val g)
      (x : contCochainSubmodule S.X₁ (m + 1).toNat)
      (_hx : ∀ g, S.f.hom (x.val g) =
        (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val g)
      (_hxv : (toAb (k := k)).map
        ((contCochainComplex S.X₁).d (m + 1).toNat ((m + 1).toNat + 1)) x = 0),
      ahat = (tateProfiniteContCohomologyIso S.X₃ hd₃ m hm).inv.hom
               (contClass S.X₃ m.toNat (m + 1).toNat hmn z'' hz'') := by
  -- Step 1: class → continuous cocycle `z''`.
  obtain ⟨z'', hz'', hahat⟩ := exists_contCocycle_tateProfinite S.X₃ hd₃ m hm hmn ahat
  -- Step 2: continuous lift `z` along `S.g`.
  have hgsurj : Function.Surjective S.g.hom.toLinearMap := by
    rw [← Representation.IntertwiningMap.ofClass_eq_toLinearMap]
    exact (Rep.epi_iff_surjective S.g).1 hSE.epi_g
  obtain ⟨z, hz⟩ := contCochainPost_surjective S.g hgsurj hd₂ m.toNat z''
  have hlift : ∀ g, S.g.hom (z.val g) = z''.val g := fun g => by
    rw [← hz, contCochainPost_val]; rfl
  -- Step 3: `x` from degreewise exactness.
  obtain ⟨x, hx, hxv⟩ := exists_contCocycle_f_eq_d S hSE hd₁ hd₂ hd₃ _ _ z'' hz'' z hlift
  exact ⟨z'', hz'', z, hlift, x, hx, hxv, hahat⟩

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- Continuity witness of a continuous cochain at a *finer* layer `W ≤ U`:
coset-constancy and value-fixedness pass to any smaller open normal subgroup. -/
private lemma isContinuousCochain_mono {M : Rep k G} {n : ℕ}
    {f : (Fin n → G) → M} {U W : OpenNormalSubgroup G} (hWU : W ≤ U)
    (hc : ∀ (σ u : Fin n → G), (∀ i, u i ∈ U) → f (σ * u) = f σ)
    (hv : ∀ (σ : Fin n → G) (g : G), g ∈ U → M.ρ g (f σ) = f σ) :
    (∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → f (σ * u) = f σ) ∧
    (∀ (σ : Fin n → G) (g : G), g ∈ W → M.ρ g (f σ) = f σ) :=
  ⟨fun σ u hu => hc σ u fun i => hWU (hu i),
    fun σ g hg => hv σ g (hWU hg)⟩

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **Common representative layer for the positive bundle** (`(v'-β)` layer choice
of `prop:profinite-cup-compat`, `profinite-cup:cts-delta`).

Given the positive representatives `z, ∂z ∈ Cᵐ,ᵐ⁺¹(G, S.X₂)` and
`x ∈ Cᵐ⁺¹(G, S.X₁)` (as continuous cochains) together with the deflation layer
`U_α` of the negative factor, there is a single **open normal `W ≤ U_α`**
witnessing continuity of all three simultaneously: each is constant on
`W`-cosets and takes `W`-fixed values (so `z, ∂z` are `(S.X₂)^W`-valued and `x`
is `(S.X₁)^W`-valued at level `W`).

Proof route step 1 of the combining lemma: each continuous cochain carries its
own open-normal continuity witness (`contCochainSubmodule.property`,
`profinite-cohom:colim` finite-image factoring); take the meet with `U_α` (an
intersection of open normal subgroups is open normal — `SemilatticeInf` on
`OpenNormalSubgroup G`) and push each witness down to it via
`isContinuousCochain_mono`. **No `W`-invariant short exact sequence for `S` is
constructed** — `W` only names representatives. -/
-- blueprint.tex profinite-cup:cts-delta / prop:profinite-cup-compat (v'-β) (common finer layer `W`)
theorem exists_posBundle_commonLayer (U_α : OpenNormalSubgroup G) {a b : ℕ}
    (z : contCochainSubmodule S.X₂ a) (dz : contCochainSubmodule S.X₂ b)
    (x : contCochainSubmodule S.X₁ b) :
    ∃ W : OpenNormalSubgroup G, W ≤ U_α ∧
      ((∀ (σ u : Fin a → G), (∀ i, u i ∈ W) → z.val (σ * u) = z.val σ) ∧
        ∀ (σ : Fin a → G) (g : G), g ∈ W → S.X₂.ρ g (z.val σ) = z.val σ) ∧
      ((∀ (σ u : Fin b → G), (∀ i, u i ∈ W) → dz.val (σ * u) = dz.val σ) ∧
        ∀ (σ : Fin b → G) (g : G), g ∈ W → S.X₂.ρ g (dz.val σ) = dz.val σ) ∧
      ((∀ (σ u : Fin b → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ) ∧
        ∀ (σ : Fin b → G) (g : G), g ∈ W → S.X₁.ρ g (x.val σ) = x.val σ) := by
  obtain ⟨Uz, hcz, hvz⟩ := z.property
  obtain ⟨Ud, hcd, hvd⟩ := dz.property
  obtain ⟨Ux, hcx, hvx⟩ := x.property
  refine ⟨U_α ⊓ Uz ⊓ Ud ⊓ Ux, ?_, ?_, ?_, ?_⟩
  · exact inf_le_left.trans (inf_le_left.trans inf_le_left)
  · exact isContinuousCochain_mono
      (inf_le_left.trans (inf_le_left.trans inf_le_right)) hcz hvz
  · exact isContinuousCochain_mono (inf_le_left.trans inf_le_right) hcd hvd
  · exact isContinuousCochain_mono inf_le_right hcx hvx

end ContinuousCohomology
