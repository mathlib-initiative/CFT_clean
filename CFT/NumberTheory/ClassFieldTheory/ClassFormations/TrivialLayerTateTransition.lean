/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTransition

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibleFamilyResidual


/-!
# Part 9: the generic change-of-group Tate deflation on trivial/ambient layers

This module builds the *intrinsic* change-of-group Tate deflation
`trivialLayerTateTransition` on the trivial (ambient) packaging of the norm-image
source of `\label{cf:tate-les-lc}`(i) (blueprint.tex ~7440).  It is the generic,
honest change-of-group transition on *trivial* `G/V`- and `G/U`-representations
carried by `G`-invariant ambient submodules `M_V ⊆ M_U ⊆ (A'')^G`, obtained by
transporting the genuine restricted (modified) deflation transition
`restrictedDeflationTransition` (RestrictedDeflationTransition.lean) through a
packaging isomorphism.  It is emphatically *not* the forbidden univNorm conjugate
`univNormSourceIso ∘ univNormFamily.transition ∘ inv`.

## Construction

For `A'' : Rep k G` (level-compact), `V ≤ U` open normal, and `G`-invariant
ambient submodules `M_V ≤ M_U ≤ (A'')^G`:

1. `embedFixed A'' V M hM : M →ₗ[k] Rep.quotientToInvariants A'' V` embeds a `G`-invariant ambient
   submodule `M ⊆ (A'')^G ⊆ (A'')^V` into the fixed layer (a `codRestrict` of
   `M.subtype`, mirroring `normImageToFixed`); its range is `embedImage A'' V M hM`.
2. `embedImage A'' V M hM = range (embedFixed …)` is an invariant submodule of the
   fixed layer (`embedFixed_invt`: the residual action is trivial on
   `G`-invariants), with the norm-transition compatibility
   `SV.map (layerNormTransition h) ≤ SU` (`embedFixed_layerNorm_compat`: on a
   `G`-invariant vector `N_{U/V}(embed_V x) = [U:V] • embed_U x ∈ SU`).
3. `trivialSubrepIso A'' V M hM : Rep.trivial k (G⧸V) M ≅
      Rep.subrepresentation (Rep.quotientToInvariants A'' V) (embedImage …) (embedFixed_invt …)` —
   the generic analogue of `univNormSourceIso`, via `LinearEquiv.ofInjective`.
4. `trivialLayerTateTransition` conjugates `restrictedDeflationTransition` through
   these packaging isos.

## Main definitions / theorems

* `embedFixed`, `embedFixed_coe`, `embedFixed_injective`, `embedImage`,
  `embedFixed_invt`, `embedFixed_layerNorm_compat` — the ambient-invariant →
  fixed-layer embedding and its structural properties.
* `trivialSubrepIso` — the packaging iso.
* `trivialLayerTateTransition` — the generic change-of-group Tate deflation.
* `trivialLayerTateTransition_negOne` / `_neg` — its degree evaluations.
* `trivialLayerTateTransition_map_id` / `_map_comp` — functoriality laws.

## Reuse

Consumes `restrictedDeflationTransition` (+ `_negOne`/`_neg`/`_self`/`_comp`),
`layerNormTransition` (+ `_coe_sum`), `fixedRep_ρ_mk_coe`, `normImageToFixed`
(pattern), `univNormSourceIso` (pattern), `LinearEquiv.ofInjective`,
`Representation.self_norm_apply`, `Rep.trivial`, `Rep.subrepresentation`,
`Rep.mkIso`, `Representation.Equiv.mk`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

section TrivialLayer

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## Embedding a `G`-invariant ambient submodule into a fixed layer -/

/-- **Embedding of a `G`-invariant ambient submodule into the fixed layer.**  For
`M ≤ (A'')^G` (`hM : M ≤ invariants A''.ρ`) we have `M ⊆ (A'')^G ⊆ (A'')^V`, so
`M` embeds `k`-linearly into `Rep.quotientToInvariants A'' V = (A'')^V`.  This is the `codRestrict`
of `M.subtype : M →ₗ[k] A''` into `invariants (A''.ρ.comp V.subtype)` — the
generic analogue of `normImageToFixed`. -/
-- blueprint.tex cf:tate-les-lc(i) (`M ⊆ (A'')^G ⊆ (A'')^V`)
noncomputable def embedFixed (A'' : Rep k G) (V : OpenNormalSubgroup G)
    (M : Submodule k A'') (hM : M ≤ invariants A''.ρ) :
    M →ₗ[k] Rep.quotientToInvariants A'' V.toSubgroup :=
  (M.subtype).codRestrict (invariants (A''.ρ.comp V.toSubgroup.subtype))
    (fun c => (Representation.mem_invariants (A''.ρ.comp V.toSubgroup.subtype)
      (M.subtype c)).mpr
      (fun g => (Representation.mem_invariants A''.ρ (c : A'')).mp (hM c.property)
        (V.toSubgroup.subtype g)))

omit [IsTopologicalGroup G] [CompactSpace G] in
@[simp]
theorem embedFixed_coe (A'' : Rep k G) (V : OpenNormalSubgroup G)
    (M : Submodule k A'') (hM : M ≤ invariants A''.ρ) (c : M) :
    ((embedFixed A'' V M hM c : Rep.quotientToInvariants A'' V.toSubgroup) : A'') =
      (c : A'') := rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- `embedFixed` is injective (a `codRestrict` of the injective subtype). -/
-- blueprint.tex cf:tate-les-lc(i)
theorem embedFixed_injective (A'' : Rep k G) (V : OpenNormalSubgroup G)
    (M : Submodule k A'') (hM : M ≤ invariants A''.ρ) :
    Function.Injective (embedFixed A'' V M hM) := by
  intro a b hab
  apply Subtype.ext
  have := congrArg (fun z : Rep.quotientToInvariants A'' V.toSubgroup => (z : A'')) hab
  rwa [embedFixed_coe, embedFixed_coe] at this

/-- The embedded image `range (embedFixed …)` of a `G`-invariant ambient submodule
`M` inside the fixed layer `(A'')^V`. -/
-- blueprint.tex cf:tate-les-lc(i) (`M ↪ (A'')^V` image)
noncomputable abbrev embedImage (A'' : Rep k G) (V : OpenNormalSubgroup G)
    (M : Submodule k A'') (hM : M ≤ invariants A''.ρ) :
    Submodule k (Rep.quotientToInvariants A'' V.toSubgroup) :=
  LinearMap.range (embedFixed A'' V M hM)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The image `embedImage` is an invariant submodule of the fixed layer: the
residual `G/V`-action is trivial on `G`-invariant vectors
(`Representation.mem_invariants`, `fixedRep_ρ_mk_coe`). -/
-- blueprint.tex cf:tate-les-lc(i) (the residual action is trivial on `G`-invariants)
theorem embedFixed_invt (A'' : Rep k G) (V : OpenNormalSubgroup G)
    (M : Submodule k A'') (hM : M ≤ invariants A''.ρ) :
    ∀ g, (embedImage A'' V M hM)
      ≤ (embedImage A'' V M hM).comap ((Rep.quotientToInvariants A'' V.toSubgroup).ρ g) := by
  intro g
  induction g using QuotientGroup.induction_on with
  | _ g₀ =>
    intro x hx
    rw [Submodule.mem_comap]
    obtain ⟨m, rfl⟩ := LinearMap.mem_range.mp hx
    have hfix : (Rep.quotientToInvariants A'' V.toSubgroup).ρ (QuotientGroup.mk g₀)
        (embedFixed A'' V M hM m) = embedFixed A'' V M hM m := by
      apply Subtype.ext
      rw [fixedRep_ρ_mk_coe, embedFixed_coe]
      exact (Representation.mem_invariants A''.ρ (m : A'')).mp (hM m.property) g₀
    rw [hfix]
    exact LinearMap.mem_range_self _ _

/-- **Norm-transition compatibility on the embedded layers.**  For `V ≤ U`,
`M_V ≤ M_U ≤ (A'')^G`, the finite-layer norm transition sends
`SV = embedImage A'' V M_V` into `SU = embedImage A'' U M_U`: on a `G`-invariant
vector `x ∈ M_V`, `N_{U/V}(embed_V x) = [U:V] • embed_U x`, which lies in `SU`
because `x ∈ M_V ⊆ M_U` and `SU` is a `k`-submodule (closed under `nsmul`). -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{U/V}(embed_V x) = [U:V] • embed_U x ∈ SU`)
theorem embedFixed_layerNorm_compat {A'' : Rep k G} {V U : OpenNormalSubgroup G}
    (h : V ≤ U) (M_V M_U : Submodule k A'') (hMV : M_V ≤ invariants A''.ρ)
    (hMU : M_U ≤ invariants A''.ρ) (hM : M_V ≤ M_U) :
    (embedImage A'' V M_V hMV).map (layerNormTransition (A := A'') h)
      ≤ embedImage A'' U M_U hMU := by
  rintro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨m, rfl⟩ := LinearMap.mem_range.mp hy
  -- `x = layerNormTransition h (embed_V m)`; we show it equals `card • embed_U m ∈ SU`.
  set card := Fintype.card (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) with hcard
  -- `embed_V m` is fixed by every `A''.ρ g` (it is `G`-invariant).
  have hm_inv : ∀ g : G,
      A''.ρ g ((embedFixed A'' V M_V hMV m : Rep.quotientToInvariants A'' V.toSubgroup) : A'')
        = ((embedFixed A'' V M_V hMV m : Rep.quotientToInvariants A'' V.toSubgroup) : A'') := by
    intro g
    rw [embedFixed_coe]
    exact (Representation.mem_invariants A''.ρ (m : A'')).mp (hMV m.property) g
  -- The norm transition of a fixed vector is `card` times it (underlying value).
  have hval : layerNormTransition (A := A'') h (embedFixed A'' V M_V hMV m)
      = embedFixed A'' U M_U hMU (card • ⟨(m : A''), hM m.property⟩) := by
    apply Subtype.ext
    have : SMulMemClass (Submodule k A'') ℕ A'' := AddSubmonoidClass.nsmulMemClass
    rw [layerNormTransition_coe_sum]
    simp only [hm_inv, Finset.sum_const, Finset.card_univ, ← hcard]
    rw [embedFixed_coe, embedFixed_coe, SetLike.val_smul]
  rw [hval]
  exact LinearMap.mem_range_self _ _

/-! ## The packaging iso and the generic Tate deflation -/

/-- **The packaging iso** identifying the trivial `G/V`-representation on a
`G`-invariant ambient submodule `M` with the restricted subrepresentation
`Rep.subrepresentation (Rep.quotientToInvariants A'' V) (embedImage …)` (whose action is trivial
on the embedded, `G`-invariant vectors).  Generic analogue of `univNormSourceIso`,
via `LinearEquiv.ofInjective (embedFixed …)`. -/
-- blueprint.tex cf:tate-les-lc(i) (trivial layer ≅ restricted subrep on `(A'')^V`)
noncomputable def trivialSubrepIso (A'' : Rep k G) (V : OpenNormalSubgroup G)
    (M : Submodule k A'') (hM : M ≤ invariants A''.ρ) :
    Rep.trivial k (G ⧸ V.toSubgroup) M ≅
      Rep.subrepresentation (Rep.quotientToInvariants A'' V.toSubgroup)
        (embedImage A'' V M hM) (embedFixed_invt A'' V M hM) :=
  Rep.mkIso <| Representation.Equiv.mk
    (LinearEquiv.ofInjective (embedFixed A'' V M hM) (embedFixed_injective A'' V M hM)) <| by
    intro g
    refine LinearMap.ext fun x => ?_
    apply Subtype.ext
    apply Subtype.ext
    -- Source action is trivial; the target action fixes the embedded (`G`-invariant)
    -- vector.  Both sides coerce to `embed_V x ∈ (A'')^V`.
    induction g using QuotientGroup.induction_on with
    | _ g₀ =>
      simp only [LinearMap.comp_apply, Representation.trivial_apply,
        Representation.subrepresentation_apply, LinearMap.coe_restrict_apply]
      exact ((Representation.mem_invariants A''.ρ (x : A'')).mp (hM x.property) g₀).symm

variable {A'' : Rep k G} {V U : OpenNormalSubgroup G} (h : V ≤ U)
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]

/-- **The generic change-of-group Tate deflation on trivial/ambient layers**
(`\label{cf:tate-les-lc}`(i)).  For `V ≤ U` open normal, `n ≤ -1`, and
`G`-invariant ambient submodules `M_V ≤ M_U ≤ (A'')^G` along a coefficient
inclusion `hM : M_V ≤ M_U`, the intrinsic Tate deflation

  `Θⁿ(Rep.trivial k (G⧸V) M_V) ⟶ Θⁿ(Rep.trivial k (G⧸U) M_U)`

obtained by transporting the genuine restricted (modified) deflation transition
`restrictedDeflationTransition` (on the fixed-layer submodules
`SV = embedImage A'' V M_V`, `SU = embedImage A'' U M_U`) through the packaging
isos `trivialSubrepIso`.  This is the honest intrinsic deflation — distinct from
the forbidden univNorm conjugate. -/
-- blueprint.tex cf:tate-les-lc(i) (generic trivial-layer Tate deflation, n ≤ -1)
noncomputable def trivialLayerTateTransition (M_V M_U : Submodule k A'')
    (hMV : M_V ≤ invariants A''.ρ) (hMU : M_U ≤ invariants A''.ρ) (hM : M_V ≤ M_U)
    (n : ℤ) (hn : n ≤ -1) :
    (tateCohomologyFunctor n).obj (Rep.trivial k (G ⧸ V.toSubgroup) M_V) ⟶
      (tateCohomologyFunctor n).obj (Rep.trivial k (G ⧸ U.toSubgroup) M_U) :=
  (tateCohomologyFunctor n).map (trivialSubrepIso A'' V M_V hMV).hom
    ≫ restrictedDeflationTransition h (embedImage A'' V M_V hMV) (embedImage A'' U M_U hMU)
        (embedFixed_invt A'' V M_V hMV) (embedFixed_invt A'' U M_U hMU)
        (embedFixed_layerNorm_compat h M_V M_U hMV hMU hM) n hn
    ≫ (tateCohomologyFunctor n).map (trivialSubrepIso A'' U M_U hMU).inv

/-- Evaluation of `trivialLayerTateTransition` at degree `-1`: the middle leg is
`restrictedDeflationTateNegOne`. -/
-- blueprint.tex cf:tate-les-lc(i) (trivial-layer Tate deflation at n = -1)
theorem trivialLayerTateTransition_negOne (M_V M_U : Submodule k A'')
    (hMV : M_V ≤ invariants A''.ρ) (hMU : M_U ≤ invariants A''.ρ) (hM : M_V ≤ M_U)
    (hn : (-1 : ℤ) ≤ -1) :
    trivialLayerTateTransition h M_V M_U hMV hMU hM (-1) hn
      = (tateCohomologyFunctor (-1)).map (trivialSubrepIso A'' V M_V hMV).hom
        ≫ restrictedDeflationTateNegOne h (embedImage A'' V M_V hMV) (embedImage A'' U M_U hMU)
            (embedFixed_invt A'' V M_V hMV) (embedFixed_invt A'' U M_U hMU)
            (embedFixed_layerNorm_compat h M_V M_U hMV hMU hM)
        ≫ (tateCohomologyFunctor (-1)).map
            (trivialSubrepIso A'' U M_U hMU).inv := by
  rw [trivialLayerTateTransition, restrictedDeflationTransition_negOne]

/-- Evaluation of `trivialLayerTateTransition` at degree `n ≤ -2`: the middle leg
is `restrictedDeflationTateNeg`. -/
-- blueprint.tex cf:tate-les-lc(i) (trivial-layer Tate deflation at n ≤ -2)
theorem trivialLayerTateTransition_neg (M_V M_U : Submodule k A'')
    (hMV : M_V ≤ invariants A''.ρ) (hMU : M_U ≤ invariants A''.ρ) (hM : M_V ≤ M_U)
    (n : ℤ) (hn : n ≤ -1) (hn2 : n ≤ -2) :
    trivialLayerTateTransition h M_V M_U hMV hMU hM n hn
      = (tateCohomologyFunctor n).map (trivialSubrepIso A'' V M_V hMV).hom
        ≫ restrictedDeflationTateNeg h (embedImage A'' V M_V hMV) (embedImage A'' U M_U hMU)
            (embedFixed_invt A'' V M_V hMV) (embedFixed_invt A'' U M_U hMU)
            (embedFixed_layerNorm_compat h M_V M_U hMV hMU hM) n hn2
        ≫ (tateCohomologyFunctor n).map (trivialSubrepIso A'' U M_U hMU).inv := by
  rw [trivialLayerTateTransition, restrictedDeflationTransition_neg _ _ _ _ _ _ _ hn hn2]

end TrivialLayer

section Laws

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A'' : Rep k G}

/-- **Identity/`map_id` law** for the generic trivial-layer Tate deflation: the
transition along `V ≤ V` (same coefficient module) is the identity.  Assembled
from `restrictedDeflationTransition_self` and `Iso.hom_inv_id` on the packaging
isos.  Proof deferred to `class-formations-2-1-3-1-2-2-1-2-1-1-1-2-1-1-1`. -/
-- blueprint.tex cf:tate-les-lc(i) (trivial-layer Tate deflation, identity/map_id)
theorem trivialLayerTateTransition_map_id {U : OpenNormalSubgroup G}
    [Finite ↥(quotOfQuot U.toSubgroup U.toSubgroup)]
    (M : Submodule k A'') (hM : M ≤ invariants A''.ρ)
    (n : ℤ) (hn : n ≤ -1) :
    trivialLayerTateTransition (le_refl U) M M hM hM (le_refl M) n hn
      = 𝟙 ((tateCohomologyFunctor n).obj
          (Rep.trivial k (G ⧸ U.toSubgroup) M)) := by
  rw [trivialLayerTateTransition, restrictedDeflationTransition_self,
    Category.id_comp, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]

/-- **Composition/`map_comp` law** for the generic trivial-layer Tate deflation:
deflating `G/V → G/U → G/W` equals the one-step deflation `G/V → G/W`.  Assembled
from `restrictedDeflationTransition_comp` and cancellation of the intermediate
packaging iso `Iso.inv_hom_id`.  Proof deferred to
`class-formations-2-1-3-1-2-2-1-2-1-1-1-2-1-1-1`. -/
-- blueprint.tex cf:tate-les-lc(i) (trivial-layer Tate deflation, composition/map_comp)
theorem trivialLayerTateTransition_map_comp {V U W : OpenNormalSubgroup G}
    (hVU : V ≤ U) (hUW : U ≤ W)
    [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
    [Finite ↥(quotOfQuot U.toSubgroup W.toSubgroup)]
    [Finite ↥(quotOfQuot V.toSubgroup W.toSubgroup)]
    (M_V M_U M_W : Submodule k A'')
    (hMV : M_V ≤ invariants A''.ρ) (hMU : M_U ≤ invariants A''.ρ)
    (hMW : M_W ≤ invariants A''.ρ) (hVUm : M_V ≤ M_U) (hUWm : M_U ≤ M_W)
    (n : ℤ) (hn : n ≤ -1) :
    trivialLayerTateTransition hVU M_V M_U hMV hMU hVUm n hn
        ≫ trivialLayerTateTransition hUW M_U M_W hMU hMW hUWm n hn
      = trivialLayerTateTransition (hVU.trans hUW) M_V M_W hMV hMW (hVUm.trans hUWm) n hn := by
  rw [trivialLayerTateTransition, trivialLayerTateTransition, trivialLayerTateTransition]
  -- the intermediate packaging iso cancels
  have hmid : (tateCohomologyFunctor n).map (trivialSubrepIso A'' U M_U hMU).inv
      ≫ (tateCohomologyFunctor n).map (trivialSubrepIso A'' U M_U hMU).hom
        = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  simp only [Category.assoc]
  rw [← Category.assoc ((tateCohomologyFunctor n).map
        (trivialSubrepIso A'' U M_U hMU).inv), hmid, Category.id_comp,
    ← Category.assoc (restrictedDeflationTransition hVU (embedImage A'' V M_V hMV)
        (embedImage A'' U M_U hMU) (embedFixed_invt A'' V M_V hMV)
        (embedFixed_invt A'' U M_U hMU)
        (embedFixed_layerNorm_compat hVU M_V M_U hMV hMU hVUm) n hn),
    restrictedDeflationTransition_comp hVU hUW (embedImage A'' V M_V hMV)
      (embedImage A'' U M_U hMU) (embedImage A'' W M_W hMW) (embedFixed_invt A'' V M_V hMV)
      (embedFixed_invt A'' U M_U hMU) (embedFixed_invt A'' W M_W hMW)
      (embedFixed_layerNorm_compat hVU M_V M_U hMV hMU hVUm)
      (embedFixed_layerNorm_compat hUW M_U M_W hMU hMW hUWm)
      (embedFixed_layerNorm_compat (hVU.trans hUW) M_V M_W hMV hMW (hVUm.trans hUWm)) n hn]

end Laws

end ClassFieldTheory
