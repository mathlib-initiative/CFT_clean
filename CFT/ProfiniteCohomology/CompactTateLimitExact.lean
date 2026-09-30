/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.Topology.Category.TopCat.Limits.Konig
import Mathlib.Topology.Algebra.Monoid
import CFT.ProfiniteCohomology.TateLimitExact

/-!
# Cofiltered-limit exactness of termwise-*compact* short complexes of ℤ-modules

This is the **compact-group analogue** of
`CFT.ProfiniteCohomology.shortComplex_limit_exact`
(`CFT/ProfiniteCohomology/TateLimitExact.lean`), which required termwise
**finiteness** of the left diagram.  The Tate cohomology layers `Θⁱ(G/U, A^U)`
occurring in the flexibility isomorphism (blueprint.tex `cf:flexibility`) are
**compact Hausdorff** (via `CFT.ClassFormations.IsLevelCompact`) but not finite
in general, so the finite version does not apply.

The Mittag-Leffler / Kőnig step is upgraded from
`nonempty_sections_of_finite_cofiltered_system` to the topological Kőnig lemma
`TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system`
(`Mathlib/Topology/Category/TopCat/Limits/Konig.lean`): a cofiltered system of
nonempty compact Hausdorff spaces has a nonempty limit.

Everything is Tate-independent: the topology, compactness, Hausdorffness and
continuity data are passed as explicit hypotheses, so the result can be
specialized to the level-compact Tate layers by the consumer.

-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups)
-/

open CategoryTheory CategoryTheory.Limits

namespace CFT.ProfiniteCohomology

universe u

variable {J : Type u} [SmallCategory J] [IsCofiltered J]

/-- **Topological Kőnig for cofiltered systems of types.**

A cofiltered system `G : J ⥤ Type` each of whose objects carries a *nonempty
compact Hausdorff* topology `top V`, with all transition maps continuous, has a
nonempty set of sections.

This is the compact analogue of
`CategoryTheory.nonempty_sections_of_finite_cofiltered_system`; it is proved by
transporting the system to `TopCat` and invoking
`TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system`
(which is universe-polymorphic).

-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups) -/
theorem nonempty_sections_of_compact_t2_cofiltered_system
    (G : J ⥤ Type u)
    (top : ∀ V : J, TopologicalSpace (G.obj V))
    (compact : ∀ V : J, @CompactSpace _ (top V))
    (t2 : ∀ V : J, @T2Space _ (top V))
    (ne : ∀ V : J, Nonempty (G.obj V))
    (cont : ∀ {V W : J} (f : V ⟶ W), @Continuous _ _ (top V) (top W) (G.map f)) :
    G.sections.Nonempty := by
  -- Transport the system to `TopCat` using the supplied topologies.
  let G' : J ⥤ TopCat.{u} :=
    { obj := fun V => @TopCat.of (G.obj V) (top V)
      map := fun {V W} f => @TopCat.ofHom _ _ (top V) (top W) ⟨G.map f, cont f⟩
      map_id := fun V => by
        apply TopCat.hom_ext
        ext x
        simp only [TopCat.hom_ofHom, ContinuousMap.coe_mk, TopCat.hom_id, ContinuousMap.id_apply]
        rw [G.map_id]
        simp
      map_comp := fun {V W X} f g => by
        apply TopCat.hom_ext
        ext x
        simp only [TopCat.hom_ofHom, ContinuousMap.coe_mk, TopCat.hom_comp,
          ContinuousMap.comp_apply]
        rw [G.map_comp]
        simp }
  have : ∀ j : J, Nonempty (G'.obj j) := fun j => ne j
  have : ∀ j : J, CompactSpace (G'.obj j) := fun j => compact j
  have : ∀ j : J, T2Space (G'.obj j) := fun j => t2 j
  obtain ⟨u⟩ := TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system G'
  exact ⟨u.val, fun {V W} f => u.property f⟩

variable {R : Type u} [Ring R]
variable {F₁ F₂ F₃ : J ⥤ ModuleCat.{u} R}
variable (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃)

-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups)
omit [IsCofiltered J] in
/-- Universe/ring-polymorphic version of `limMap_comp_eq_zero`: the induced map on
limits of a null composite of module diagrams is again null. -/
theorem limMap_comp_eq_zero' (hαβ : α ≫ β = 0) :
    limMap α ≫ limMap β = 0 := by
  refine limit.hom_ext (fun V => ?_)
  have hz : α.app V ≫ β.app V = 0 := by
    rw [← NatTrans.comp_app, hαβ, zero_app]
  rw [Category.assoc, limMap_π, ← Category.assoc, limMap_π, Category.assoc, hz,
    comp_zero, zero_comp]

/-- **Compact cofiltered-limit exactness** (blueprint.tex `cf:flexibility`).

The compact-group analogue of `shortComplex_limit_exact`.  Given natural
transformations `α : F₁ ⟶ F₂`, `β : F₂ ⟶ F₃` between diagrams of `R`-modules
over a cofiltered index category `J`, with `α ≫ β = 0`, if

* each left term `F₁.obj V` carries a compact Hausdorff topology `top₁ V` with
  all transition maps `F₁.map f` continuous;
* each middle term `F₂.obj V` carries a Hausdorff topology `top₂ V` and each
  `α.app V` is continuous; and
* each short complex `ShortComplex.mk (α.app V) (β.app V) …` is exact at the
  middle,

then the limit short complex `ShortComplex.mk (limMap α) (limMap β) …` is exact
at the middle.

Finiteness is *not* required — only compactness/Hausdorffness of the layers. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups)
theorem shortComplex_limit_exact_of_compact
    (top₁ : ∀ V : J, TopologicalSpace (F₁.obj V))
    (top₂ : ∀ V : J, TopologicalSpace (F₂.obj V))
    (compact₁ : ∀ V : J, @CompactSpace _ (top₁ V))
    (t2₁ : ∀ V : J, @T2Space _ (top₁ V))
    (t2₂ : ∀ V : J, @T2Space _ (top₂ V))
    (cont_map₁ : ∀ {V W : J} (f : V ⟶ W), @Continuous _ _ (top₁ V) (top₁ W) (F₁.map f))
    (cont_α : ∀ V : J, @Continuous _ _ (top₁ V) (top₂ V) (α.app V))
    (hαβ : α ≫ β = 0)
    (hexact : ∀ V : J,
      (ShortComplex.mk (α.app V) (β.app V)
        (by rw [← NatTrans.comp_app, hαβ, zero_app])).Exact) :
    (ShortComplex.mk (limMap α) (limMap β) (limMap_comp_eq_zero' α β hαβ)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  -- `hx : limMap β x = 0`; termwise `β.app V (π₂ V x) = 0`.
  have hβV : ∀ V : J, (β.app V) (limit.π F₂ V x) = 0 := by
    intro V
    have := limMap_π_apply β V x
    rw [hx] at this
    simpa using this.symm
  -- The fiber system over `x` inside `F₁`.
  let G : J ⥤ Type u :=
    { obj := fun V => { y : F₁.obj V // (α.app V) y = limit.π F₂ V x }
      map := fun {V W} f => TypeCat.ofHom
        (fun (y : { y : F₁.obj V // (α.app V) y = limit.π F₂ V x }) =>
          (⟨F₁.map f y.1, by
            have hnat := NatTrans.naturality_apply α f y.1
            rw [hnat, y.2, limit.w_apply]⟩ :
            { y : F₁.obj W // (α.app W) y = limit.π F₂ W x }))
      map_id := fun V => by
        ext y
        simp
      map_comp := fun {V W X} f g => by
        ext y
        simp }
  -- Each fiber is a *closed* (hence compact) Hausdorff nonempty subspace of `F₁.obj V`.
  let topG : ∀ V : J, TopologicalSpace (G.obj V) := fun V =>
    letI := top₁ V
    (inferInstance : TopologicalSpace { y : F₁.obj V // (α.app V) y = limit.π F₂ V x })
  have hclosed : ∀ V : J,
      @IsClosed _ (top₁ V) { y : F₁.obj V | (α.app V) y = limit.π F₂ V x } := by
    intro V
    let := top₁ V
    let := top₂ V
    have := t2₂ V
    have hpre : { y : F₁.obj V | (α.app V) y = limit.π F₂ V x }
        = (α.app V) ⁻¹' {limit.π F₂ V x} := by
      ext y; simp [Set.mem_preimage]
    rw [hpre]
    exact IsClosed.preimage (cont_α V) (isClosed_singleton)
  have compactG : ∀ V : J, @CompactSpace _ (topG V) := by
    intro V
    let := top₁ V
    have := compact₁ V
    have hc := (hclosed V).isCompact
    rw [isCompact_iff_compactSpace] at hc
    exact hc
  have t2G : ∀ V : J, @T2Space _ (topG V) := by
    intro V
    let := top₁ V
    have := t2₁ V
    exact Topology.IsEmbedding.subtypeVal.t2Space
  have contG : ∀ {V W : J} (f : V ⟶ W), @Continuous _ _ (topG V) (topG W) (G.map f) := by
    intro V W f
    let := top₁ V
    let := top₁ W
    simp only [G, TypeCat.ofHom, ConcreteCategory.hom_ofHom]
    exact Continuous.subtype_mk ((cont_map₁ f).comp continuous_subtype_val) _
  -- Each fiber is nonempty by termwise exactness.
  have neG : ∀ V : J, Nonempty (G.obj V) := by
    intro V
    obtain ⟨y, hy⟩ :=
      (ShortComplex.moduleCat_exact_iff _).1 (hexact V) (limit.π F₂ V x) (hβV V)
    exact ⟨⟨y, hy⟩⟩
  -- Topological Kőnig: the compact cofiltered fiber system has a section.
  obtain ⟨σ, hσ⟩ :=
    nonempty_sections_of_compact_t2_cofiltered_system G topG compactG t2G neG contG
  -- Assemble the section into an element of `limit F₁`.
  let e₁ := Types.isLimitEquivSections
    (isLimitOfPreserves (forget (ModuleCat.{u} R)) (limit.isLimit F₁))
  have hsec : (fun V => (σ V).1) ∈ (F₁ ⋙ forget (ModuleCat.{u} R)).sections := by
    intro V W f
    have h := congrArg Subtype.val (hσ f)
    simp only [G, TypeCat.ofHom, ConcreteCategory.hom_ofHom] at h
    exact h
  refine ⟨e₁.symm ⟨fun V => (σ V).1, hsec⟩, ?_⟩
  apply Concrete.limit_ext F₂
  intro V
  rw [limMap_π_apply]
  have hπ : limit.π F₁ V (e₁.symm ⟨fun V => (σ V).1, hsec⟩) = (σ V).1 :=
    Types.isLimitEquivSections_symm_apply
      (isLimitOfPreserves (forget (ModuleCat.{u} R)) (limit.isLimit F₁))
      ⟨fun V => (σ V).1, hsec⟩ V
  rw [hπ]
  exact (σ V).2

/-- **Compact cofiltered-limit surjectivity** (`R¹lim = 0` right-exactness).

The surjectivity companion of `shortComplex_limit_exact_of_compact`.  Given
natural transformations `α : F₁ ⟶ F₂`, `β : F₂ ⟶ F₃` between diagrams of
`R`-modules over a cofiltered index category `J`, with `α ≫ β = 0`, if

* each left term `F₁.obj V` carries a compact topology `top₁ V`;
* each middle term `F₂.obj V` carries a Hausdorff topology `top₂ V` making it a
  (continuous-addition) topological additive group, each `α.app V` is
  continuous, and each `F₂.map f` is continuous; and
* each short complex `ShortComplex.mk (α.app V) (β.app V) …` is exact at the
  middle **and** `β.app V` is surjective,

then `limMap β : lim F₂ ⟶ lim F₃` is surjective on underlying modules.

Proof route: for `y ∈ lim F₃`, the fibre over `V` is
`{ z | β.app V z = π₃ V y }`, a coset `z₀ + range (α.app V)` of
`ker (β.app V) = range (α.app V)` (level exactness); it is the continuous image
`w ↦ z₀ + α.app V w` of the compact `F₁.obj V`, hence compact.  These fibres
form a cofiltered system of nonempty compact Hausdorff spaces; the topological
Kőnig lemma `nonempty_sections_of_compact_t2_cofiltered_system` provides a
coherent section which assembles to the required preimage `x ∈ lim F₂`.

Finiteness is *not* required — only compactness/Hausdorffness of the layers. -/
-- blueprint.tex cf:flexibility (varprojlim surjectivity / R¹lim = 0 on compact groups)
theorem limMap_surjective_of_compact
    (top₁ : ∀ V : J, TopologicalSpace (F₁.obj V))
    (top₂ : ∀ V : J, TopologicalSpace (F₂.obj V))
    (compact₁ : ∀ V : J, @CompactSpace _ (top₁ V))
    (t2₂ : ∀ V : J, @T2Space _ (top₂ V))
    (contAdd₂ : ∀ V : J, @ContinuousAdd _ (top₂ V) _)
    (cont_α : ∀ V : J, @Continuous _ _ (top₁ V) (top₂ V) (α.app V))
    (cont_map₂ : ∀ {V W : J} (f : V ⟶ W), @Continuous _ _ (top₂ V) (top₂ W) (F₂.map f))
    (hαβ : α ≫ β = 0)
    (hexact : ∀ V : J,
      (ShortComplex.mk (α.app V) (β.app V)
        (by rw [← NatTrans.comp_app, hαβ, zero_app])).Exact)
    (hepi : ∀ V : J, Function.Surjective (β.app V)) :
    Function.Surjective (limMap β) := by
  intro y
  -- Choose a levelwise preimage `z₀ V` of `π₃ V y` under the epi `β.app V`.
  choose z₀ hz₀ using fun V => hepi V (limit.π F₃ V y)
  -- The fibre system over `y` inside `F₂`.
  let G : J ⥤ Type u :=
    { obj := fun V => { z : F₂.obj V // (β.app V) z = limit.π F₃ V y }
      map := fun {V W} f => TypeCat.ofHom
        (fun (z : { z : F₂.obj V // (β.app V) z = limit.π F₃ V y }) =>
          (⟨F₂.map f z.1, by
            have hnat := NatTrans.naturality_apply β f z.1
            rw [hnat, z.2, limit.w_apply]⟩ :
            { z : F₂.obj W // (β.app W) z = limit.π F₃ W y }))
      map_id := fun V => by
        ext z
        simp
      map_comp := fun {V W X} f g => by
        ext z
        simp }
  let topG : ∀ V : J, TopologicalSpace (G.obj V) := fun V =>
    letI := top₂ V
    (inferInstance : TopologicalSpace { z : F₂.obj V // (β.app V) z = limit.π F₃ V y })
  -- Each fibre set is the continuous image `w ↦ z₀ + α w` of the compact `F₁.obj V`.
  have hIsCompactS : ∀ V : J,
      @IsCompact _ (top₂ V) { z : F₂.obj V | (β.app V) z = limit.π F₃ V y } := by
    intro V
    let := top₁ V
    let := top₂ V
    have := compact₁ V
    have := contAdd₂ V
    have hφ : Continuous (fun w : F₁.obj V => z₀ V + (α.app V) w) :=
      continuous_const.add (cont_α V)
    have h0 : α.app V ≫ β.app V = 0 := by rw [← NatTrans.comp_app, hαβ, zero_app]
    have hset : { z : F₂.obj V | (β.app V) z = limit.π F₃ V y }
        = Set.range (fun w : F₁.obj V => z₀ V + (α.app V) w) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · intro hz
        have hb : (β.app V) (z - z₀ V) = 0 := by rw [map_sub, hz, hz₀ V, sub_self]
        obtain ⟨w, hw⟩ :=
          (ShortComplex.moduleCat_exact_iff _).1 (hexact V) (z - z₀ V) hb
        exact ⟨w, by rw [hw]; abel⟩
      · rintro ⟨w, rfl⟩
        have hcomp : (β.app V) ((α.app V) w) = 0 := by
          rw [← ModuleCat.comp_apply, h0]; simp
        rw [map_add, hz₀ V, hcomp, add_zero]
    rw [hset]
    exact isCompact_range hφ
  have compactG : ∀ V : J, @CompactSpace _ (topG V) := by
    intro V
    let := top₂ V
    have hc := hIsCompactS V
    rw [isCompact_iff_compactSpace] at hc
    exact hc
  have t2G : ∀ V : J, @T2Space _ (topG V) := by
    intro V
    let := top₂ V
    have := t2₂ V
    exact Topology.IsEmbedding.subtypeVal.t2Space
  have contG : ∀ {V W : J} (f : V ⟶ W), @Continuous _ _ (topG V) (topG W) (G.map f) := by
    intro V W f
    let := top₂ V
    let := top₂ W
    simp only [G, TypeCat.ofHom, ConcreteCategory.hom_ofHom]
    exact Continuous.subtype_mk ((cont_map₂ f).comp continuous_subtype_val) _
  have neG : ∀ V : J, Nonempty (G.obj V) := fun V => ⟨⟨z₀ V, hz₀ V⟩⟩
  -- Topological Kőnig: the compact cofiltered fibre system has a section.
  obtain ⟨σ, hσ⟩ :=
    nonempty_sections_of_compact_t2_cofiltered_system G topG compactG t2G neG contG
  -- Assemble the section into an element of `limit F₂`.
  let e₂ := Types.isLimitEquivSections
    (isLimitOfPreserves (forget (ModuleCat.{u} R)) (limit.isLimit F₂))
  have hsec : (fun V => (σ V).1) ∈ (F₂ ⋙ forget (ModuleCat.{u} R)).sections := by
    intro V W f
    have h := congrArg Subtype.val (hσ f)
    simp only [G, TypeCat.ofHom, ConcreteCategory.hom_ofHom] at h
    exact h
  refine ⟨e₂.symm ⟨fun V => (σ V).1, hsec⟩, ?_⟩
  apply Concrete.limit_ext F₃
  intro V
  rw [limMap_π_apply]
  have hπ : limit.π F₂ V (e₂.symm ⟨fun V => (σ V).1, hsec⟩) = (σ V).1 :=
    Types.isLimitEquivSections_symm_apply
      (isLimitOfPreserves (forget (ModuleCat.{u} R)) (limit.isLimit F₂))
      ⟨fun V => (σ V).1, hsec⟩ V
  rw [hπ]
  exact (σ V).2

end CFT.ProfiniteCohomology
