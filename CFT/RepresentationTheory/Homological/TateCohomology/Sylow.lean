/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.SylowTransfer

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat

public import CFT.RepresentationTheory.Homological.TateCohomology.TateChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.Annihilation

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Separation.Connected
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Profinite Sylow theory

This file formalizes the elementary (cohomology-free) profinite Sylow theory of
the blueprint node `foundations:profinite-sylow` (blueprint.tex, Prop).

For a profinite group `G` and a prime `p`, a **`p`-Sylow subgroup** is a closed
subgroup `Gₚ ⊆ G` that is a pro-`p` group and whose index `[G : Gₚ]` is prime to
`p` in the supernatural sense.  The three assertions of the proposition are:

1. a `p`-Sylow subgroup exists;
2. every pro-`p` closed subgroup is contained in some `p`-Sylow subgroup;
3. any two `p`-Sylow subgroups are conjugate.

## Design: the supernatural conditions expressed layer-wise

The blueprint proof itself works layer-wise: `U` ranges over the open normal
subgroups of `G`, and one studies the images of the subgroups in the *finite*
quotients `G ⧸ U`.  We encode the two supernatural conditions accordingly, which
is faithful to the blueprint definition (and is the exact form the proof uses):

* **pro-`p`** (`TateCohomology.IsProP`): for every open normal `U`, the image of the
  subgroup in `G ⧸ U` is a finite `p`-group.  As the images `H ⧸ (H ∩ U)`
  exhaust the finite continuous quotients of `H` (the `H ∩ U` are cofinal among
  the open normal subgroups of `H`), this is exactly the statement that `H` is a
  pro-`p` group.
* **index prime to `p`**: for every open normal `U`, the finite index
  `[G ⧸ U : image of H]` is prime to `p`.  The supernatural index `[G : H]` is
  the l.c.m. of these finite indices, so "prime to `p`" is exactly "no finite
  layer index is divisible by `p`".

Equivalently — and this is the pivotal reformulation driving the proof — a closed
subgroup `H` is a `p`-Sylow of `G` iff for every open normal `U` the image of `H`
in the finite group `G ⧸ U` is a Sylow `p`-subgroup of `G ⧸ U`.

The theorems below are stated faithfully and their proofs are deferred to the
child tasks `foundations-13-1-1/2/3` via `sorry -- proof:` placeholders.
-/

@[expose] public section

open scoped Pointwise
open CategoryTheory

namespace TateCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The image of a subgroup `H ≤ G` in the finite quotient `G ⧸ U`, for an open
normal subgroup `U`.  This is the object all layer-wise conditions are phrased
in terms of. -/
-- blueprint.tex foundations:profinite-sylow (Prop): the finite-layer images `HU/U`.
noncomputable abbrev layerImage (H : Subgroup G) (U : OpenNormalSubgroup G) :
    Subgroup (G ⧸ (U : Subgroup G)) :=
  H.map (QuotientGroup.mk' (U : Subgroup G))

/-- A subgroup `H` of a profinite group `G` is **pro-`p`** when, in every finite
quotient `G ⧸ U` (`U` open normal), its image is a `p`-group.  For a closed `H`
this is equivalent to `H` being a pro-`p` group in the usual sense, because the
subgroups `H ∩ U` are cofinal among the open normal subgroups of `H`. -/
-- blueprint.tex foundations:profinite-sylow (Prop): the pro-`p` condition.
def IsProP (p : ℕ) (H : Subgroup G) : Prop :=
  ∀ U : OpenNormalSubgroup G, IsPGroup p (layerImage H U)

/-- Unfolding lemma for `IsProP` (API lemma: consumers rewrite with it instead of unfolding the
definition). -/
-- blueprint.tex foundations:profinite-sylow (Prop): the pro-`p` condition.
theorem isProP_iff {p : ℕ} {H : Subgroup G} :
    IsProP p H ↔ ∀ U : OpenNormalSubgroup G, IsPGroup p (layerImage H U) :=
  Iff.rfl

/-- A closed subgroup `Gₚ` of a profinite group `G` is a **`p`-Sylow subgroup**
when it is pro-`p` and its (supernatural) index `[G : Gₚ]` is prime to `p`, both
conditions read off the finite layers `G ⧸ U`.  Equivalently, the image of `Gₚ`
in each finite quotient `G ⧸ U` is a Sylow `p`-subgroup of `G ⧸ U`. -/
-- blueprint.tex foundations:profinite-sylow (Prop): definition of `p`-Sylow subgroup.
structure IsProSylow (p : ℕ) (H : ClosedSubgroup G) : Prop where
  /-- `H` is a pro-`p` subgroup. -/
  isProP : IsProP p H.toSubgroup
  /-- The supernatural index `[G : H]` is prime to `p`: no finite-layer index is
  divisible by `p`. -/
  indexPrimeToP : ∀ U : OpenNormalSubgroup G, ¬ p ∣ (layerImage H.toSubgroup U).index

variable (G) in
/-- A profinite group is a topological group that is compact, Hausdorff and
totally disconnected.  We bundle the hypotheses as a `Prop`-free set of
instance arguments at each theorem below rather than introducing a new class,
reusing Mathlib's `IsTopologicalGroup`/`CompactSpace`/`TotallyDisconnectedSpace`.

This abbreviation records the intended standing hypotheses for the file. -/
abbrev IsProfinite : Prop :=
  IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G

section Profinite

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable (p : ℕ) [Fact p.Prime]

/-! ### Shared projective-limit / reconstruction machinery

The three parts of `foundations:profinite-sylow` all reduce to the same
projective-limit argument over the open normal subgroups of `G`.  This section
isolates that machinery so `foundations-13-1-1/2/3` can each consume it.

* `quotientProj` packages the quotient maps `G ⧸ V → G ⧸ U` (`V ≤ U`) into a
  projective system indexed by the (cofiltered) open normal subgroups.
* `nonempty_compatibleThread` produces a compatible thread from layer-wise
  nonempty finite data (compactness / Kőnig's lemma).
* `threadSubgroup` / `layerImage_threadSubgroup` reconstruct a closed subgroup
  realising a given compatible thread on every finite layer.
-/
-- blueprint.tex foundations:profinite-sylow (Prop): shared inverse-limit engine.

/-- Each finite layer `G ⧸ U` of a compact group at an open normal subgroup `U`
is finite. -/
instance instFiniteQuotientOpenNormal (U : OpenNormalSubgroup G) :
    Finite (G ⧸ (U : Subgroup G)) :=
  Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.toOpenSubgroup.isOpen'

/-- The projection `G ⧸ V → G ⧸ U` between finite quotients, for open normal
subgroups `V ≤ U`.  This is the structure map of the projective system of finite
quotients used in the blueprint proof.  (Single source of truth for the
transition maps of the projective system; the shared machinery below and
`exists_compatibleSylowThread` both consume it.) -/
-- blueprint.tex foundations:profinite-sylow (Prop): the transition maps `G ⧸ V ↠ G ⧸ U`.
noncomputable def quotientProj {U V : OpenNormalSubgroup G} (h : V ≤ U) :
    G ⧸ (V : Subgroup G) →* G ⧸ (U : Subgroup G) :=
  QuotientGroup.map (V : Subgroup G) (U : Subgroup G) (MonoidHom.id G) (by
    rw [Subgroup.comap_id]
    intro x hx
    exact h hx)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
@[simp]
lemma quotientProj_mk {U V : OpenNormalSubgroup G} (h : V ≤ U) (x : G) :
    quotientProj h (QuotientGroup.mk' (V : Subgroup G) x) =
      QuotientGroup.mk' (U : Subgroup G) x :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The transition maps `quotientProj` are surjective. -/
theorem quotientProj_surjective {U V : OpenNormalSubgroup G} (h : V ≤ U) :
    Function.Surjective (quotientProj (G := G) h) :=
  QuotientGroup.map_surjective_of_surjective _ _ (MonoidHom.id G)
    (by simpa using QuotientGroup.mk_surjective (s := (U : Subgroup G))) _

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- `quotientProj` along a reflexive inclusion is the identity. -/
theorem quotientProj_refl {U : OpenNormalSubgroup G} (h : U ≤ U) :
    quotientProj (G := G) h = MonoidHom.id _ := by
  unfold quotientProj
  exact QuotientGroup.map_id _

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The transition maps compose: `G ⧸ W ↠ G ⧸ V ↠ G ⧸ U` equals `G ⧸ W ↠ G ⧸ U`. -/
theorem quotientProj_comp {W V U : OpenNormalSubgroup G} (h1 : W ≤ V) (h2 : V ≤ U) :
    (quotientProj (G := G) h2).comp (quotientProj h1) = quotientProj (h1.trans h2) := by
  refine MonoidHom.ext (fun x => ?_)
  induction x using QuotientGroup.induction_on with
  | H g => rfl

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The transition maps carry the layer image `H_V` of a subgroup `H` onto its
layer image `H_U`. -/
-- blueprint.tex foundations:profinite-sylow (Prop): compatibility of layer images.
lemma layerImage_quotientProj {U V : OpenNormalSubgroup G} (h : V ≤ U)
    (H : Subgroup G) :
    (layerImage H V).map (quotientProj h) = layerImage H U := by
  have hcomp : (quotientProj h).comp (QuotientGroup.mk' (V : Subgroup G)) =
      QuotientGroup.mk' (U : Subgroup G) := by
    ext x; exact quotientProj_mk h x
  rw [layerImage, layerImage, Subgroup.map_map, hcomp]

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Nonempty projective limit of finite layer-data** (`foundations-13-1-4`,
deliverable 2).  Given, for every open normal `U`, a nonempty set `P U` of
subgroups of the finite quotient `G ⧸ U`, stable under the transition maps,
there is a compatible thread `S` with `S U ∈ P U` and `(S U).map (quotientProj
h) = S V` for all `U ≤ V`.

Reuses `CategoryTheory.nonempty_sections_of_finite_inverse_system`; `P U` is
automatically finite since `Subgroup (G ⧸ U)` is finite. -/
-- blueprint.tex foundations:profinite-sylow (Prop): nonempty inverse limit.
theorem nonempty_compatibleThread
    (P : ∀ U : OpenNormalSubgroup G, Set (Subgroup (G ⧸ (U : Subgroup G))))
    (hne : ∀ U, (P U).Nonempty)
    (hcompat : ∀ ⦃U V : OpenNormalSubgroup G⦄ (h : U ≤ V)
      {S : Subgroup (G ⧸ (U : Subgroup G))}, S ∈ P U → S.map (quotientProj h) ∈ P V) :
    ∃ S : ∀ U : OpenNormalSubgroup G, Subgroup (G ⧸ (U : Subgroup G)),
      (∀ U, S U ∈ P U) ∧
      ∀ ⦃U V : OpenNormalSubgroup G⦄ (h : U ≤ V), (S U).map (quotientProj h) = S V := by
  classical
  have hfin : ∀ U : OpenNormalSubgroup G, Finite (G ⧸ (U : Subgroup G)) := fun U =>
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.toOpenSubgroup.isOpen
  -- The inverse system of nonempty finite layer-data over `OpenNormalSubgroup G`,
  -- with a morphism `U ⟶ V` for `U ≤ V` and transition map `S ↦ S.map (quotientProj h)`.
  let F : OpenNormalSubgroup G ⥤ Type u :=
    { obj := fun U => { S : Subgroup (G ⧸ (U : Subgroup G)) // S ∈ P U }
      map := fun {U V} f =>
        ↾(fun S : { S : Subgroup (G ⧸ (U : Subgroup G)) // S ∈ P U } =>
          (⟨(S : Subgroup _).map (quotientProj (leOfHom f)), hcompat (leOfHom f) S.property⟩ :
            { S : Subgroup (G ⧸ (V : Subgroup G)) // S ∈ P V }))
      map_id := by
        intro U
        refine ConcreteCategory.hom_ext _ _ (fun S => ?_)
        apply Subtype.ext
        simp only [ConcreteCategory.hom_ofHom, TypeCat.Fun.mk_apply, ConcreteCategory.id_apply,
          quotientProj_refl, Subgroup.map_id]
      map_comp := by
        intro U V W f g
        refine ConcreteCategory.hom_ext _ _ (fun S => ?_)
        rw [ConcreteCategory.comp_apply]
        apply Subtype.ext
        simp only [ConcreteCategory.hom_ofHom, TypeCat.Fun.mk_apply,
          Subgroup.map_map, quotientProj_comp] }
  have : ∀ U, Finite (F.obj U) := fun U => by
    dsimp only [F]; infer_instance
  have : ∀ U, Nonempty (F.obj U) := fun U => (hne U).to_subtype
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system F
  refine ⟨fun U => (s U).val, fun U => (s U).property, ?_⟩
  intro U V h
  have hsUV := hs (homOfLE h)
  simp only [F, TypeCat.ofHom_apply] at hsUV
  exact congrArg Subtype.val hsUV

/-- The subgroup of `G` reconstructed from a thread `S` of layer subgroups:
the intersection of the preimages `(S U).comap (mk' U)`. -/
-- blueprint.tex foundations:profinite-sylow (Prop): `K = lim S_U`.
def threadSubgroup (S : ∀ U : OpenNormalSubgroup G, Subgroup (G ⧸ (U : Subgroup G))) :
    Subgroup G :=
  ⨅ U, (S U).comap (QuotientGroup.mk' (U : Subgroup G))

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The reconstructed subgroup `threadSubgroup S` is closed (an intersection of
preimages of subgroups of discrete finite quotients under continuous maps). -/
-- blueprint.tex foundations:profinite-sylow (Prop): `K` is closed.
theorem isClosed_threadSubgroup
    (S : ∀ U : OpenNormalSubgroup G, Subgroup (G ⧸ (U : Subgroup G))) :
    IsClosed (threadSubgroup S : Set G) := by
  rw [threadSubgroup, Subgroup.coe_iInf]
  refine isClosed_iInter (fun U => ?_)
  have : DiscreteTopology (G ⧸ (U : Subgroup G)) :=
    QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
  rw [Subgroup.coe_comap]
  exact (isClosed_discrete _).preimage QuotientGroup.continuous_mk

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Reconstruction on each finite layer** (`foundations-13-1-4`, deliverable
3).  For a thread `S` compatible under the transition maps, the reconstructed
subgroup `threadSubgroup S` has layer image exactly `S U` in every finite
quotient `G ⧸ U` (surjectivity of the inverse limit onto each layer, via
compactness). -/
-- blueprint.tex foundations:profinite-sylow (Prop): `layerImage K U = S U`.
theorem layerImage_threadSubgroup
    (S : ∀ U : OpenNormalSubgroup G, Subgroup (G ⧸ (U : Subgroup G)))
    (hS : ∀ ⦃U V : OpenNormalSubgroup G⦄ (h : U ≤ V), (S U).map (quotientProj h) = S V)
    (U₀ : OpenNormalSubgroup G) :
    layerImage (threadSubgroup S) U₀ = S U₀ := by
  classical
  have hfin : ∀ U : OpenNormalSubgroup G, Finite (G ⧸ (U : Subgroup G)) := fun U =>
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.toOpenSubgroup.isOpen
  have hdisc : ∀ U : OpenNormalSubgroup G, DiscreteTopology (G ⧸ (U : Subgroup G)) := fun U =>
    QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
  -- The transition maps interact with the projections `G ↠ G ⧸ U` as expected.
  have hproj : ∀ {U V : OpenNormalSubgroup G} (h : V ≤ U) (g : G),
      quotientProj (G := G) h (QuotientGroup.mk' (V : Subgroup G) g)
        = QuotientGroup.mk' (U : Subgroup G) g := by
    intro U V h g
    unfold quotientProj
    rw [QuotientGroup.map_mk', MonoidHom.id_apply]
    rfl
  -- Layer-wise compatibility: for `V ≤ U`, the projection carries `S V` onto `S U`.
  have hSsub : ∀ {U V : OpenNormalSubgroup G} (h : V ≤ U),
      (S V).map (quotientProj (G := G) h) = S U := fun h => hS h
  -- If `mk'_W g` lands in `S W`, then its image `mk'_U g` lands in `S U` (for `W ≤ U`).
  have hdown : ∀ {U W : OpenNormalSubgroup G} (h : W ≤ U) (g : G),
      QuotientGroup.mk' (W : Subgroup G) g ∈ S W →
      QuotientGroup.mk' (U : Subgroup G) g ∈ S U := by
    intro U W h g hgW
    rw [← hSsub h, Subgroup.mem_map]
    exact ⟨_, hgW, hproj h g⟩
  have mem_thread : ∀ g : G, g ∈ threadSubgroup S ↔ ∀ U : OpenNormalSubgroup G,
      QuotientGroup.mk' (U : Subgroup G) g ∈ S U := by
    intro g
    simp only [threadSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap]
  apply le_antisymm
  · -- `≤`: immediate from the definition of `threadSubgroup`.
    rw [layerImage, Subgroup.map_le_iff_le_comap]
    intro g hg
    rw [Subgroup.mem_comap]
    exact (mem_thread g).mp hg U₀
  · -- `≥`: surjectivity of the inverse-limit image, by a compactness/FIP argument in `G`.
    intro x hx
    rw [layerImage, Subgroup.mem_map]
    let ι := {U : OpenNormalSubgroup G // U ≤ U₀}
    let t : ι → Set G := fun i =>
      (QuotientGroup.mk' (i.val : Subgroup G)) ⁻¹' (S i.val : Set (G ⧸ (i.val : Subgroup G)))
        ∩ (QuotientGroup.mk' (U₀ : Subgroup G)) ⁻¹' {x}
    have : Nonempty ι := ⟨⟨U₀, le_refl _⟩⟩
    have htcl : ∀ i, IsClosed (t i) := by
      intro i
      exact ((isClosed_discrete _).preimage QuotientGroup.continuous_mk).inter
        ((isClosed_discrete _).preimage QuotientGroup.continuous_mk)
    have htc : ∀ i, IsCompact (t i) := fun i => (htcl i).isCompact
    have htn : ∀ i, (t i).Nonempty := by
      intro i
      have hxmem : x ∈ (S i.val).map (quotientProj (G := G) i.property) := by
        rw [hSsub i.property]; exact hx
      obtain ⟨s, hs, hsx⟩ := Subgroup.mem_map.mp hxmem
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (i.val : Subgroup G) s
      refine ⟨g, hs, ?_⟩
      exact Set.mem_singleton_iff.mpr (by rw [← hproj i.property g]; exact hsx)
    have htd : Directed (· ⊇ ·) t := by
      intro i j
      refine ⟨⟨i.val ⊓ j.val, inf_le_left.trans i.property⟩, ?_, ?_⟩
      · intro g hg
        exact ⟨hdown inf_le_left g hg.1, hg.2⟩
      · intro g hg
        exact ⟨hdown inf_le_right g hg.1, hg.2⟩
    obtain ⟨g, hg⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn htc htcl
    rw [Set.mem_iInter] at hg
    refine ⟨g, ?_, ?_⟩
    · rw [mem_thread]
      intro U
      exact hdown inf_le_left g (hg ⟨U ⊓ U₀, inf_le_right⟩).1
    · exact Set.mem_singleton_iff.mp (hg ⟨U₀, le_refl _⟩).2

/-- The `ClosedSubgroup G` packaging of the reconstructed thread subgroup. -/
-- blueprint.tex foundations:profinite-sylow (Prop): `K` as a closed subgroup.
noncomputable def threadClosedSubgroup
    (S : ∀ U : OpenNormalSubgroup G, Subgroup (G ⧸ (U : Subgroup G))) : ClosedSubgroup G where
  toSubgroup := threadSubgroup S
  isClosed' := isClosed_threadSubgroup S

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Compatible Sylow thread (compactness step).** For a profinite group `G`
and prime `p` there is a family `S` assigning to every open normal subgroup `U` a
Sylow `p`-subgroup of the finite quotient `G ⧸ U`, compatible with the projection
maps: whenever `V ≤ U`, the surjection `G ⧸ V ↠ G ⧸ U` carries `S V` onto `S U`.

Blueprint proof: the finite nonempty sets `Σₚ(G ⧸ U)` form a projective system
under the maps `quotientProj`; its inverse limit is nonempty by compactness
(`nonempty_sections_of_finite_inverse_system`). -/
-- blueprint.tex foundations:profinite-sylow (Prop) (1): the projective-limit thread.
theorem exists_compatibleSylowThread :
    ∃ S : ∀ U : OpenNormalSubgroup G, Sylow p (G ⧸ (U : Subgroup G)),
      ∀ {U V : OpenNormalSubgroup G} (h : V ≤ U),
        (S V).mapSurjective (quotientProj_surjective h) = S U := by
  classical
  -- Each finite quotient `G ⧸ U` is finite, hence has a nonempty finite set of Sylows.
  have : ∀ U : OpenNormalSubgroup G, Finite (G ⧸ (U : Subgroup G)) := fun U =>
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.toOpenSubgroup.isOpen
  -- The projective system of finite nonempty Sylow sets over `OpenNormalSubgroup G`
  -- (with a morphism `V ⟶ U` for `V ≤ U`), transition maps given by `Sylow.mapSurjective`.
  let F : OpenNormalSubgroup G ⥤ Type u :=
    { obj := fun U => Sylow p (G ⧸ (U : Subgroup G))
      map := fun {V U} f => ↾(Sylow.mapSurjective (p := p) (quotientProj_surjective (leOfHom f)))
      map_id := by
        intro U
        refine ConcreteCategory.hom_ext _ _ (fun P => ?_)
        apply Sylow.ext
        simp only [ConcreteCategory.hom_ofHom, TypeCat.Fun.mk_apply, ConcreteCategory.id_apply,
          Sylow.coe_mapSurjective, quotientProj_refl, Subgroup.map_id]
      map_comp := by
        intro W V U f g
        refine ConcreteCategory.hom_ext _ _ (fun P => ?_)
        rw [ConcreteCategory.comp_apply]
        apply Sylow.ext
        simp only [ConcreteCategory.hom_ofHom, TypeCat.Fun.mk_apply,
          Sylow.coe_mapSurjective, Subgroup.map_map, quotientProj_comp] }
  -- `OpenNormalSubgroup G` is a `SemilatticeInf`, hence cofiltered; the limit is nonempty
  -- by compactness (`nonempty_sections_of_finite_cofiltered_system`).
  obtain ⟨S, hS⟩ := nonempty_sections_of_finite_cofiltered_system F
  refine ⟨S, fun {U V} h => ?_⟩
  simpa [F, TypeCat.ofHom_apply] using hS (homOfLE h)

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Profinite Sylow — existence.** A profinite group `G` has a `p`-Sylow
subgroup for every prime `p`.

Blueprint proof: a compatible Sylow thread `(S_U)` (from
`exists_compatibleSylowThread`) assembles into the closed pro-`p` subgroup
`Gₚ = lim S_U`, whose image in each finite quotient `G ⧸ U` is the Sylow
`p`-subgroup `S_U`; hence `Gₚ` is a `p`-Sylow subgroup. -/
-- blueprint.tex foundations:profinite-sylow (Prop) (1)
theorem exists_isProSylow : ∃ H : ClosedSubgroup G, IsProSylow p H := by
  classical
  -- A compatible Sylow thread `(S U)` (foundations-13-1-1-1).
  obtain ⟨S, hS⟩ := exists_compatibleSylowThread (G := G) p
  -- The transition maps interact with the projections `G ↠ G ⧸ U` as expected.
  have hproj : ∀ {U V : OpenNormalSubgroup G} (h : V ≤ U) (g : G),
      quotientProj (G := G) h (QuotientGroup.mk' (V : Subgroup G) g)
        = QuotientGroup.mk' (U : Subgroup G) g := by
    intro U V h g
    unfold quotientProj
    rw [QuotientGroup.map_mk', MonoidHom.id_apply]
    rfl
  -- Layer-wise compatibility in `Subgroup` terms: the projection carries `S V` onto `S U`.
  have hSsub : ∀ {U V : OpenNormalSubgroup G} (h : V ≤ U),
      (S V : Subgroup _).map (quotientProj (G := G) h) = (S U : Subgroup _) := by
    intro U V h
    rw [← Sylow.coe_mapSurjective (quotientProj_surjective h), hS h]
  -- If `mk'_W g` lands in `S W`, then its image `mk'_U g` lands in `S U` (for `W ≤ U`).
  have hdown : ∀ {U W : OpenNormalSubgroup G} (h : W ≤ U) (g : G),
      QuotientGroup.mk' (W : Subgroup G) g ∈ (S W : Subgroup _) →
      QuotientGroup.mk' (U : Subgroup G) g ∈ (S U : Subgroup _) := by
    intro U W h g hgW
    rw [← hSsub h, Subgroup.mem_map]
    exact ⟨_, hgW, hproj h g⟩
  -- The candidate `p`-Sylow: `Gₚ = ⋂ U, (S U).comap (mk'_U)` (= lim S_U).
  set Gp : Subgroup G :=
    ⨅ U : OpenNormalSubgroup G,
      (S U : Subgroup (G ⧸ (U : Subgroup G))).comap (QuotientGroup.mk' (U : Subgroup G))
    with hGp
  have mem_Gp : ∀ g : G, g ∈ Gp ↔ ∀ U : OpenNormalSubgroup G,
      QuotientGroup.mk' (U : Subgroup G) g ∈ (S U : Subgroup _) := by
    intro g
    simp only [hGp, Subgroup.mem_iInf, Subgroup.mem_comap]
  -- `Gₚ` is closed: an intersection of preimages of (clopen) subgroups under continuous maps.
  have hclosed : IsClosed (Gp : Set G) := by
    rw [hGp, Subgroup.coe_iInf]
    refine isClosed_iInter (fun U => ?_)
    have : DiscreteTopology (G ⧸ (U : Subgroup G)) :=
      QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
    rw [Subgroup.coe_comap]
    exact (isClosed_discrete _).preimage QuotientGroup.continuous_mk
  -- **Crux.** The image of `Gₚ` in every finite quotient `G ⧸ U₀` is exactly `S U₀`.
  have hlayer : ∀ U₀ : OpenNormalSubgroup G,
      Gp.map (QuotientGroup.mk' (U₀ : Subgroup G)) = (S U₀ : Subgroup _) := by
    intro U₀
    have hfin : ∀ U : OpenNormalSubgroup G, Finite (G ⧸ (U : Subgroup G)) := fun U =>
      Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.toOpenSubgroup.isOpen
    have hdisc : ∀ U : OpenNormalSubgroup G, DiscreteTopology (G ⧸ (U : Subgroup G)) := fun U =>
      QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
    apply le_antisymm
    · -- `≤`: immediate from the definition of `Gₚ`.
      rw [Subgroup.map_le_iff_le_comap]
      intro g hg
      rw [Subgroup.mem_comap]
      exact (mem_Gp g).mp hg U₀
    · -- `≥`: surjectivity of the inverse-limit image, by a compactness/FIP argument in `G`.
      intro x hx
      rw [Subgroup.mem_map]
      let ι := {U : OpenNormalSubgroup G // U ≤ U₀}
      -- For each `U ≤ U₀`, the closed set of `g` with `mk'_U g ∈ S U` and `mk'_{U₀} g = x`.
      let t : ι → Set G := fun i =>
        (QuotientGroup.mk' (i.val : Subgroup G)) ⁻¹' (S i.val : Set (G ⧸ (i.val : Subgroup G)))
          ∩ (QuotientGroup.mk' (U₀ : Subgroup G)) ⁻¹' {x}
      have : Nonempty ι := ⟨⟨U₀, le_refl _⟩⟩
      have htcl : ∀ i, IsClosed (t i) := by
        intro i
        exact ((isClosed_discrete _).preimage QuotientGroup.continuous_mk).inter
          ((isClosed_discrete _).preimage QuotientGroup.continuous_mk)
      have htc : ∀ i, IsCompact (t i) := fun i => (htcl i).isCompact
      have htn : ∀ i, (t i).Nonempty := by
        intro i
        have hxmem : x ∈ (S i.val : Subgroup _).map (quotientProj (G := G) i.property) := by
          rw [hSsub i.property]; exact hx
        obtain ⟨s, hs, hsx⟩ := Subgroup.mem_map.mp hxmem
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (i.val : Subgroup G) s
        refine ⟨g, hs, ?_⟩
        exact Set.mem_singleton_iff.mpr (by rw [← hproj i.property g]; exact hsx)
      have htd : Directed (· ⊇ ·) t := by
        intro i j
        refine ⟨⟨i.val ⊓ j.val, inf_le_left.trans i.property⟩, ?_, ?_⟩
        · intro g hg
          exact ⟨hdown inf_le_left g hg.1, hg.2⟩
        · intro g hg
          exact ⟨hdown inf_le_right g hg.1, hg.2⟩
      obtain ⟨g, hg⟩ :=
        IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn htc htcl
      rw [Set.mem_iInter] at hg
      refine ⟨g, ?_, ?_⟩
      · rw [mem_Gp]
        intro U
        exact hdown inf_le_left g (hg ⟨U ⊓ U₀, inf_le_right⟩).1
      · exact Set.mem_singleton_iff.mp (hg ⟨U₀, le_refl _⟩).2
  -- Assemble the closed subgroup and verify the two Sylow conditions layer-wise.
  refine ⟨⟨Gp, hclosed⟩, ?_, ?_⟩
  · -- pro-`p`: each layer image `S U` is a `p`-group.
    intro U
    have : Finite (G ⧸ (U : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.toOpenSubgroup.isOpen
    rw [show layerImage Gp U = (S U : Subgroup _) from hlayer U]
    exact (S U).isPGroup
  · -- index prime to `p`: each layer index `[G ⧸ U : S U]` is prime to `p`.
    intro U
    have : Finite (G ⧸ (U : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.toOpenSubgroup.isOpen
    rw [show layerImage Gp U = (S U : Subgroup _) from hlayer U]
    exact (S U).not_dvd_index

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Profinite Sylow — containment.** Every pro-`p` closed subgroup of a
profinite group `G` is contained in some `p`-Sylow subgroup.

Blueprint proof: for `H` pro-`p` with layer images `H_U`, the sets `Σₚ'(U)` of
Sylow `p`-subgroups of `G ⧸ U` containing `H_U` form a projective system of
nonempty finite sets; a thread gives a `p`-Sylow containing `H`. -/
-- blueprint.tex foundations:profinite-sylow (Prop) (2)
theorem exists_isProSylow_ge (H : ClosedSubgroup G) (hH : IsProP p H.toSubgroup) :
    ∃ K : ClosedSubgroup G, IsProSylow p K ∧ H.toSubgroup ≤ K.toSubgroup := by
  classical
  -- Layer-wise predicate: `p`-Sylows of `G ⧸ U` containing the layer image `H_U`.
  set P : ∀ U : OpenNormalSubgroup G, Set (Subgroup (G ⧸ (U : Subgroup G))) :=
    fun U => {T | ∃ Q : Sylow p (G ⧸ (U : Subgroup G)),
      (Q : Subgroup _) = T ∧ layerImage H.toSubgroup U ≤ T} with hP
  -- Each `P U` is nonempty: the finite `p`-subgroup `H_U` lies in some Sylow (finite
  -- Sylow existence, `IsPGroup.exists_le_sylow`).
  have hne : ∀ U, (P U).Nonempty := by
    intro U
    have : Finite (G ⧸ (U : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.toOpenSubgroup.isOpen
    obtain ⟨Q, hQ⟩ := (hH U).exists_le_sylow
    exact ⟨(Q : Subgroup _), Q, rfl, hQ⟩
  -- Compatibility under the transition maps: the image of a Sylow containing `H_U`
  -- is a Sylow (`Sylow.mapSurjective`) containing `H_V` (`layerImage_quotientProj`).
  have hcompat : ∀ ⦃U V : OpenNormalSubgroup G⦄ (h : U ≤ V)
      {T : Subgroup (G ⧸ (U : Subgroup G))}, T ∈ P U → T.map (quotientProj h) ∈ P V := by
    intro U V h T hT
    obtain ⟨Q, hQeq, hQge⟩ := hT
    refine ⟨Q.mapSurjective (quotientProj_surjective h), ?_, ?_⟩
    · rw [Sylow.coe_mapSurjective, hQeq]
    · rw [← layerImage_quotientProj h H.toSubgroup]
      exact Subgroup.map_mono hQge
  -- A compatible thread `S U ∈ P U` (nonempty projective limit, `foundations-13-1-4-1`).
  obtain ⟨S, hSmem, hScompat⟩ := nonempty_compatibleThread (G := G) P hne hcompat
  -- The thread carries `H_U ≤ S U` on every layer.
  have hcontain : ∀ U, layerImage H.toSubgroup U ≤ S U := by
    intro U
    obtain ⟨Q, hQeq, hQge⟩ := hSmem U
    exact hQeq ▸ hQge
  -- On every layer, the reconstructed subgroup `K = threadClosedSubgroup S` images to `S U`.
  have hlayerK : ∀ U, layerImage (threadClosedSubgroup S).toSubgroup U = S U :=
    fun U => layerImage_threadSubgroup S hScompat U
  refine ⟨threadClosedSubgroup S, ⟨?_, ?_⟩, ?_⟩
  · -- pro-`p`: every layer image `S U` is a Sylow `p`-subgroup, hence a `p`-group.
    intro U
    obtain ⟨Q, hQeq, _⟩ := hSmem U
    rw [show layerImage (threadClosedSubgroup S).toSubgroup U = (Q : Subgroup _) from by
        rw [hlayerK U, ← hQeq]]
    exact Q.isPGroup
  · -- index prime to `p`: the Sylow index `[G ⧸ U : S U]` is prime to `p`.
    intro U
    have : Finite (G ⧸ (U : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.toOpenSubgroup.isOpen
    obtain ⟨Q, hQeq, _⟩ := hSmem U
    rw [show layerImage (threadClosedSubgroup S).toSubgroup U = (Q : Subgroup _) from by
        rw [hlayerK U, ← hQeq]]
    exact Q.not_dvd_index
  · -- containment `H ≤ K = lim S_U`: `mk'_U h ∈ H_U ≤ S U` for every open normal `U`.
    intro g hg
    change g ∈ ⨅ U : OpenNormalSubgroup G,
      (S U).comap (QuotientGroup.mk' (U : Subgroup G))
    rw [Subgroup.mem_iInf]
    intro U
    rw [Subgroup.mem_comap]
    exact hcontain U (Subgroup.mem_map_of_mem _ hg)

/-- **Finite Sylow conjugacy, layerwise form.** In a finite group `Q`, any two
`p`-subgroups whose indices are prime to `p` (i.e. two Sylow `p`-subgroups) are
conjugate.  This is the finite input to the profinite conjugacy argument, packaged
in the `map (MulAut.conj g)` form used at each layer `G ⧸ U`. -/
-- blueprint.tex foundations:profinite-sylow (Prop) (3): finite Sylow conjugacy.
theorem finite_sylow_conj {Q : Type*} [Group Q] [Finite Q] {q : ℕ} [Fact q.Prime]
    {A B : Subgroup Q} (hA : IsPGroup q A) (hAi : ¬ q ∣ A.index)
    (hB : IsPGroup q B) (hBi : ¬ q ∣ B.index) :
    ∃ g : Q, A.map (MulAut.conj g).toMonoidHom = B := by
  have : Finite (Sylow q Q) :=
    Finite.of_injective (fun P : Sylow q Q => (P : Subgroup Q))
      (fun _ _ hPP' => Sylow.ext hPP')
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Q (hA.toSylow hAi) (hB.toSylow hBi)
  refine ⟨g, ?_⟩
  have h2 : MulAut.conj g • A = B := by
    have h3 := Sylow.ext_iff.mp hg
    rwa [Sylow.coe_subgroup_smul, IsPGroup.toSylow_coe, IsPGroup.toSylow_coe] at h3
  rw [← h2, Subgroup.pointwise_smul_def]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- A group homomorphism intertwines conjugation: `f ∘ conj σ = conj (f σ) ∘ f`.
Used to check that the transition maps `quotientProj` carry conjugator sets into
conjugator sets. -/
theorem map_conj_comm {A B : Type*} [Group A] [Group B] (f : A →* B) (T : Subgroup A) (σ : A) :
    (T.map (MulAut.conj σ).toMonoidHom).map f
      = (T.map f).map (MulAut.conj (f σ)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply, map_mul, map_inv]

omit [T2Space G] in
/-- **A closed subgroup of a profinite group is determined by its finite-layer
images.**  If two closed subgroups have the same image in every finite quotient
`G ⧸ U` (`U` open normal), they are equal.  Proof: equality of layer images gives
`A ⊔ U = B ⊔ U` for every open normal `U`, and every open subgroup containing one
of them contains such a `U`; combine with `ProfiniteGrp.closedSubgroup_eq_sInf_open`. -/
-- blueprint.tex foundations:profinite-sylow (Prop): closed subgroups ↔ layer data.
theorem toSubgroup_eq_of_layerImage (A B : ClosedSubgroup G)
    (h : ∀ U : OpenNormalSubgroup G, layerImage A.toSubgroup U = layerImage B.toSubgroup U) :
    A.toSubgroup = B.toSubgroup := by
  -- The layer condition is equivalent to `A ⊔ U = B ⊔ U` at every open normal `U`.
  have hsup : ∀ U : OpenNormalSubgroup G,
      A.toSubgroup ⊔ (U : Subgroup G) = B.toSubgroup ⊔ (U : Subgroup G) := by
    intro U
    have hcm : ∀ C : Subgroup G,
        (layerImage C U).comap (QuotientGroup.mk' (U : Subgroup G)) = C ⊔ (U : Subgroup G) := by
      intro C
      rw [layerImage, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    rw [← hcm A.toSubgroup, ← hcm B.toSubgroup, h U]
  -- One inclusion, applied in both directions.
  have hle : ∀ (C D : ClosedSubgroup G),
      (∀ U : OpenNormalSubgroup G,
        C.toSubgroup ⊔ (U : Subgroup G) = D.toSubgroup ⊔ (U : Subgroup G)) →
      C.toSubgroup ≤ D.toSubgroup := by
    intro C D hCD x hx
    have hD := ProfiniteGrp.closedSubgroup_eq_sInf_open D
    rw [hD, Subgroup.mem_sInf]
    rintro N ⟨hNopen, hDN⟩
    obtain ⟨U, hU⟩ :=
      ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hNopen N.one_mem
    have hUN : (U : Subgroup G) ≤ N := fun y hy => hU hy
    have hstep : C.toSubgroup ≤ N :=
      le_sup_left.trans ((hCD U).le.trans (sup_le hDN hUN))
    exact hstep hx
  exact le_antisymm (hle A B hsup) (hle B A fun U => (hsup U).symm)

/-- **Profinite Sylow — conjugacy.** Any two `p`-Sylow subgroups of a profinite
group `G` are conjugate.

Blueprint proof: for `p`-Sylows with layer images `S_U`, `S_U'`, the conjugator
sets `C(U) = {σU : σU · S_U · σU⁻¹ = S_U'}` form a projective system of nonempty
finite sets; a thread `σ ∈ lim C(U)` conjugates one Sylow onto the other. -/
-- blueprint.tex foundations:profinite-sylow (Prop) (3)
theorem isProSylow_conjugate (H K : ClosedSubgroup G)
    (hH : IsProSylow p H) (hK : IsProSylow p K) :
    ∃ g : G, H.toSubgroup.map (MulAut.conj g).toMonoidHom = K.toSubgroup := by
  classical
  -- Layerwise conjugator sets `C U = {σ : G ⧸ U | conj σ carries S_U onto S'_U}`.
  let C : ∀ U : OpenNormalSubgroup G, Set (G ⧸ (U : Subgroup G)) :=
    fun U => {σ | (layerImage H.toSubgroup U).map (MulAut.conj σ).toMonoidHom
                    = layerImage K.toSubgroup U}
  -- Each `C U` is nonempty by finite Sylow conjugacy at the layer `G ⧸ U`.
  have hCne : ∀ U, (C U).Nonempty := by
    intro U
    obtain ⟨σ, hσ⟩ := finite_sylow_conj (hH.isProP U) (hH.indexPrimeToP U)
      (hK.isProP U) (hK.indexPrimeToP U)
    exact ⟨σ, hσ⟩
  -- The transition maps carry `C V` into `C U` for `V ≤ U`.
  have hcompat : ∀ ⦃U V : OpenNormalSubgroup G⦄ (h : V ≤ U) {σ : G ⧸ (V : Subgroup G)},
      σ ∈ C V → quotientProj h σ ∈ C U := by
    intro U V h σ hσ
    have hσ' : (layerImage H.toSubgroup V).map (MulAut.conj σ).toMonoidHom
        = layerImage K.toSubgroup V := hσ
    change (layerImage H.toSubgroup U).map (MulAut.conj (quotientProj h σ)).toMonoidHom
          = layerImage K.toSubgroup U
    rw [← layerImage_quotientProj h H.toSubgroup, ← layerImage_quotientProj h K.toSubgroup,
        ← map_conj_comm (quotientProj h) (layerImage H.toSubgroup V) σ, hσ']
  -- Reconstruct a global conjugator `g ∈ G` by compactness (finite-intersection property).
  have : Nonempty (OpenNormalSubgroup G) :=
    ⟨{ toSubgroup := ⊤
       isOpen' := isOpen_univ
       isNormal' := inferInstance }⟩
  let t : OpenNormalSubgroup G → Set G := fun U => (QuotientGroup.mk' (U : Subgroup G)) ⁻¹' C U
  have htcl : ∀ U, IsClosed (t U) := by
    intro U
    have : DiscreteTopology (G ⧸ (U : Subgroup G)) :=
      QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
    exact (isClosed_discrete _).preimage QuotientGroup.continuous_mk
  have htc : ∀ U, IsCompact (t U) := fun U => (htcl U).isCompact
  have htn : ∀ U, (t U).Nonempty := by
    intro U
    obtain ⟨σ, hσ⟩ := hCne U
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (U : Subgroup G) σ
    exact ⟨g, hσ⟩
  have htd : Directed (· ⊇ ·) t := by
    intro U V
    refine ⟨U ⊓ V, ?_, ?_⟩
    · intro g hg
      have := hcompat inf_le_left hg
      rwa [quotientProj_mk] at this
    · intro g hg
      have := hcompat inf_le_right hg
      rwa [quotientProj_mk] at this
  obtain ⟨g, hg⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn htc htcl
  rw [Set.mem_iInter] at hg
  -- `g` conjugates each layer image `S_U` onto `S'_U`; assemble via layer determination.
  refine ⟨g, ?_⟩
  have hcont : Continuous ⇑(MulAut.conj g).toMonoidHom := by
    have hfun : ⇑(MulAut.conj g).toMonoidHom = fun x : G => g * x * g⁻¹ := by
      funext x; simp [MulAut.conj_apply]
    rw [hfun]; fun_prop
  have hclosed :
      IsClosed ((H.toSubgroup.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by
    rw [Subgroup.coe_map]
    exact (H.isClosed'.isCompact.image hcont).isClosed
  have hlayer : ∀ U : OpenNormalSubgroup G,
      layerImage (H.toSubgroup.map (MulAut.conj g).toMonoidHom) U = layerImage K.toSubgroup U := by
    intro U
    have e1 : layerImage (H.toSubgroup.map (MulAut.conj g).toMonoidHom) U
        = (layerImage H.toSubgroup U).map
            (MulAut.conj (QuotientGroup.mk' (U : Subgroup G) g)).toMonoidHom := by
      rw [layerImage, map_conj_comm (QuotientGroup.mk' (U : Subgroup G)) H.toSubgroup g]
    rw [e1]
    exact hg U
  exact toSubgroup_eq_of_layerImage ⟨_, hclosed⟩ K hlayer

omit [T2Space G] [Fact (Nat.Prime p)] in
attribute [local instance] Fintype.ofFinite in
/-- **The coefficient-trace order `m = [V : Gₚ ∩ V]` is prime to `p`**
(`foundations:res-sylow`, res-sylow bridge crux (a-i)).

For an open normal `V` and a pro-`p` Sylow `Gₚ`, the coefficient trace
`A^{Gₚ ∩ V} → A^V` used in the coefficient-change injectivity argument averages
over `V ⧸ (Gₚ ∩ V)`, of order `m = [V : Gₚ ∩ V] = [Gₚ V : Gₚ]`.  This lemma
records that `m` is prime to `p`.

Mathematically `m` is a factor of the (supernatural) index `[G : Gₚ]`, which is
prime to `p`.  In the finitary `Nat`-index encoding this requires `m` to be
*finite*: if `Gₚ ∩ V` had infinite index in `V` then `Nat.card (V ⧸ Gₚ∩V) = 0`
and `p ∣ 0` would hold.  Finiteness of `m` is exactly the standing hypothesis
under which the trace of task `-2` is defined at all (the sum over `V/(Gₚ∩V)`
is a finite sum), so we take it as an instance argument.  NB: finiteness of
`m` forces `Gₚ ∩ V` (hence `Gₚ`) to be *open*; the claim in earlier task notes
that `[V : Gₚ∩V]` is automatically finite because `G/V` is finite is **false**
in general (e.g. `G = ℤ_ℓ`, `Gₚ = 1`), which is why the hypothesis is explicit.

Proof: choose an open normal `U ⊆ Gₚ ∩ V` (possible since `Gₚ ∩ V` is closed of
finite index, hence open).  Then `layerImage Gₚ U` has index `[G : Gₚ]`, so
`p ∤ [G : Gₚ]` by `IsProSylow.indexPrimeToP`.  A diamond computation
(`relindex_mul_index` / `inf_relIndex_left` / `relIndex_sup_right`, using
`V ⊴ G`) gives `[G : Gₚ] = m · [G : Gₚ V]`, whence `m ∣ [G : Gₚ]` and
`p ∤ m`. -/
-- blueprint.tex foundations:res-sylow (Prop) — the coeff-trace order is prime to p
theorem coeffTraceOrder_primeToP (Gₚ : ClosedSubgroup G) (hGp : IsProSylow p Gₚ)
    (V : OpenNormalSubgroup G)
    [Finite ((V : Subgroup G) ⧸
      ((Gₚ.toSubgroup ⊓ (V : Subgroup G)).subgroupOf (V : Subgroup G)))] :
    ¬ p ∣ Nat.card ((V : Subgroup G) ⧸
      ((Gₚ.toSubgroup ⊓ (V : Subgroup G)).subgroupOf (V : Subgroup G))) := by
  set H := Gₚ.toSubgroup with hHdef
  set W := (V : Subgroup G) with hWdef
  have : W.Normal := inferInstanceAs ((V : Subgroup G).Normal)
  -- goal in `relIndex` form
  rw [← Subgroup.index_eq_card, ← Subgroup.relIndex]
  -- abbreviations for the two indices in the diamond
  set m := (H ⊓ W).relIndex W with hmdef
  set r := W.relIndex H with hrdef
  -- `W` (open) has finite index in `G`
  have : Finite (G ⧸ W) := instFiniteQuotientOpenNormal V
  have hWidx : W.index ≠ 0 := by
    simp [Subgroup.index]
  -- `m ≠ 0` from the finiteness hypothesis
  have hm0 : m ≠ 0 := by
    rw [hmdef]
    simpa [Subgroup.relIndex, Subgroup.index] using
      (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩ :
        Nat.card (↥W ⧸ (H ⊓ W).subgroupOf W) ≠ 0)
  -- tower/diamond identities
  have e1 : m * W.index = (H ⊓ W).index := Subgroup.relIndex_mul_index inf_le_right
  have e2 : r * H.index = (H ⊓ W).index := by
    have := Subgroup.relIndex_mul_index (H := H ⊓ W) (K := H) inf_le_left
    rwa [Subgroup.inf_relIndex_left] at this
  have e3 : r * (H ⊔ W).index = W.index := by
    have := Subgroup.relIndex_mul_index (H := W) (K := H ⊔ W) le_sup_right
    rwa [Subgroup.relIndex_sup_right] at this
  have hr : r ≠ 0 := by
    intro h; rw [h, zero_mul] at e3; exact hWidx e3.symm
  -- diamond: `[G:Gₚ] = m · [G:Gₚ V]`
  have key : m * (H ⊔ W).index = H.index := by
    have ha : m * W.index = r * H.index := by rw [e1, e2]
    have hb : m * (r * (H ⊔ W).index) = r * H.index := by rw [e3]; exact ha
    have hc : r * (m * (H ⊔ W).index) = r * H.index := by rw [← hb]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr) hc
  have hdvd : m ∣ H.index := ⟨(H ⊔ W).index, key.symm⟩
  -- `Gₚ ∩ V` is closed of finite index, hence open, and contains an open normal `U`
  have : (H ⊓ W).FiniteIndex := ⟨by rw [← e1]; exact mul_ne_zero hm0 hWidx⟩
  have hclosed : IsClosed ((H ⊓ W : Subgroup G) : Set G) :=
    Gₚ.isClosed'.inter V.toOpenSubgroup.isClosed
  have hopen : IsOpen ((H ⊓ W : Subgroup G) : Set G) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ hclosed
  obtain ⟨U, hUsub⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen (H ⊓ W).one_mem
  have hUleHW : (U : Subgroup G) ≤ H ⊓ W := fun x hx => hUsub hx
  have hUleH : (U : Subgroup G) ≤ H := le_trans hUleHW inf_le_left
  -- `layerImage Gₚ U` has index `[G:Gₚ]`
  have hlayer : (layerImage H U).index = H.index := by
    have hrange : (QuotientGroup.mk' (U : Subgroup G)).range = ⊤ := by
      rw [MonoidHom.range_eq_top]; exact QuotientGroup.mk'_surjective _
    rw [layerImage, Subgroup.index_map, QuotientGroup.ker_mk', hrange,
      Subgroup.index_top, mul_one, sup_of_le_left hUleH]
  have hpH : ¬ p ∣ H.index := by
    have := hGp.indexPrimeToP U
    rwa [hlayer] at this
  exact fun hpm => hpH (dvd_trans hpm hdvd)

end Profinite

/-! ## Restriction injectivity on the `p`-part — open subgroup case (`foundations:res-sylow`)

This is the profinite `n ≥ 1`, *open* subgroup regime of the blueprint node
`foundations:res-sylow` (blueprint.tex, Prop). For an open subgroup `H ⊆ G`
with `[G : H]` prime to `p` (in particular an open `p`-Sylow), restriction is
injective on the `p`-primary part of cohomology and corestriction is onto it.
The argument is immediate from the index identity
`cor ∘ res = [G : H]` (`TateCohomology.cor_comp_res`, foundations-9-3) together
with the algebraic transfer engine of `SylowTransfer.lean` (foundations-13-3-1):
multiplication by `[G : H]` (prime to `p`) is an automorphism of the `p`-primary
component. No colimit machinery is needed in the open case.

An *open* subgroup of a compact (profinite) group has finite index, so the
openness hypothesis of the blueprint is captured here by the finite-quotient
instance `[Finite (G ⧸ H)]` / `[Finite (G ⧸ H)]` (equivalently `H` of finite
index): this is exactly what makes `cor` and the index `[G : H]` available. An
open `p`-Sylow `Gₚ` (`IsProSylow`, foundations-13-1) is precisely such an `H`
with `¬ p ∣ [G : Gₚ]`. -/

section ResSylowOpen

open TateCohomology

variable {k : Type u} [CommRing k]
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable (A : Rep.{u} k G) (p : ℕ) [Fact p.Prime]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
attribute [local instance] Fintype.ofFinite in
/-- Pointwise form of the index identity `cor ∘ res = [G : H]` for an open
subgroup `H`, as a statement about the underlying additive maps: applying `res`
and then `cor` to a cohomology class multiplies it by the finite index. -/
-- blueprint.tex foundations:res-sylow (Prop): pointwise `cor ∘ res = [G:H]`.
theorem cor_res_apply_of_open (H : Subgroup G) [Finite (G ⧸ H)] (n : ℕ)
    (x : groupCohomology A n) :
    (cor A H n).hom ((res A H n).hom x) = H.index • x := by
  have h := cor_comp_res A H n
  have := congrArg (fun φ : groupCohomology A n ⟶ groupCohomology A n => φ.hom x) h
  simpa using this

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
attribute [local instance] Fintype.ofFinite in
/-- **`foundations:res-sylow`, open case — restriction is injective on the
`p`-part.** For a profinite group `G`, discrete `G`-module `A`, and an *open*
subgroup `H ⊆ G` whose index `[G : H]` is prime to `p`, restriction
`res : Hⁿ(G, A) → Hⁿ(H, A)` is injective on the `p`-primary component
`Hⁿ(G, A)(p)`. -/
-- blueprint.tex foundations:res-sylow (Prop)
theorem res_injOn_primaryComponent_of_open (H : Subgroup G) [Finite (G ⧸ H)]
    (hp : ¬ p ∣ H.index) (n : ℕ) :
    ∀ x ∈ AddCommGroup.primaryComponent (groupCohomology A n) p,
      (res A H n).hom x = 0 → x = 0 := by
  -- [Finite migration] do NOT add a local `haveI : Fintype (G ⧸ H)`: it creates an fvar
  -- instance that `cor A H n` in the goal picks up, while `cor_res_apply_of_open` re-synthesizes
  -- `Fintype.ofFinite (G ⧸ H)` from the file attribute — the two `cor` occurrences then carry
  -- non-syntactically-equal (data) Fintype terms. Relying on the file-wide `ofFinite` attribute
  -- makes both synthesize the identical instance.
  exact injective_on_primaryComponent_of_comp p
    (M := groupCohomology A n) (N := groupCohomology (Rep.res H.subtype A) n)
    (res A H n).hom.toAddMonoidHom (cor A H n).hom.toAddMonoidHom
    (cor_res_apply_of_open A H n) hp

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
attribute [local instance] Fintype.ofFinite in
/-- **`foundations:res-sylow`, open case — corestriction is onto the `p`-part.**
For a profinite group `G`, discrete `G`-module `A`, and an *open* subgroup
`H ⊆ G` whose index `[G : H]` is prime to `p`, corestriction
`cor : Hⁿ(H, A) → Hⁿ(G, A)` maps onto the `p`-primary component
`Hⁿ(G, A)(p)`. -/
-- blueprint.tex foundations:res-sylow (Prop)
theorem cor_surjOn_primaryComponent_of_open (H : Subgroup G) [Finite (G ⧸ H)]
    (hp : ¬ p ∣ H.index) (n : ℕ) :
    ∀ y ∈ AddCommGroup.primaryComponent (groupCohomology A n) p,
      ∃ z, (cor A H n).hom z = y := by
  exact surjective_onto_primaryComponent_of_comp p
    (M := groupCohomology A n) (N := groupCohomology (Rep.res H.subtype A) n)
    (res A H n).hom.toAddMonoidHom (cor A H n).hom.toAddMonoidHom
    (cor_res_apply_of_open A H n) hp

end ResSylowOpen

section FiniteTate

/-!
## The finite-group / Tate range of `foundations:res-sylow`

For a *finite* group `G` (`[Finite G]`), a discrete `G`-module `A : Rep k G`, a
prime `p`, and any subgroup `H` whose index `[G:H]` is prime to `p` (in
particular a Sylow `p`-subgroup of `G`), the Tate restriction `res^G_H` is
injective on the `p`-primary part of `Ĥⁿ(G,A)` for every `n ∈ ℤ`, and the Tate
corestriction `cor^H_G` maps onto it.  Both statements are immediate from the
index identity `tateCor ∘ tateRes = [G:H] • 𝟙` (`tateCor_comp_tateRes`,
foundations-10-2) together with the algebraic `p`-primary transfer engine
(`SylowTransfer.lean`, foundations-13-3-1).
-/

open CategoryTheory CategoryTheory.Limits TateCohomology

variable {k : Type u} {G : Type u} [CommRing k] [Group G] [Finite G]
variable (A : Rep k G) (H : Subgroup G) [Finite ↥H]
variable (p : ℕ) [Fact p.Prime]

attribute [local instance] Fintype.ofFinite in
-- blueprint.tex foundations:res-sylow (Prop)
/-- **`cor ∘ res = [G:H]` at the level of underlying additive maps** on
`Ĥⁿ(G,A)`.  This is `tateCor_comp_tateRes` (foundations-10-2) evaluated on
elements, converting the categorical composite `tateRes ≫ tateCor` and the
scalar `[G:H] • 𝟙` into the pointwise identity the transfer engine consumes. -/
theorem tateCor_tateRes_apply (n : ℤ) (x : _root_.tateCohomology A n) :
    (tateCor A H n).hom ((tateRes A H n).hom x) = H.index • x := by
  have h := congrArg
    (fun φ : _root_.tateCohomology A n ⟶ _root_.tateCohomology A n => φ.hom x)
    (tateCor_comp_tateRes A H n)
  simpa using h

attribute [local instance] Fintype.ofFinite in
-- blueprint.tex foundations:res-sylow (Prop)
/-- **Restriction is injective on the `p`-part (finite `G`, Tate range).**
For finite `G` and `[G:H]` prime to `p`, the Tate restriction `res^G_H` is
injective on `AddCommGroup.primaryComponent (Ĥⁿ(G,A)) p`, for every `n ∈ ℤ`. -/
theorem tateRes_injective_on_primaryComponent (hp : ¬ p ∣ H.index) (n : ℤ) :
    ∀ x ∈ AddCommGroup.primaryComponent (_root_.tateCohomology A n) p,
      (tateRes A H n).hom x = 0 → x = 0 :=
  injective_on_primaryComponent_of_comp p
    (tateRes A H n).hom.toAddMonoidHom (tateCor A H n).hom.toAddMonoidHom
    (tateCor_tateRes_apply A H n) hp

attribute [local instance] Fintype.ofFinite in
-- blueprint.tex foundations:res-sylow (Prop)
/-- **Corestriction is onto the `p`-part (finite `G`, Tate range).**
For finite `G` and `[G:H]` prime to `p`, every element of the `p`-primary part
`AddCommGroup.primaryComponent (Ĥⁿ(G,A)) p` is `cor^H_G z` for some
`z ∈ Ĥⁿ(H,A)`, for every `n ∈ ℤ`. -/
theorem tateCor_surjective_onto_primaryComponent (hp : ¬ p ∣ H.index) (n : ℤ) :
    ∀ y ∈ AddCommGroup.primaryComponent (_root_.tateCohomology A n) p,
      ∃ z, (tateCor A H n).hom z = y :=
  surjective_onto_primaryComponent_of_comp p
    (tateRes A H n).hom.toAddMonoidHom (tateCor A H n).hom.toAddMonoidHom
    (tateCor_tateRes_apply A H n) hp

end FiniteTate

section FiniteSylowVanish

/-!
## The finite-group case of `foundations:sylow-vanish`

For a *finite* group `G`, a discrete `G`-module `A` and `n ∈ ℤ`: if
`Ĥⁿ(G_p, A) = 0` for every prime `p` (with `G_p` a `p`-Sylow subgroup of `G`),
then `Ĥⁿ(G, A) = 0`.  This is the finite-group regime of the blueprint
corollary; the profinite regime (`n ≥ 1`) is deferred to `foundations-13-4-1`.
-/

open CategoryTheory CategoryTheory.Limits TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

attribute [local instance] Fintype.ofFinite in
-- blueprint.tex foundations:sylow-vanish (Cor)
/-- **Sylow-vanishing criterion (finite `G`).**  For a finite group `G`, a
discrete `G`-module `A` and any `n ∈ ℤ`: if the Tate cohomology `Ĥⁿ(G_p, A)`
vanishes for every prime `p` and every `p`-Sylow subgroup `G_p ⊆ G`, then
`Ĥⁿ(G, A) = 0`.

Proof: `Ĥⁿ(G, A)` is annihilated by `#G` (`card_smul_tateCohomology`), so each
element is a torsion element; its `p`-primary part injects into `Ĥⁿ(G_p, A) = 0`
by the restriction injectivity on the `p`-part
(`tateRes_injective_on_primaryComponent`, using `[G:G_p]` prime to `p`), hence is
zero for every prime `p`; a torsion element all of whose primary parts vanish is
itself zero (`eq_zero_of_smul_eq_zero_of_primaryComponent_trivial`). -/
theorem isZero_tateCohomology_of_sylow_vanish (A : Rep k G) (n : ℤ)
    (hSylow : ∀ p : ℕ, p.Prime → ∀ (P : Sylow p G) [Finite ↥(P : Subgroup G)],
      IsZero (_root_.tateCohomology (Rep.res (P : Subgroup G).subtype A) n)) :
    IsZero (_root_.tateCohomology A n) := by
  classical
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ z : _root_.tateCohomology A n, z = 0 by rw [h x, h y]
  intro z
  refine eq_zero_of_smul_eq_zero_of_primaryComponent_trivial
    (M := _root_.tateCohomology A n) (Fintype.card G) Fintype.card_ne_zero ?_
    (card_smul_tateCohomology A n z)
  intro q hq _ y hy
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P⟩ : Nonempty (Sylow q G) := inferInstance
  have : Fintype ↥(P : Subgroup G) := Fintype.ofFinite _
  have hqi : ¬ q ∣ (P : Subgroup G).index := P.not_dvd_index
  have hres0 : (tateRes A (P : Subgroup G) n).hom y = 0 := by
    have hz := hSylow q hq P
    rw [ModuleCat.isZero_iff_subsingleton] at hz
    exact Subsingleton.elim _ _
  exact tateRes_injective_on_primaryComponent A (P : Subgroup G) q hqi n y hy hres0

end FiniteSylowVanish

end TateCohomology
