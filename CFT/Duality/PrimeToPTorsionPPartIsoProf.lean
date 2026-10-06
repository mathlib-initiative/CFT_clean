/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.PrimeToPTorsionTateVanish
import CFT.Duality.PrimeToPTorsionPPartIsoDisc
import CFT.Duality.TateFunctorialityContinuity
import CFT.ClassFormations.ProfinitePSylow
import CFT.ClassFormations.ProfinitePSylowExact
import CFT.ClassFormations.NakayamaTateProfiniteTarget
import CFT.ProfiniteCohomology.TateLES
import CFT.ProfiniteCohomology.LayerShortExact
import CFT.ProfiniteCohomology.SeamPSylowForward

/-!
# Part 10: the A-side `p`-primary iso via `q`, profinite regime `j ≤ 0`

This module carries out the **profinite** half of Step 3 of the abstract duality
theorem (blueprint.tex `\label{dual:abstract}` (ii) Step 3, first half, lines
~8531–8541): for a finitely generated discrete `A : Rep ℤ G` and a prime `p`, the
quotient map `q : A ⟶ A ⧸ T_{p'}` induces a `p`-primary **isomorphism**
`Ĥʲ(G,A)(p) ≅ Ĥʲ(G, A ⧸ T_{p'})(p)` in every degree `j ≤ 0`, where `X(p)` is the
profinite `p`-Sylow `abelianProfinitePSylow` (the `j ≤ 0` model of
`CFT/Duality/PrimaryComponent.lean`).  Here `j = 2 - i`, so this covers all
`i ≥ 2`.  Together with `dual-5-1-2-2-2-1` (the discrete regime `j ≥ 1`) this
covers all degrees.

## The map `aSidePSylowQMap`

The deliverable AddEquiv is packaged from the restriction of the underlying
additive map of `tateProfiniteMap A (A ⧸ T_{p'}) q j` to the profinite `p`-Sylow
subgroups.  This restriction is *exactly* the profinite `p`-Sylow functor
`pSylowMap` (`CFT/ClassFormations/ProfinitePSylowExact.lean`) applied to
`(tateProfiniteMap …).hom.toAddMonoidHom`; but `pSylowMap` carries the profinite
topology instances of `↥(tateProfinite A j)` in its signature, and those live only
as the *local* `aSideTopologyNonpos` (`CFT/ClassFormations/NakayamaTateProfiniteTarget.lean`),
not as global instances on the `ModuleCat`-carrier `↥(tateProfinite A j)`.  To keep
the deliverable statement topology-free we build the same `AddMonoidHom.codRestrict`
inline (`aSidePSylowQMap`); it is definitionally the `pSylowMap` construction.

## Route (see child tasks)

1. **Continuity of the direct-model functoriality map** (`dual-5-1-2-2-2-2-1`):
   the underlying map `(tateProfiniteMap A B f j).hom` is continuous for
   `aSideTopologyNonpos` (`j ≤ 0`); this is the reusable infra input for both the
   injectivity and the surjectivity retraction-correction arguments.
2. **Injectivity** (`dual-5-1-2-2-2-2-2`): from `Function.Exact i_* q_*`
   (`tateProfiniteLES_exact₂`, `n ≤ 0`, no `U₀`), with the source `p`-Sylow of
   `Ĥʲ(G, T_{p'})` trivial (`primeToPTorsion_tate_abelianProfinitePSylow_eq_bot`)
   and the canonical retraction `pSylowRetraction` on the profinite (`j ≤ 0`)
   groups `Ĥʲ(G,T_{p'})`, `Ĥʲ(G,A)` correcting a preimage into the `p`-Sylow.
3. **Surjectivity** (`dual-5-1-2-2-2-2-3`): for `y ∈ Ĥʲ(G,A/T)(p)`, the connecting
   map sends `y` into `Ĥʲ⁺¹(G,T_{p'})(p) = ⊥`
   (`map_mem_abelianProfinitePSylow` + the flanking vanish, uniform in `j`, so no
   topology is needed at the target of `δ` and the degree-`0` seam
   `Ĥ¹(G,T_{p'})` — discrete — is handled uniformly), hence `δ y = 0` and
   `y ∈ ker δ = range q_*` (LES exactness at `Ĥʲ(G,A/T)`); the retraction on the
   profinite groups `Ĥʲ(G,A)`, `Ĥʲ(G,A/T)` then corrects the preimage into the
   `p`-Sylow.
4. **Package** the bijective `aSidePSylowQMap` as an `AddEquiv`
   (`AddEquiv.ofBijective`), per degree `j ≤ 0`.

Steps 2–3 are the mathematical content and are deferred to the proof children;
Step 4 (the `AddEquiv` packaging) and the `aSidePSylowQMap` construction are
machine-checked here.

## Reuse

* `abelianProfinitePSylow` / `map_mem_abelianProfinitePSylow` / `pSylowMap`
  (`CFT/ClassFormations/ProfinitePSylow.lean`, `…/ProfinitePSylowExact.lean`).
* `tateProfiniteMap` (`CFT/ProfiniteCohomology/TateFunctor.lean`).
* `primeToPTorsionSES` / `quotientMap` / `quotientByPrimeToPTorsion`
  (`CFT/Duality/PrimeToPTorsion.lean`) and
  `primeToPTorsion_tate_abelianProfinitePSylow_eq_bot`
  (`CFT/Duality/PrimeToPTorsionTateVanish.lean`).
-/

open CategoryTheory CategoryTheory.Limits
open CFT.ClassFormations CFT.ProfiniteCohomology

namespace CFT.Duality

universe u

-- Pin the `Rep`-carried `ℤ`-module structure `Rep.hV2` (matching
-- `CFT/Duality/PrimeToPTorsion.lean` and `CFT/Duality/PrimeToPTorsionTateVanish.lean`)
-- so the `Module.Finite ℤ A.V` hypothesis used here agrees with the upstream
-- vanishing lemmas (avoids the ℤ-module diamond `Rep.hV2` vs `AddCommGroup.toIntModule`).
-- Pin the `Rep`-carried `ℤ`-module structure `Rep.hV2` (matching the upstream
-- `CFT/Duality/PrimeToPTorsion*.lean` vanishing lemmas), so the `Module.Finite ℤ A.V`
-- hypothesis and all `A.V`-form Duality lemmas resolve at `Rep.hV2`.  The
-- `↥`-carrier form `Module.Finite ℤ A` consumed by the profinite topology API and
-- `tateProfiniteLES_exact₂` is rebuilt through the `AddGroup.FG` bridge
-- (`moduleFinite_of_addGroupFG ∘ addGroupFG_of_moduleFinite`) inside the proof.
attribute [local instance 100000] Rep.hV2

section IsoProf

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The categorical middle-node `ShortComplex.Exact` gives `Function.Exact` of the
underlying additive maps. Same bridge as `CFT/Duality/PrimeToPTorsionPPartIsoDisc.lean`. -/
private theorem exact_bridge {M N P : ModuleCat.{0} ℤ} (f : M ⟶ N) (g : N ⟶ P)
    (hz : f ≫ g = 0) (hE : (ShortComplex.mk f g hz).Exact) :
    Function.Exact f.hom.toAddMonoidHom g.hom.toAddMonoidHom :=
  (LinearMap.exact_iff).mpr (ShortComplex.Exact.moduleCat_range_eq_ker hE).symm

variable (p : ℕ) (hp : p.Prime) (A : Rep ℤ G)

/-- The additive map `q_* : Ĥʲ(G,A) →+ Ĥʲ(G, A ⧸ T_{p'})` underlying the profinite
Tate functoriality of the quotient morphism `q`, restricted to the profinite
`p`-Sylow subgroups.  Definitionally the profinite `p`-Sylow functor `pSylowMap`
(`CFT/ClassFormations/ProfinitePSylowExact.lean`) applied to the continuous
underlying map of `tateProfiniteMap A (A ⧸ T_{p'}) q j`, written inline via
`AddMonoidHom.codRestrict` so the type stays topology-free. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`q_*` on `p`-Sylow parts, profinite regime `j ≤ 0`)
-- PORT (PORT_STANDARD.md rule 2): `@[implicit_reducible]`, the inline body of the tagged
-- `pSylowMap` (a `codRestrict` of a known composite).
@[implicit_reducible]
noncomputable def aSidePSylowQMap (j : ℤ) :
    abelianProfinitePSylow p ↥(tateProfinite A j) →+
      abelianProfinitePSylow p ↥(tateProfinite (quotientByPrimeToPTorsion p hp A) j) :=
  (((tateProfiniteMap A (quotientByPrimeToPTorsion p hp A)
        (quotientMap p hp A) j).hom.toAddMonoidHom).comp
      (abelianProfinitePSylow p ↥(tateProfinite A j)).subtype).codRestrict
    _ (fun x => map_mem_abelianProfinitePSylow
        (tateProfiniteMap A (quotientByPrimeToPTorsion p hp A)
          (quotientMap p hp A) j).hom.toAddMonoidHom p x.2)

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem aSidePSylowQMap_coe (j : ℤ)
    (x : abelianProfinitePSylow p ↥(tateProfinite A j)) :
    (aSidePSylowQMap p hp A j x : ↥(tateProfinite (quotientByPrimeToPTorsion p hp A) j))
      = (tateProfiniteMap A (quotientByPrimeToPTorsion p hp A)
          (quotientMap p hp A) j).hom (x : ↥(tateProfinite A j)) := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The three corners of `primeToPTorsionSES` are finitely generated over `ℤ` (for the `Rep`
carriers' `ℤ`-module `Rep.hV2`), the finiteness the integral Tate LES lemmas consume. Shared setup
of the three `aSidePSylowQMap` bijectivity proofs. -/
private theorem primeToPTorsionSES_finite [Module.Finite ℤ A.V] :
    Module.Finite ℤ (primeToPTorsionSES p hp A).X₁ ∧
      Module.Finite ℤ (primeToPTorsionSES p hp A).X₂ ∧
      Module.Finite ℤ (primeToPTorsionSES p hp A).X₃ :=
  ⟨moduleFinite_of_addGroupFG _ (primeToPTorsion_addGroupFG p hp A), ‹_›,
    moduleFinite_of_addGroupFG _
      (addGroupFG_of_moduleFinite (quotientByPrimeToPTorsion_finiteModule p hp A))⟩

omit [TotallyDisconnectedSpace G] in
include hp in
/-- `exact_pSylowMap` for maps between non-positive-degree Tate groups, with the profinite
topologies `aSideTopologyNonpos` and their structure installed internally. Shared by the
`j ≤ 0` bijectivity proofs of `aSidePSylowQMap`. -/
private theorem exact_pSylowMap_aSide {M₁ M₂ M₃ : Rep ℤ G}
    [Module.Finite ℤ M₁] [Module.Finite ℤ M₂] [Module.Finite ℤ M₃] {j₁ j₂ j₃ : ℤ}
    (h₁ : j₁ ≤ 0) (h₂ : j₂ ≤ 0) (h₃ : j₃ ≤ 0)
    (f : ↥(tateProfinite M₁ j₁) →+ ↥(tateProfinite M₂ j₂))
    (g : ↥(tateProfinite M₂ j₂) →+ ↥(tateProfinite M₃ j₃))
    (hf : @Continuous _ _ (aSideTopologyNonpos M₁ j₁ h₁) (aSideTopologyNonpos M₂ j₂ h₂) f)
    (hfg : Function.Exact f g) :
    Function.Exact (pSylowMap f p) (pSylowMap g p) := by
  let := aSideTopologyNonpos M₁ j₁ h₁
  let := aSideTopologyNonpos M₂ j₂ h₂
  let := aSideTopologyNonpos M₃ j₃ h₃
  have := isTopologicalAddGroup_aSide M₁ j₁ h₁
  have := isTopologicalAddGroup_aSide M₂ j₂ h₂
  have := isTopologicalAddGroup_aSide M₃ j₃ h₃
  have := compactSpace_aSide M₁ j₁ h₁
  have := compactSpace_aSide M₂ j₂ h₂
  have := compactSpace_aSide M₃ j₃ h₃
  have := t2Space_aSide M₁ j₁ h₁
  have := t2Space_aSide M₂ j₂ h₂
  have := t2Space_aSide M₃ j₃ h₃
  have := totallyDisconnectedSpace_tateProfiniteOfGrp (aSideAddEquiv M₁ j₁ h₁)
  have := totallyDisconnectedSpace_tateProfiniteOfGrp (aSideAddEquiv M₂ j₂ h₂)
  have := totallyDisconnectedSpace_tateProfiniteOfGrp (aSideAddEquiv M₃ j₃ h₃)
  exact exact_pSylowMap hp f g hf hfg

/-- **Injectivity of `q_*` on profinite `p`-Sylow parts** (`j ≤ 0`).  Exactness at
`Ĥʲ(G,A)` (`tateProfiniteLES_exact₂`) gives `Function.Exact i_* q_*`; the source
`p`-Sylow `abelianProfinitePSylow p Ĥʲ(G, T_{p'}) = ⊥`
(`primeToPTorsion_tate_abelianProfinitePSylow_eq_bot`), and the canonical
`pSylowRetraction` on the profinite (`j ≤ 0`) groups corrects a preimage into the
`p`-Sylow, so `q_*` is injective on `p`-Sylow parts. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`q_*` injective on profinite `p`-Sylow, `j ≤ 0`)
theorem aSidePSylowQMap_injective [Module.Finite ℤ A.V] (hA : IsDiscrete A)
    (j : ℤ) (hj : j ≤ 0) :
    Function.Injective (aSidePSylowQMap p hp A j) := by
  have hSE : (primeToPTorsionSES p hp A).ShortExact := primeToPTorsionSES_shortExact p hp A
  have hd₁ : IsDiscrete (primeToPTorsionSubrep p hp A) :=
    isDiscrete_primeToPTorsionSubrep p hp A hA
  have hd₃ : IsDiscrete (quotientByPrimeToPTorsion p hp A) :=
    isDiscrete_quotientByPrimeToPTorsion p hp A hA
  obtain ⟨_, _, _⟩ := primeToPTorsionSES_finite p hp A
  -- Middle-node exactness `i_* ≫ q_*` (integral non-positive Tate LES, `j ≤ 0`),
  -- bridged to `Function.Exact` on the underlying additive maps.
  have hexact := exact_bridge _ _ _
    (tateProfiniteLES_exact₂ (primeToPTorsionSES p hp A) hSE hd₁ hA hd₃ j hj)
  -- Pass exactness to the profinite `p`-Sylow parts (`exact_pSylowMap`), using continuity
  -- of `i_*` (`dual-5-1-2-2-2-2-1`), the retraction-correction input.
  have hpexact := exact_pSylowMap_aSide p hp hj hj hj _ _
    (continuous_tateProfiniteMap_aSide (primeToPTorsionSubrep p hp A) A
      (primeToPTorsionIncl p hp A) j hj) hexact
  -- The source `p`-Sylow `abelianProfinitePSylow p Ĥʲ(G,T_{p'}) = ⊥` is trivial.
  have hbot : CFT.ClassFormations.abelianProfinitePSylow p
      ↥(tateProfinite (primeToPTorsionSubrep p hp A) j) = ⊥ :=
    primeToPTorsion_tate_abelianProfinitePSylow_eq_bot p hp A j
  have : Subsingleton (CFT.ClassFormations.abelianProfinitePSylow p
      ↥(tateProfinite (primeToPTorsionSubrep p hp A) j)) := by rw [hbot]; infer_instance
  exact injective_of_exact_subsingleton_left _ _ hpexact

/-- **Surjectivity of `q_*` on profinite `p`-Sylow parts, negative regime**
(`j ≤ -1`).  Here all three profinite Tate groups `Ĥʲ(G,A)`, `Ĥʲ(G,A/T)`,
`Ĥʲ⁺¹(G, T_{p'})` are profinite (`j+1 ≤ 0`), so the whole argument is the
topological `p`-Sylow functor step: from the integral profinite Tate LES
exactness at `Ĥʲ(G,A/T)` (`tateProfiniteLES_exact₃`, connecting map
`tateProfiniteδNeg`) bridged to `Function.Exact q_* δ` on the underlying additive
maps, apply the exact `p`-Sylow functor `exact_pSylowMap` (needs `q_*` continuous —
`continuous_tateProfiniteMap_aSide`) to get `Function.Exact (pSylowMap q_*)
(pSylowMap δ)`, whose target `abelianProfinitePSylow p Ĥʲ⁺¹(G, T_{p'}) = ⊥`
(`primeToPTorsion_tate_abelianProfinitePSylow_eq_bot`), so
`surjective_of_exact_subsingleton_right` forces `pSylowMap q_* = aSidePSylowQMap`
surjective. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`q_*` surjective on profinite `p`-Sylow, `j ≤ -1`)
theorem aSidePSylowQMap_surjective_neg [Module.Finite ℤ A.V] (hA : IsDiscrete A)
    (j : ℤ) (hj : j ≤ -1) :
    Function.Surjective (aSidePSylowQMap p hp A j) := by
  have hj0 : j ≤ 0 := by omega
  have hj1 : j + 1 ≤ 0 := by omega
  have hSE : (primeToPTorsionSES p hp A).ShortExact :=
    primeToPTorsionSES_shortExact p hp A
  have hd₁ : IsDiscrete (primeToPTorsionSubrep p hp A) :=
    isDiscrete_primeToPTorsionSubrep p hp A hA
  have hd₃ : IsDiscrete (quotientByPrimeToPTorsion p hp A) :=
    isDiscrete_quotientByPrimeToPTorsion p hp A hA
  obtain ⟨_, _, _⟩ := primeToPTorsionSES_finite p hp A
  -- Trivializing open normal subgroup `U₀` fixing all three modules.
  obtain ⟨U₀, h₁, h₂, h₃⟩ :=
    exists_trivializingSubgroup_int (primeToPTorsionSES p hp A) hd₁ hA hd₃
  -- Categorical exactness at `Ĥʲ(G, A/T)` (`q_*` then `δ = tateProfiniteδNeg`).
  have hE := tateProfiniteLES_exact₃ (primeToPTorsionSES p hp A) hSE U₀ h₁ h₂ h₃ j hj
  -- Bridge to `Function.Exact` on the underlying additive maps.
  have hfexact : Function.Exact
      (tateProfiniteMap (primeToPTorsionSES p hp A).X₂ (primeToPTorsionSES p hp A).X₃
        (primeToPTorsionSES p hp A).g j).hom.toAddMonoidHom
      (tateProfiniteδNeg (primeToPTorsionSES p hp A) hSE U₀ h₁ h₂ h₃ j hj).hom.toAddMonoidHom :=
    (LinearMap.exact_iff).mpr (ShortComplex.Exact.moduleCat_range_eq_ker hE).symm
  -- Exact `p`-Sylow functor: `Function.Exact (pSylowMap q_*) (pSylowMap δ)`, using that
  -- `q_*` is continuous for the profinite topology (`dual-5-1-2-2-2-2-1`).
  have hpex := exact_pSylowMap_aSide p hp hj0 hj0 hj1 _ _
    (continuous_tateProfiniteMap_aSide A (quotientByPrimeToPTorsion p hp A)
      (quotientMap p hp A) j hj0) hfexact
  -- Target `p`-Sylow vanishes (`Ĥʲ⁺¹(G, T_{p'})(p) = ⊥`, uniform in degree).
  have hbot : abelianProfinitePSylow p
      ↥(tateProfinite (primeToPTorsionSubrep p hp A) (j + 1)) = ⊥ :=
    primeToPTorsion_tate_abelianProfinitePSylow_eq_bot p hp A (j + 1)
  have : Subsingleton ↥(abelianProfinitePSylow p
      ↥(tateProfinite (primeToPTorsionSES p hp A).X₁ (j + 1))) := by
    have hbot' : abelianProfinitePSylow p
        ↥(tateProfinite (primeToPTorsionSES p hp A).X₁ (j + 1)) = ⊥ := hbot
    rw [hbot']; infer_instance
  exact surjective_of_exact_subsingleton_right _ _ hpex

-- Long proof (41 lines, a third of them comments), the three questions. Necessary? Yes: the
-- degree-`0` seam is outside `exact_pSylowMap_aSide` (its target `Ĥ¹` is discrete), so the two
-- steps are spelled out. Extracted already: the corner finiteness (`primeToPTorsionSES_finite`)
-- shared with the `j ≤ -1` proof, and the seam inclusion `tateProfiniteδSeam_pSylow_ker_le_range`.
-- Not suboptimal or circular: it is the direct two-step argument of the docstring.
/-- **Surjectivity of `q_*` on profinite `p`-Sylow parts, degree-`0` seam**
(`j = 0`).  At `j = 0` the connecting map is the degree-`0` seam
`δ⁰ : Ĥ⁰(G,A/T) → Ĥ¹(G, T_{p'})` crossing the profinite→discrete boundary, so
`exact_pSylowMap` does not apply (its target must be profinite).  Instead:
**Step 1** — `δ⁰ y = 0` topology-free: the integral seam map `tateProfiniteδSeam`
is an additive hom, so `map_mem_abelianProfinitePSylow` lands `y` in
`abelianProfinitePSylow p Ĥ¹(G, T_{p'}) = ⊥`
(`primeToPTorsion_tate_abelianProfinitePSylow_eq_bot … 1`, uniform in degree),
forcing `δ⁰ y = 0`.  **Step 2** — the unconditional integral seam `p`-Sylow
forward inclusion `tateProfiniteδSeam_pSylow_ker_le_range`
(`ProfiniteCohomology/SeamPSylowForward.lean`; **no `p`-divisibility hypothesis on
`G`**, it performs the pro-`p`-Sylow dichotomy internally) yields a `p`-Sylow
preimage `w ∈ Ĥ⁰(G,A)` with `q_* w = ↑y` directly, so no separate retraction
correction is needed.  (This route supersedes the `-3-1-3` +
`pSylowRetraction` plan of the task description: `tateProfiniteδSeam_pSylow_ker_le_range`
returns the `p`-Sylow preimage already.  Its finite pro-`p`-Sylow branch is the
only remaining gap, tracked by `dual-5-3-1-1-2-2-1-1-1-2`.) -/
-- blueprint.tex dual:abstract (ii) Step 3 (`q_*` surjective on profinite `p`-Sylow, `j = 0` seam)
theorem aSidePSylowQMap_surjective_seam [Module.Finite ℤ A.V] (hA : IsDiscrete A)
    {j : ℤ} (hj : j = 0) :
    Function.Surjective (aSidePSylowQMap p hp A j) := by
  subst hj
  intro y
  have hSE : (primeToPTorsionSES p hp A).ShortExact :=
    primeToPTorsionSES_shortExact p hp A
  have hd₁ : IsDiscrete (primeToPTorsionSubrep p hp A) :=
    isDiscrete_primeToPTorsionSubrep p hp A hA
  have hd₃ : IsDiscrete (quotientByPrimeToPTorsion p hp A) :=
    isDiscrete_quotientByPrimeToPTorsion p hp A hA
  obtain ⟨_, _, _⟩ := primeToPTorsionSES_finite p hp A
  -- Trivializing open normal subgroup `U₀` fixing all three modules.
  obtain ⟨U₀, h₁, h₂, h₃⟩ :=
    exists_trivializingSubgroup_int (primeToPTorsionSES p hp A) hd₁ hA hd₃
  -- **Step 1 — `δ⁰ y = 0`, uniform (dissolves the seam).**  The integral seam
  -- connecting map `δ⁰ = tateProfiniteδSeam` is an additive hom, so it sends the
  -- `p`-Sylow element `y` into the `p`-Sylow of the target `Ĥ¹(G, T_{p'})`
  -- (`map_mem_abelianProfinitePSylow`), which is `⊥`
  -- (`primeToPTorsion_tate_abelianProfinitePSylow_eq_bot … 1`, unrestricted in
  -- degree).  Hence `δ⁰ y = 0` with no appeal to profiniteness of `Ĥ¹`.
  have hbot : abelianProfinitePSylow p
      ↥(tateProfinite (primeToPTorsionSubrep p hp A) 1) = ⊥ :=
    primeToPTorsion_tate_abelianProfinitePSylow_eq_bot p hp A 1
  have hδ : (tateProfiniteδSeam (primeToPTorsionSES p hp A) hSE U₀ h₁ h₂ h₃).hom
      (y : ↥(tateProfinite (quotientByPrimeToPTorsion p hp A) 0)) = 0 := by
    have hmem := map_mem_abelianProfinitePSylow
      (tateProfiniteδSeam (primeToPTorsionSES p hp A) hSE U₀ h₁ h₂ h₃).hom.toAddMonoidHom p y.2
    have hbot' : abelianProfinitePSylow p
        ↥(tateProfinite (primeToPTorsionSES p hp A).X₁ 1) = ⊥ := hbot
    rw [hbot', AddSubgroup.mem_bot] at hmem
    simpa using hmem
  -- **Step 2 — `y ∈ range q_*` on the `p`-Sylow.**  The unconditional integral
  -- seam `p`-Sylow forward inclusion `tateProfiniteδSeam_pSylow_ker_le_range`
  -- (`SeamPSylowForward.lean`; **no `p`-divisibility hypothesis on `G`**, it
  -- performs the pro-`p`-Sylow dichotomy internally) yields a `p`-Sylow preimage
  -- `w ∈ Ĥ⁰(G,A)` with `q_* w = ↑y` directly — no separate retraction correction
  -- is needed.
  obtain ⟨w, hwmem, hwval⟩ := tateProfiniteδSeam_pSylow_ker_le_range
    (primeToPTorsionSES p hp A) hSE U₀ h₁ h₂ h₃ p hp y.2 hδ
  refine ⟨⟨w, hwmem⟩, ?_⟩
  apply Subtype.ext
  rw [aSidePSylowQMap_coe]
  exact hwval

/-- **Surjectivity of `q_*` on profinite `p`-Sylow parts** (`j ≤ 0`).  For
`y ∈ Ĥʲ(G,A/T)(p)`, the connecting map `δ` lands `y` in
`abelianProfinitePSylow p Ĥʲ⁺¹(G, T_{p'}) = ⊥`
(`map_mem_abelianProfinitePSylow` + `primeToPTorsion_tate_abelianProfinitePSylow_eq_bot`,
uniform in `j`, handling the degree-`0` seam), so `δ y = 0` and `y ∈ range q_*`
(LES exactness at `Ĥʲ(G,A/T)`); the retraction on the profinite groups corrects the
preimage into the `p`-Sylow. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`q_*` surjective on profinite `p`-Sylow, `j ≤ 0`)
theorem aSidePSylowQMap_surjective [Module.Finite ℤ A.V] (hA : IsDiscrete A)
    (j : ℤ) (hj : j ≤ 0) :
    Function.Surjective (aSidePSylowQMap p hp A j) := by
  rcases eq_or_lt_of_le hj with hj0 | hjneg
  · exact aSidePSylowQMap_surjective_seam p hp A hA hj0
  · exact aSidePSylowQMap_surjective_neg p hp A hA j (by omega)

/-- **The A-side `p`-primary isomorphism via `q`, profinite regime `j ≤ 0`.**
For a finitely generated discrete `A : Rep ℤ G` and a prime `p`, the quotient map
`q : A ⟶ A ⧸ T_{p'}` induces a `p`-primary isomorphism
`Ĥʲ(G,A)(p) ≃+ Ĥʲ(G, A ⧸ T_{p'})(p)` in every degree `j ≤ 0`, where `X(p)` is the
profinite `p`-Sylow `abelianProfinitePSylow`.  Packaged from the bijective
`aSidePSylowQMap` via `AddEquiv.ofBijective`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (A-side p-primary iso via q, profinite regime j≤0)
noncomputable def aSidePPrimaryIsoProf [Module.Finite ℤ A.V] (hA : IsDiscrete A)
    (j : ℤ) (hj : j ≤ 0) :
    abelianProfinitePSylow p ↥(tateProfinite A j) ≃+
      abelianProfinitePSylow p ↥(tateProfinite (quotientByPrimeToPTorsion p hp A) j) :=
  AddEquiv.ofBijective (aSidePSylowQMap p hp A j)
    ⟨aSidePSylowQMap_injective p hp A hA j hj,
     aSidePSylowQMap_surjective p hp A hA j hj⟩

end IsoProf

end CFT.Duality
