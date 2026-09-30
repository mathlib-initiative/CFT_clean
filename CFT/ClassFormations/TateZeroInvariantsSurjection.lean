/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.TateProfiniteZeroInvLim
import CFT.ClassFormations.InvariantsCompact

/-!
# Part 9: the compact-invariants surjection `(A'')^G ↠ Θ⁰(G, A'')`

For a **level-compact** discrete `G`-module `A''` (`IsLevelCompact A''`) over a
profinite group `G`, the group of `G`-invariants `(A'')^G = invariants (A''.ρ)`
is compact (`CFT.ClassFormations.invariants_compactSpace`).  This module builds
the natural coset map
```
  q : (A'')^G ⟶ Θ⁰(G, A'') = tateProfinite A'' 0 = varprojlim_V ((A'')^G / N_{G/V}(A'')^V)
```
(send `m` to its compatible family of cosets `V ↦ [m] ∈ (A'')^G/B_V`) and proves
that it is **surjective** with kernel exactly the universal norms
`universalNorms A'' = ⋂_V N_{G/V}(A'')^V`.

The surjectivity is a compact inverse-system / Cantor-intersection argument:
because `(A'')^G` is compact Hausdorff and each denominator `B_V = N_{G/V}(A'')^V`
is closed (`tateZeroDenom_isClosed`), the family of closed cosets
`S_V = {m | [m] = x_V}` cut out by a compatible thread `(x_V)_V` is a directed
family of nonempty compact closed sets, whose intersection is therefore nonempty
(`IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed`).  Every
element of the inverse limit `tateProfinite A'' 0` thus has a *global*
representative in `(A'')^G` — there is no completion gap (contrast the
non-compact `A^G = ℤ` counterexample recorded in `TateProfiniteZeroInvLim.lean`).

This is deliverable of `class-formations-6-5-5-4-2-1-1-4`, consumed by the parent
δ⁰ assembly to *descend* the global seam map to a map out of `tateProfinite A'' 0`.

## Main results

* `CFT.ClassFormations.normFiltration_normImage_iff` — the bridge identifying the
  degree-`0` norm filtration `B_V ⊆ (A'')^G` with the finite-layer norm image
  `N_{G/V}(A'')^V` pulled back to `(A'')^G`.
* `CFT.ClassFormations.tateZeroFromInvariantsToInvLim` — the coset map `q₀` into
  the inverse-limit model (additive).
* `CFT.ClassFormations.tateZeroFromInvariants` — the coset map `q` as a
  `ℤ`-linear map into `tateProfinite A'' 0`.
* `CFT.ClassFormations.tateZeroFromInvariantsToInvLim_surjective`,
  `CFT.ClassFormations.tateZeroFromInvariants_surjective` — `q₀`/`q` are surjective.
* `CFT.ClassFormations.tateZeroFromInvariantsToInvLim_ker` —
  `ker q₀ = universalNorms A'' ∩ (A'')^G`.  Stated as an `AddSubgroup` equality to
  sidestep the `Module ℤ ↑A` diamond; since `q = equiv ∘ q₀` with `equiv`
  injective, this is the kernel of `q`.

## Note on the `Module ℤ ↑A` diamond

At `k = ℤ` the carrier `↑A` of `A : Rep ℤ G` has two non-defeq `Module ℤ`
instances (`AddCommGroup.toIntModule` vs the `Rep`'s `A.hV2`).  The additive
development (`q₀`, its surjectivity and kernel) is diamond-free; the `ℤ`-linear
`q` is packaged with `AddCommGroup.toIntModule` pinned.  A `LinearMap.ker`-as-
`Submodule` phrasing of the kernel would force reconciling the two instances via
`Subsingleton.elim`/`AddSubgroup.toIntSubmodule`; the additive kernel above
carries the identical mathematical content and is what downstream assembly uses.

## Reuse

`tateProfinite_zero_addEquiv_invLim`, `normFiltration`, `normFiltration_mono`
(`TateProfiniteZeroInvLim.lean`); `invLim`, `QuotientAddGroup.map` cutting
condition (`ProfiniteCohomology.UniversalNorms.lean`); `invariants_compactSpace`,
`invariants_t2Space`, `invariants_topologicalAddGroup`, `tateZeroDenom_isClosed`
(`InvariantsCompact.lean`); `normImage`, `universalNorms`, `mem_universalNorms`
(`ClassFormations.UniversalNorms.lean`).

-- blueprint.tex profinite-cohom:topology (ii)
-- blueprint.tex cf:tate-les-lc
-/

open CategoryTheory Rep Representation groupCohomology CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u

/-!
### Diamond-free layer (general coefficient ring `k`)

The bridge identifying `normFiltration` with `normImage`, and the closedness of
the denominator, are stated over a *general* coefficient ring `k`.  This avoids
the `Module ℤ ↑A` diamond (`AddCommGroup.toIntModule` vs the `Rep`'s `A.hV2`)
that would otherwise surface when `k = ℤ`: for general `k` there is a unique
`Module k ↑A`.
-/

section GeneralK

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep k G)

omit [TotallyDisconnectedSpace G] in
/-- **Bridge lemma.** An invariant `m ∈ (A)^G` lies in the degree-`0` norm
filtration `B_V = N_{G/V} A^V ⊆ A^G` (`normFiltration A V`, an additive subgroup
of `A^G` living in the inverse-limit model of `Θ⁰`) iff its underlying vector
lies in the finite-layer norm image `N_{G/V} A^V ⊆ A` (`normImage A V`, the
universal-norm building block).  Both are the image of `A^V` under the layer norm
`N_{G/V}`; this identifies the two encodings.
-- blueprint.tex profinite-cohom:topology (ii) (B_V = N_{G/V} A^V)
-- blueprint.tex cf:universal-norms (`N_{G/V}C^V`) -/
theorem normFiltration_normImage_iff (V : OpenNormalSubgroup G)
    (m : A.ρ.invariants) :
    m ∈ normFiltration A V ↔ (m : A) ∈ normImage A V := by
  constructor
  · intro hm
    rw [normFiltration, AddSubgroup.mem_map] at hm
    obtain ⟨y, hy, rfl⟩ := hm
    rw [Submodule.mem_toAddSubgroup, normSubmodule, LinearMap.mem_range] at hy
    obtain ⟨x, rfl⟩ := hy
    rw [normImage, Submodule.mem_map]
    exact ⟨layerNorm A V x, LinearMap.mem_range_self _ x, rfl⟩
  · intro hm
    rw [normImage, Submodule.mem_map] at hm
    obtain ⟨z, hz, hzm⟩ := hm
    rw [LinearMap.mem_range] at hz
    obtain ⟨x, rfl⟩ := hz
    rw [normFiltration, AddSubgroup.mem_map]
    refine ⟨tateNormToInvariants (Rep.quotientToInvariants A (V : Subgroup G)) x, ?_, ?_⟩
    · rw [Submodule.mem_toAddSubgroup, normSubmodule]
      exact LinearMap.mem_range_self _ x
    · exact Subtype.ext hzm

omit [TotallyDisconnectedSpace G] in
/-- **Set-level closedness of the norm filtration.** For level-compact `A`, the
denominator `B_V = N_{G/V} A^V`, as a subset of the compact Hausdorff group
`A^G`, is closed.  This is `tateZeroDenom_isClosed` transported across the bridge
`normFiltration_normImage_iff`. -/
-- blueprint.tex cf:universal-norms-lc (i) (`N_{G/U}C^U` closed in `C^G`)
theorem normFiltration_isClosed (hlc : IsLevelCompact A)
    (V : OpenNormalSubgroup G) :
    @IsClosed _ (invariantsTopology hlc) (SetLike.coe (normFiltration A V)) := by
  have hset : SetLike.coe (normFiltration A V)
      = SetLike.coe ((normImage A V).comap (A.ρ.invariants).subtype) := by
    ext m
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.subtype_apply]
    exact normFiltration_normImage_iff A V m
  rw [hset]
  exact tateZeroDenom_isClosed hlc V

/-!
#### General-`k` coset map `q₀`, its surjectivity and kernel

Over an arbitrary base ring `k`, the invariants carrier `A.ρ.invariants` is a
`Submodule k ↑A`, so there is a *unique* `Module ℤ ↥(A.ρ.invariants)` and no
`Module ℤ ↑A` diamond arises (the diamond is exclusively a `k = ℤ` phenomenon,
`AddCommGroup.toIntModule` vs `Rep.hV2`).  Hence the coset map `q₀`, its
surjectivity and its kernel — all purely additive statements on `A.ρ.invariants`
and `invLim (normFiltration A)` — go through verbatim for general `k`, without the
`tateInvariants`/`A.hV2` pinning that the `IntegerCase` section below needs.

These general-`k` siblings are the ones consumed by the `IsDiscrete`-free,
general-`k` degree-`0` seam descent (`class-formations-6-5-5-4-2-1-4-1-1-1-1`).
-/

/-- **General-`k` inverse-limit coset map** `q₀ : A^G →+ varprojlim_V (A^G / B_V)`
sending an invariant `m` to its compatible family of cosets `V ↦ [m]`.
Compatibility along the quotient transitions `A^G/B_V → A^G/B_U` is automatic
(they send `[m] ↦ [m]`).  General-`k` sibling of `tateZeroFromInvariantsToInvLim`;
since for general `k` the invariants carrier is a `Submodule k`, there is a unique
`Module ℤ` on it and no diamond, so it is stated directly on `A.ρ.invariants`. -/
-- blueprint.tex profinite-cohom:topology (ii) (`(A)^G → varprojlim (A^G/B_V)`, general base ring k)
-- blueprint.tex cf:tate-les-lc (ii)
noncomputable def tateZeroFromInvariantsToInvLimGen :
    A.ρ.invariants →+ ↥(invLim (normFiltration A)) where
  toFun m := ⟨fun V => QuotientAddGroup.mk m, by intro l n _; rfl⟩
  map_zero' := by
    apply Subtype.ext; funext V
    exact map_zero (QuotientAddGroup.mk' (normFiltration A V))
  map_add' m m' := by
    apply Subtype.ext; funext V
    exact map_add (QuotientAddGroup.mk' (normFiltration A V)) m m'

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem tateZeroFromInvariantsToInvLimGen_coe (m : A.ρ.invariants)
    (V : OpenNormalSubgroup G) :
    (tateZeroFromInvariantsToInvLimGen A m).1 V = QuotientAddGroup.mk m := rfl

omit [TotallyDisconnectedSpace G] in
/-- **General-`k` surjectivity of the inverse-limit coset map** for level-compact
`A`.  The closed cosets `S_V = {m ∈ A^G | [m] = x_V}` cut out by a compatible
thread form a directed family of nonempty compact closed subsets of the compact
Hausdorff group `A^G`, so their intersection is nonempty.  General-`k` sibling of
`tateZeroFromInvariantsToInvLim_surjective`. -/
-- blueprint.tex profinite-cohom:topology (ii)
-- (compact ⇒ global representative, general base ring k)
theorem tateZeroFromInvariantsToInvLimGen_surjective (hlc : IsLevelCompact A) :
    Function.Surjective (tateZeroFromInvariantsToInvLimGen A) := by
  let := invariantsTopology hlc
  have := invariants_compactSpace hlc
  have := invariants_t2Space hlc
  have := invariants_topologicalAddGroup hlc
  have : Nonempty (OpenNormalSubgroup G) := ⟨topOpenNormal⟩
  rintro ⟨x, hx⟩
  set t : OpenNormalSubgroup G → Set (A.ρ.invariants) :=
    fun V => {m | (QuotientAddGroup.mk m : A.ρ.invariants ⧸ normFiltration A V) = x V}
    with ht
  have htn : ∀ V, (t V).Nonempty := by
    intro V
    obtain ⟨m, hm⟩ := QuotientAddGroup.mk_surjective (x V)
    exact ⟨m, hm⟩
  have htcl : ∀ V, IsClosed (t V) := by
    intro V
    obtain ⟨m₀, hm₀⟩ := QuotientAddGroup.mk_surjective (x V)
    have hset : t V = (fun m => m - m₀) ⁻¹' (SetLike.coe (normFiltration A V)) := by
      ext m
      simp only [ht, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
      rw [← hm₀, QuotientAddGroup.eq_iff_sub_mem]
    rw [hset]
    exact IsClosed.preimage (continuous_id.sub continuous_const)
      (normFiltration_isClosed A hlc V)
  have htc : ∀ V, IsCompact (t V) := fun V => (htcl V).isCompact
  have hsub : ∀ {V W : OpenNormalSubgroup G},
      (W : Subgroup G) ≤ (V : Subgroup G) → t W ⊆ t V := by
    intro V W hWV m hm
    have hmk : (QuotientAddGroup.mk m : A.ρ.invariants ⧸ normFiltration A W) = x W := hm
    have hcompat := (mem_invLim_iff _ x).mp hx W V (normFiltration_mono A hWV)
    change (QuotientAddGroup.mk m : A.ρ.invariants ⧸ normFiltration A V) = x V
    rw [← hcompat, ← hmk, qm_mk]
  have htd : Directed (· ⊇ ·) t := by
    intro V W
    refine ⟨V ⊓ W, ?_, ?_⟩
    · exact hsub (fun _ hz => (inf_le_left : (V ⊓ W : OpenNormalSubgroup G) ≤ V) hz)
    · exact hsub (fun _ hz => (inf_le_right : (V ⊓ W : OpenNormalSubgroup G) ≤ W) hz)
  obtain ⟨m, hm⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn htc htcl
  refine ⟨m, ?_⟩
  apply Subtype.ext
  funext V
  rw [tateZeroFromInvariantsToInvLimGen_coe]
  exact Set.mem_iInter.mp hm V

omit [TotallyDisconnectedSpace G] in
/-- **General-`k` kernel of the inverse-limit coset map.**  The kernel of
`q₀ : A^G → varprojlim_V (A^G/B_V)` is exactly the universal norms
`N_G A = ⋂_V N_{G/V} A^V` pulled back to `A^G`.  General-`k` sibling of
`tateZeroFromInvariantsToInvLim_ker`; stated as an `AddSubgroup` equality via the
additive `q₀`. -/
-- blueprint.tex profinite-cohom:topology (ii) (general base ring k)
-- blueprint.tex cf:universal-norms (`N_G C = ⋂_V N_{G/V}C^V`)
theorem tateZeroFromInvariantsToInvLimGen_ker :
    (tateZeroFromInvariantsToInvLimGen A).ker
      = (universalNorms A).toAddSubgroup.comap (A.ρ.invariants).subtype.toAddMonoidHom := by
  ext m
  simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
    Submodule.coe_subtype, Submodule.mem_toAddSubgroup, mem_universalNorms]
  constructor
  · intro h V
    rw [← normFiltration_normImage_iff]
    have hval : (QuotientAddGroup.mk m : A.ρ.invariants ⧸ normFiltration A V) = 0 := by
      have h1 : (tateZeroFromInvariantsToInvLimGen A m).1 V =
          (0 : ↥(invLim (normFiltration A))).1 V := by
        rw [h]
      rwa [tateZeroFromInvariantsToInvLimGen_coe, ZeroMemClass.coe_zero, Pi.zero_apply] at h1
    exact (QuotientAddGroup.eq_zero_iff m).mp hval
  · intro h
    apply Subtype.ext
    funext V
    have hmem : m ∈ normFiltration A V := (normFiltration_normImage_iff A V m).mpr (h V)
    rw [tateZeroFromInvariantsToInvLimGen_coe, ZeroMemClass.coe_zero, Pi.zero_apply]
    exact (QuotientAddGroup.eq_zero_iff m).mpr hmem

/-- **General-`k` compact-invariants coset map** `q : (A)^G →+ Θ⁰(G, A) =
tateProfinite A 0`.  It sends `m` to its compatible family of cosets, transported
through the general-`k` inverse-limit identification
`tateProfinite_zero_addEquiv_invLimGen`.  General-`k` sibling of
`tateZeroFromInvariants`; stated additively (`A.ρ.invariants` is a `Submodule k`,
so it has a unique `Module ℤ` and no diamond, and the equiv is only additive). -/
-- blueprint.tex profinite-cohom:topology (ii)
-- blueprint.tex cf:tate-les-lc (ii) (`(A'')^G ↠ Θ⁰(G,A'')`, general base ring k)
noncomputable def tateZeroFromInvariantsGen :
    A.ρ.invariants →+ ↥(tateProfinite A 0) :=
  ((tateProfinite_zero_addEquiv_invLimGen A).symm.toAddMonoidHom).comp
    (tateZeroFromInvariantsToInvLimGen A)

omit [TotallyDisconnectedSpace G] in
theorem tateZeroFromInvariantsGen_apply (m : A.ρ.invariants) :
    tateZeroFromInvariantsGen A m
      = (tateProfinite_zero_addEquiv_invLimGen A).symm
          (tateZeroFromInvariantsToInvLimGen A m) := rfl

omit [TotallyDisconnectedSpace G] in
/-- **General-`k` surjectivity of the compact-invariants coset map** for
level-compact `A`.  Every element of `tateProfinite A 0` has a global
representative in `A^G`.  General-`k` sibling of
`tateZeroFromInvariants_surjective`. -/
-- blueprint.tex profinite-cohom:topology (ii) (compact ⇒ global representative, general k)
theorem tateZeroFromInvariantsGen_surjective (hlc : IsLevelCompact A) :
    Function.Surjective (tateZeroFromInvariantsGen A) := by
  intro y
  obtain ⟨z, hz⟩ := (tateProfinite_zero_addEquiv_invLimGen A).symm.surjective y
  obtain ⟨m, hm⟩ := tateZeroFromInvariantsToInvLimGen_surjective A hlc z
  exact ⟨m, by rw [tateZeroFromInvariantsGen_apply, hm, hz]⟩

end GeneralK

/-!
### Integer coefficients: the coset map, its surjectivity and kernel

The inverse-limit model `tateProfinite A 0 ≅ varprojlim_V (A^G/B_V)`
(`tateProfinite_zero_addEquiv_invLim`) is only available for `A : Rep ℤ G`, so the
coset map and its properties are stated there.  These stay purely additive on the
`invLim` side (avoiding the `Module ℤ ↑A` diamond); linearity is packaged at the
end via the ambient `Submodule.module` instance.
-/

section IntegerCase

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep ℤ G)

/-- `A^G = A.ρ.invariants` with the `Rep`-carried `Module ℤ` (`A.hV2`) pinned, so
it agrees definitionally with the invariants carrier baked into
`normFiltration A` and `universalNorms A`.  Writing `A.ρ.invariants` freshly at
`k = ℤ` would instead synthesize `AddCommGroup.toIntModule`, triggering the
well-known `Module ℤ ↑A` diamond. -/
private noncomputable abbrev tateInvariants : @Submodule ℤ ↑A _ _ A.hV2 :=
  @Representation.invariants ℤ _ ↑A _ _ _ A.hV2 A.ρ

/-- The natural coset map `q₀ : A^G →+ varprojlim_V (A^G / B_V)` sending an
invariant `m` to its compatible family of cosets `V ↦ [m]`.  Compatibility along
the quotient transitions `A^G/B_V → A^G/B_U` is automatic (they send `[m] ↦ [m]`).
This is the inverse-limit form of the degree-`0` coset map `q`. -/
-- blueprint.tex profinite-cohom:topology (ii) (`(A)^G → varprojlim (A^G/B_V)`)
noncomputable def tateZeroFromInvariantsToInvLim :
    (tateInvariants A) →+ ↥(invLim (normFiltration A)) where
  toFun m := ⟨fun V => QuotientAddGroup.mk m, by intro l n _; rfl⟩
  map_zero' := by
    apply Subtype.ext; funext V
    exact map_zero (QuotientAddGroup.mk' (normFiltration A V))
  map_add' m m' := by
    apply Subtype.ext; funext V
    exact map_add (QuotientAddGroup.mk' (normFiltration A V)) m m'

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem tateZeroFromInvariantsToInvLim_coe (m : (tateInvariants A))
    (V : OpenNormalSubgroup G) :
    (tateZeroFromInvariantsToInvLim A m).1 V = QuotientAddGroup.mk m := rfl

/-- **The compact-invariants coset map** `q : (A)^G ⟶ Θ⁰(G, A) = tateProfinite A 0`.
It sends `m` to its compatible family of cosets, transported through the
inverse-limit identification `tateProfinite_zero_addEquiv_invLim`.  It is
`ℤ`-linear (any additive map of `ℤ`-modules is). -/
-- blueprint.tex profinite-cohom:topology (ii)
-- blueprint.tex cf:tate-les-lc (ii) (`(A'')^G ↠ Θ⁰(G,A'')`)
noncomputable def tateZeroFromInvariants :
    @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) (↥(tateInvariants A)) (↥(tateProfinite A 0))
      _ _ (AddCommGroup.toIntModule ↥(tateInvariants A))
      (AddCommGroup.toIntModule ↥(tateProfinite A 0)) :=
  (((tateProfinite_zero_addEquiv_invLim A).symm.toAddMonoidHom).comp
    (tateZeroFromInvariantsToInvLim A)).toIntLinearMap

omit [TotallyDisconnectedSpace G] in
theorem tateZeroFromInvariants_apply (m : (tateInvariants A)) :
    tateZeroFromInvariants A m
      = (tateProfinite_zero_addEquiv_invLim A).symm
          (tateZeroFromInvariantsToInvLim A m) := rfl

omit [TotallyDisconnectedSpace G] in
/-- **Surjectivity of the inverse-limit coset map** for level-compact `A`.  Given
a compatible thread `(x_V)_V ∈ varprojlim_V (A^G/B_V)`, the closed cosets
`S_V = {m ∈ A^G | [m] = x_V}` form a directed family (under `V ↦ V ⊓ W`) of
nonempty compact closed subsets of the compact Hausdorff group `A^G`, so their
intersection is nonempty.  Any `m` in the intersection has `[m] = x_V` for every
`V`, i.e. `q₀ m = (x_V)_V`. -/
-- blueprint.tex profinite-cohom:topology (ii) (compact ⇒ global representative)
theorem tateZeroFromInvariantsToInvLim_surjective (hlc : IsLevelCompact A) :
    Function.Surjective (tateZeroFromInvariantsToInvLim A) := by
  let := invariantsTopology hlc
  have := invariants_compactSpace hlc
  have := invariants_t2Space hlc
  have := invariants_topologicalAddGroup hlc
  have : Nonempty (OpenNormalSubgroup G) := ⟨topOpenNormal⟩
  rintro ⟨x, hx⟩
  -- The closed cosets cut out by the compatible thread `x`.
  set t : OpenNormalSubgroup G → Set ((tateInvariants A)) :=
    fun V => {m | (QuotientAddGroup.mk m : (tateInvariants A) ⧸ normFiltration A V) = x V}
    with ht
  -- Each `t V` is nonempty (`mk` is onto).
  have htn : ∀ V, (t V).Nonempty := by
    intro V
    obtain ⟨m, hm⟩ := QuotientAddGroup.mk_surjective (x V)
    exact ⟨m, hm⟩
  -- Each `t V` is closed: it is a coset of the closed subgroup `B_V`.
  have htcl : ∀ V, IsClosed (t V) := by
    intro V
    obtain ⟨m₀, hm₀⟩ := QuotientAddGroup.mk_surjective (x V)
    have hset : t V = (fun m => m - m₀) ⁻¹' (SetLike.coe (normFiltration A V)) := by
      ext m
      simp only [ht, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
      rw [← hm₀, QuotientAddGroup.eq_iff_sub_mem]
    rw [hset]
    exact IsClosed.preimage (continuous_id.sub continuous_const)
      (normFiltration_isClosed A hlc V)
  -- Each `t V` is compact (closed in a compact space).
  have htc : ∀ V, IsCompact (t V) := fun V => (htcl V).isCompact
  -- The family is directed downward: `t (V ⊓ W) ⊆ t V` and `⊆ t W`.
  have hsub : ∀ {V W : OpenNormalSubgroup G},
      (W : Subgroup G) ≤ (V : Subgroup G) → t W ⊆ t V := by
    intro V W hWV m hm
    have hmk : (QuotientAddGroup.mk m : (tateInvariants A) ⧸ normFiltration A W) = x W := hm
    have hcompat := (mem_invLim_iff _ x).mp hx W V (normFiltration_mono A hWV)
    change (QuotientAddGroup.mk m : (tateInvariants A) ⧸ normFiltration A V) = x V
    rw [← hcompat, ← hmk, qm_mk]
  have htd : Directed (· ⊇ ·) t := by
    intro V W
    refine ⟨V ⊓ W, ?_, ?_⟩
    · exact hsub (fun _ hz => (inf_le_left : (V ⊓ W : OpenNormalSubgroup G) ≤ V) hz)
    · exact hsub (fun _ hz => (inf_le_right : (V ⊓ W : OpenNormalSubgroup G) ≤ W) hz)
  obtain ⟨m, hm⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn htc htcl
  refine ⟨m, ?_⟩
  apply Subtype.ext
  funext V
  rw [tateZeroFromInvariantsToInvLim_coe]
  exact Set.mem_iInter.mp hm V

omit [TotallyDisconnectedSpace G] in
/-- **The compact-invariants surjection** `q : (A)^G ↠ Θ⁰(G, A)` for
level-compact `A`.  Every element of the inverse limit `tateProfinite A 0` has a
global representative in `A^G` (no completion gap; the compactness of `A^G` is
essential). -/
-- blueprint.tex profinite-cohom:topology (ii)
-- blueprint.tex cf:tate-les-lc (ii) (`(A'')^G ↠ Θ⁰(G,A'')`)
theorem tateZeroFromInvariants_surjective (hlc : IsLevelCompact A) :
    Function.Surjective (tateZeroFromInvariants A) := by
  intro y
  obtain ⟨z, hz⟩ := (tateProfinite_zero_addEquiv_invLim A).symm.surjective y
  obtain ⟨m, hm⟩ := tateZeroFromInvariantsToInvLim_surjective A hlc z
  exact ⟨m, by rw [tateZeroFromInvariants_apply, hm, hz]⟩

omit [TotallyDisconnectedSpace G] in
/-- **Kernel of the compact-invariants coset map.**  The kernel of
`q₀ : (A)^G → varprojlim_V (A^G/B_V)` is exactly the universal norms
`N_G A = ⋂_V N_{G/V} A^V` pulled back to `A^G`: an invariant is killed iff its
class is trivial in every finite-layer quotient `A^G/B_V`, i.e. iff it is a norm
from every layer.

Stated as an `AddSubgroup` equality (via the additive `q₀`) to avoid the
`Module ℤ ↑A` diamond that a `Submodule`/`LinearMap.ker` phrasing would trigger
(`AddCommGroup.toIntModule` vs the `Rep`'s `A.hV2`); the additive kernel carries
the full mathematical content.  Since `q = (equiv) ∘ q₀` with `equiv` injective,
`ker q = ker q₀` under the transport `tateZeroFromInvariants_apply`. -/
-- blueprint.tex profinite-cohom:topology (ii)
-- blueprint.tex cf:universal-norms (`N_G C = ⋂_V N_{G/V}C^V`)
theorem tateZeroFromInvariantsToInvLim_ker :
    (tateZeroFromInvariantsToInvLim A).ker
      = (universalNorms A).toAddSubgroup.comap ((tateInvariants A)).subtype.toAddMonoidHom := by
  ext m
  simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
    Submodule.coe_subtype, Submodule.mem_toAddSubgroup, mem_universalNorms]
  constructor
  · intro h V
    rw [← normFiltration_normImage_iff]
    -- `q₀ m = 0` in the inverse limit, so its `V`-component `[m]` is `0`.
    have hval : (QuotientAddGroup.mk m : (tateInvariants A) ⧸ normFiltration A V) = 0 := by
      have h1 : (tateZeroFromInvariantsToInvLim A m).1 V =
          (0 : ↥(invLim (normFiltration A))).1 V := by
        rw [h]
      rwa [tateZeroFromInvariantsToInvLim_coe, ZeroMemClass.coe_zero, Pi.zero_apply] at h1
    exact (QuotientAddGroup.eq_zero_iff m).mp hval
  · intro h
    apply Subtype.ext
    funext V
    have hmem : m ∈ normFiltration A V := (normFiltration_normImage_iff A V m).mpr (h V)
    rw [tateZeroFromInvariantsToInvLim_coe, ZeroMemClass.coe_zero, Pi.zero_apply]
    exact (QuotientAddGroup.eq_zero_iff m).mpr hmem

end IntegerCase

end CFT.ClassFormations
