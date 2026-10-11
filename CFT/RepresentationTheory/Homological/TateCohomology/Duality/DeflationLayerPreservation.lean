/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerCompact

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.DeflationChainMapAssembly


/-!
# Concrete cocycle/coboundary preservation for the negative-degree deflation term maps

For `i = -(n+1) ≤ -1`, the negative-degree deflation term map
`deflNegTermMap A C hVU n : (tateComplex (coeffM A C V)).X i ⟶
(tateComplex (coeffM A C U)).X i` restricts to the concrete cocycle/coboundary
submodules of `CFT/Duality/FiniteLayerCompact.lean` (`finiteLayerCycles`,
`finiteLayerBoundaries`).  These are the well-definedness inputs for the induced
`Submodule.mapQ` on `finiteLayerQuot` assembled in `dual-3-2-2-2-1-2-3`.

* `deflNegTermMap_mapsTo_cycles` — `(deflNegTermMap A C hVU n).hom` maps
  `Zⁱ_V = finiteLayerCycles A C V i` into `Zⁱ_U`, via
  `deflNegTermMap_comm_d_neg` on the `-(n+2) → -(n+1)` chain seam (`n ≥ 1`) and
  `deflNegTermMap_seam_mapsTo_ker` on the `-1 → 0` `tateNorm` seam (`n = 0`).

Faithful to blueprint `profinite-cohom:deflation` (deflation is a chain map
degreewise).
-/

@[expose] public section

open CategoryTheory ContinuousCohomology

namespace TateCohomology

universe u

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids; same
-- named-`local instance` idiom as `CFT/Duality/FiniteLayerCompact.lean` (instance-reducible, so
-- the statements stay defeq-interchangeable with the `Fintype.ofFinite _` spelling).
noncomputable local instance instFintypeOfFiniteDeflationLayerPreservation (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- **Successor-index normalisation for the Tate differential kernel.**  Since
`sc.g = d i (next i)` (defeq), and the chain-map commutation lemmas are stated at
the concrete successor indices, we replace the abstract `next i` by any `j` with
`next i = j` — an index-only `subst`, leaving the underlying vanishing statement
untouched. -/
theorem tateComplex_d_next_hom_eq_zero_iff {H : Type} [Group H] [Finite H]
    (M : Rep ℤ H) (i j : ℤ) (h : (ComplexShape.up ℤ).next i = j)
    (y : (tateComplex M).X i) :
    ((tateComplex M).d i ((ComplexShape.up ℤ).next i)).hom y = 0
      ↔ ((tateComplex M).d i j).hom y = 0 := by
  subst h; exact Iff.rfl

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  {V U : OpenNormalSubgroup G}
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **`sc.g` at degree `i` is the Tate differential `d i (next i)`** — definitional
unfolding of the short-complex API (`sc.g = K.d i (c.next i)`). -/
theorem finiteLayerSc_g_eq (i : ℤ) :
    (finiteLayerSc A C U i).g
      = (tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).d i
          ((ComplexShape.up ℤ).next i) := rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **`sc.f` at degree `i` is the Tate differential `d (prev i) i`** — definitional
unfolding of the short-complex API. -/
theorem finiteLayerSc_f_eq (i : ℤ) :
    (finiteLayerSc A C U i).f
      = (tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).d
          ((ComplexShape.up ℤ).prev i) i := rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Cocycle preservation** (`profinite-cohom:deflation`, degreewise chain map).
For `i = -(n+1)`, `(deflNegTermMap A C hVU n).hom` maps `Zⁱ_V` into `Zⁱ_U`. -/
-- blueprint.tex profinite-cohom:deflation (deflNegTermMap preserves cocycles Zⁱ, i ≤ -1)
theorem deflNegTermMap_mapsTo_cycles (n : ℕ) :
    finiteLayerCycles A C V (-(n + 1 : ℤ)) ≤
      Submodule.comap (deflNegTermMap A C hVU n).hom
        (finiteLayerCycles A C U (-(n + 1 : ℤ))) := by
  intro x hx
  simp only [finiteLayerCycles, LinearMap.mem_ker] at hx ⊢
  -- `sc.g = d i (next i)` (defeq).
  rw [finiteLayerSc_g_eq] at hx ⊢
  match n with
  | 0 =>
    -- `i = -1`, seam `d (-1) 0 = tateNorm` (`tateComplex_d_neg_one`, defeq).
    have hnext : (ComplexShape.up ℤ).next (-(0 + 1 : ℤ)) = 0 := by
      rw [CochainComplex.next]; norm_num
    have hx' : (Rep.tateNorm (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).hom x = 0 :=
      (tateComplex_d_next_hom_eq_zero_iff _ _ 0 hnext x).mp hx
    have hgoal := deflNegTermMap_seam_mapsTo_ker A C hVU x hx'
    exact (tateComplex_d_next_hom_eq_zero_iff _ _ 0 hnext _).mpr hgoal
  | Nat.succ m =>
    -- `i = -(m+2)`, chain seam `-(m+2) → -(m+1)`.
    have hnext : (ComplexShape.up ℤ).next (-((m : ℤ) + 1 + 1)) = -(m + 1 : ℤ) := by
      rw [CochainComplex.next]; ring
    have hcomm := deflNegTermMap_comm_d_neg A C hVU m
    have hxV : ((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).d
        (-(m + 2 : ℤ)) (-(m + 1 : ℤ))) x = 0 :=
      (tateComplex_d_next_hom_eq_zero_iff _ _ (-(m + 1 : ℤ)) hnext x).mp hx
    -- `(d_U (-(m+2)) (-(m+1))).hom ((deflNegTermMap (m+1)).hom x) = 0`.
    have hgoal : ((tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).d
        (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom ((deflNegTermMap A C hVU (m + 1)).hom x) = 0 := by
      have hL : ((tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).d
            (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom ((deflNegTermMap A C hVU (m + 1)).hom x)
          = (deflNegTermMap A C hVU (m + 1) ≫
              (tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).d
                (-(m + 2 : ℤ)) (-(m + 1 : ℤ))) x :=
        (ModuleCat.comp_apply _ _ x).symm
      rw [hL, hcomm]
      change (deflNegTermMap A C hVU m)
          (((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).d
            (-(m + 2 : ℤ)) (-(m + 1 : ℤ))) x) = 0
      rw [hxV, map_zero]
    exact (tateComplex_d_next_hom_eq_zero_iff _ _ (-(m + 1 : ℤ)) hnext _).mpr hgoal

/-- **Source-index congruence for the Tate differential.**  For `h : a = b`, the
differentials `d a c` and `d b c` agree after transporting the argument along
`h`; an index-only `subst`, matching the abstract `prev`/`next` indices produced
by the short-complex API to the concrete indices used by the commutation
lemmas. -/
theorem tateComplex_d_congr_src {H : Type} [Group H] [Finite H]
    (M : Rep ℤ H) (a b c : ℤ) (h : a = b) (z : (tateComplex M).X a) :
    ((tateComplex M).d a c).hom z = ((tateComplex M).d b c).hom (h ▸ z) := by
  subst h; rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Concrete intertwining of the coboundary generator differential** at the
`prev`-seam `-(n+2) → -(n+1)`.  For `z` in the degree-`-(n+2)` term, the negative
deflation term maps intertwine the Tate differential `d (-(n+2)) (-(n+1))`:
`deflNegTermMap n (d_V z) = d_U (deflNegTermMap (n+1) z)`.  This is
`deflNegTermMap_comm_d_neg` applied to `z`; it is the engine behind coboundary
preservation. -/
-- blueprint.tex profinite-cohom:deflation (deflNegTermMap intertwines d on the prev-seam)
theorem deflNegTermMap_comm_d_prev (n : ℕ)
    (z : (tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).X (-(n + 2 : ℤ))) :
    (deflNegTermMap A C hVU n).hom
        (((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).d
          (-(n + 2 : ℤ)) (-(n + 1 : ℤ))).hom z)
      = ((tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).d
          (-(n + 2 : ℤ)) (-(n + 1 : ℤ))).hom
          ((deflNegTermMap A C hVU (n + 1)).hom z) := by
  have hcomm := deflNegTermMap_comm_d_neg A C hVU n
  -- `hcomm : deflNegTermMap (n+1) ≫ d_U = d_V ≫ deflNegTermMap n` (at `-(n+2) → -(n+1)`).
  have hR : ((tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).d
        (-(n + 2 : ℤ)) (-(n + 1 : ℤ))).hom ((deflNegTermMap A C hVU (n + 1)).hom z)
      = (deflNegTermMap A C hVU (n + 1) ≫
          (tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).d
            (-(n + 2 : ℤ)) (-(n + 1 : ℤ))) z :=
    (ModuleCat.comp_apply _ _ z).symm
  rw [hR, hcomm]
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Coboundary generator intertwining at an abstract source index.**  For any
index `j` equal to the concrete seam `-(n+2)`, there is a witness `w` in the
degree-`j` term of `U` with `d_U j (-(n+1)) w = deflNegTermMap n (d_V j (-(n+1)) z)`.
The abstract `j` (instantiated to `prev (-(n+1))` from the `sc.f` API) is
normalised to the concrete `-(n+2)` by an index-only `subst`, after which the
witness `w = deflNegTermMap (n+1) z` closes the goal via
`deflNegTermMap_comm_d_prev`. -/
theorem deflNegBoundary_generator (n : ℕ) (j : ℤ) (hj : j = -(n + 2 : ℤ))
    (z : (tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).X j) :
    ∃ w : (tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).X j,
      ((tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).d j
          (-(n + 1 : ℤ))).hom w
        = (deflNegTermMap A C hVU n).hom
            (((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).d j
              (-(n + 1 : ℤ))).hom z) := by
  subst hj
  exact ⟨(deflNegTermMap A C hVU (n + 1)).hom z,
    (deflNegTermMap_comm_d_prev A C hVU n z).symm⟩

-- blueprint.tex profinite-cohom:deflation (corestricted Zⁱ_V → Zⁱ_U)
set_option backward.isDefEq.respectTransparency false in
/-- **The corestricted cocycle map `Zⁱ_V → Zⁱ_U`** induced by the negative
deflation term map (`i = -(n+1)`).  It is `(deflNegTermMap A C hVU n).hom`
restricted along `deflNegTermMap_mapsTo_cycles`; the well-definedness input that
`dual-3-2-2-2-1-2-3` feeds (together with `deflNegTermMap_mapsTo_boundaries`)
into `Submodule.mapQ`. -/
noncomputable def deflNegCyclesMap (n : ℕ) :
    @LinearMap ℤ ℤ _ _ (RingHom.id ℤ)
      ↥(finiteLayerCycles A C V (-(n + 1 : ℤ))) ↥(finiteLayerCycles A C U (-(n + 1 : ℤ))) _ _
      (finiteLayerCycles A C V (-(n + 1 : ℤ))).module
      (finiteLayerCycles A C U (-(n + 1 : ℤ))).module :=
  LinearMap.restrict (deflNegTermMap A C hVU n).hom
    (p := finiteLayerCycles A C V (-(n + 1 : ℤ)))
    (q := finiteLayerCycles A C U (-(n + 1 : ℤ)))
    (fun _ hx => Submodule.mem_comap.mp (deflNegTermMap_mapsTo_cycles A C hVU n hx))

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Underlying value of `deflNegCyclesMap`**: on the underlying Tate-complex term it is the
negative deflation term map.  The API lemma consumers rewrite with, instead of unfolding
`deflNegCyclesMap`. -/
theorem deflNegCyclesMap_apply_coe (n : ℕ) (y : ↥(finiteLayerCycles A C V (-(n + 1 : ℤ)))) :
    (deflNegCyclesMap A C hVU n y : (finiteLayerSc A C U (-(n + 1 : ℤ))).X₂)
      = (deflNegTermMap A C hVU n).hom y.1 :=
  rfl

-- blueprint.tex profinite-cohom:deflation (deflNegCyclesMap preserves coboundaries Bⁱ, i ≤ -1)
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Coboundary preservation** (`profinite-cohom:deflation`, degreewise chain map).
For `i = -(n+1)`, the corestricted map `deflNegCyclesMap` sends `Bⁱ_V` into
`Bⁱ_U`, i.e. `Bⁱ_V ≤ comap deflNegCyclesMap Bⁱ_U`.  Since
`Bⁱ = range moduleCatToCycles` and `moduleCatToCycles`'s underlying map is the
generator differential `sc.f = d (prev i) i` (`finiteLayerSc_f_eq`), a coboundary
`y = moduleCatToCycles_V z` maps to `moduleCatToCycles_U ((deflNegTermMap (n+1)) z)`
by the prev-seam intertwining `deflNegTermMap_comm_d_prev`, landing in `Bⁱ_U`. -/
theorem deflNegTermMap_mapsTo_boundaries (n : ℕ)
    (y : ↥(finiteLayerCycles A C V (-(n + 1 : ℤ))))
    (hy : y ∈ finiteLayerBoundaries A C V (-(n + 1 : ℤ))) :
    deflNegCyclesMap A C hVU n y ∈ finiteLayerBoundaries A C U (-(n + 1 : ℤ)) := by
  -- `y ∈ Bⁱ_V = range moduleCatToCycles_V`, so `y = moduleCatToCycles_V z`.
  obtain ⟨z, rfl⟩ := hy
  -- The `prev`-index of the `sc.f` generator, normalised to the concrete seam.
  have hprev : (ComplexShape.up ℤ).prev (-(n + 1 : ℤ)) = -(n + 2 : ℤ) := by
    rw [CochainComplex.prev]; ring
  -- Generator witness `w` at the abstract source index `prev i`, transported to `-(n+2)`.
  obtain ⟨w, hw⟩ := deflNegBoundary_generator A C hVU n
    ((ComplexShape.up ℤ).prev (-(n + 1 : ℤ))) hprev z
  -- Witness in `Bⁱ_U`: `w` maps to the coboundary generator under `moduleCatToCycles_U`.
  refine ⟨w, ?_⟩
  -- Compare the two elements of `Zⁱ_U` on their underlying values.
  apply Subtype.ext
  -- Underlying values: `moduleCatToCycles` is `sc.f = d (prev i) i` (`finiteLayerSc_f_eq`).
  rw [deflNegCyclesMap_apply_coe]
  exact hw

/-- **ShortComplex morphism from the negative-degree deflation term maps**
(`dual-3-2-2-2-1-3-3-1-1`).  For `i = -(n+1)` with `NeZero n` (so `n = m+1 ≥ 1`,
hence all three short-complex degrees `prev i = -(n+2)`, `i = -(n+1)`,
`next i = -n` are `≤ -1` and covered by `deflNegTermMap`), the degree-`i` short
complexes of the finite Tate complexes of `V` and `U` are related by a genuine
`ShortComplex.Hom`.  Concretely, we identify the abstract `.sc i` short complex
with the concrete `.sc' (prev i) i (next i)` at the *literal* indices
`-(n+2), -(n+1), -n` via `HomologicalComplex.isoSc'`, build the ShortComplex
morphism between the concrete short complexes directly from the three term maps
(its two commutativity squares are then *literally* `deflNegTermMap_comm_d_neg`,
no `eqToHom` bookkeeping), and conjugate back. -/
-- blueprint.tex profinite-cohom:deflation (deflation is a degreewise chain map, i ≤ -2)
@[implicit_reducible]
noncomputable def deflNegSc (n : ℕ) [hn : NeZero n] :
    finiteLayerSc A C V (-(n + 1 : ℤ)) ⟶ finiteLayerSc A C U (-(n + 1 : ℤ)) :=
  match n, hn with
  | 0, hn => (hn.out rfl).elim
  | (m + 1), _ =>
    (HomologicalComplex.isoSc'
          (tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)))
          (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1))
          (by rw [CochainComplex.prev]; push_cast; ring)
          (by rw [CochainComplex.next]; push_cast; ring)).hom
      ≫ (ShortComplex.homMk
          (deflNegTermMap A C hVU (m + 1 + 1))
          (deflNegTermMap A C hVU (m + 1))
          (deflNegTermMap A C hVU m)
          (deflNegTermMap_comm_d_neg A C hVU (m + 1))
          (deflNegTermMap_comm_d_neg A C hVU m) :
            (tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).sc'
                (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1))
              ⟶ (tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).sc'
                (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1)))
      ≫ (HomologicalComplex.isoSc'
          (tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)))
          (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1))
          (by rw [CochainComplex.prev]; push_cast; ring)
          (by rw [CochainComplex.next]; push_cast; ring)).inv

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **`deflNegSc.τ₂` is the degree-`i` deflation term map** (`i = -(n+1)`).  Used
by `dual-3-2-2-2-1-3-3-1-2` to build the `LeftHomologyMapData` (its `commi`
references `ψ.τ₂`). -/
@[simp]
theorem deflNegSc_τ₂ (n : ℕ) [NeZero n] :
    (deflNegSc A C hVU n).τ₂ = deflNegTermMap A C hVU n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **`deflNegSc.τ₁` in terms of the `prev`-degree deflation term map**
(`prev i = -(n+2)`, `i = -(n+1)`).  It is `deflNegTermMap (n+1)` conjugated by the
index-only `eqToHom`s that identify the abstract `prev i` with the concrete
`deflNegTermMap` index; used by `dual-3-2-2-2-1-3-3-1-2` (its `commf'` references
`ψ.τ₁`). -/
theorem deflNegSc_τ₁ (n : ℕ) [NeZero n] :
    (deflNegSc A C hVU n).τ₁
      = eqToHom (by
            exact congrArg (tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).X
              (by rw [CochainComplex.prev]; push_cast; ring))
          ≫ deflNegTermMap A C hVU (n + 1)
          ≫ eqToHom (by
            exact (congrArg (tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).X
              (by rw [CochainComplex.prev]; push_cast; ring)).symm) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rfl

end TateCohomology
