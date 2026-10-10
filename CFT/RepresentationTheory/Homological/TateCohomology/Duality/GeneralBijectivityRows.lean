/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityLadder


/-!
# The six exact-row lemmas of the `dual-4-4` five-lemma ladder (`dual-4-4-rows`)

Task `dual-4-4-rows`.  Building on the extracted ladder maps
(`CFT/Duality/GeneralBijectivityLadder.lean`, task `dual-4-4-ladder-defs`), we prove
the six `Function.Exact` facts consumed as `FiveLemmaLadder` row fields by the
`dual-4-4` assembly:

* **Upper row** (over a `LevelCompactSES S`): `exactU₂`/`exactU₃`/`exactU₄`, the
  three exactness nodes of the level-compact Tate LES of `groupCohomology.dualSC SA C`
  (`cf:tate-les-lc`(i)), re-exposed as `Function.Exact` of the `AddMonoidHom`
  ladder maps `ladderMapF1…F4`.
* **Lower row** (over a `ThetaResolutionVerticals V`): `exactL₂`/`exactL₃`/`exactL₄`,
  the three exactness nodes of the `ℚ/ℤ`-dual of the A-side positive Tate LES of
  `0 → R → F → A → 0` (`V.dualLowerRow_functionExact_rows`), re-exposed as
  `Function.Exact` of the `AddMonoidHom` lower ladder maps
  `ladderMapGrho`/`ladderMapGpi`/`ladderMapG2`.

The whole content is bookkeeping: the exactness is already proved upstream; the
work here is reconciling the `eqToHom` degree casts baked into `ladderMapF2`
(`(i-1)+1` vs `i`) and `ladderMapG2` (`(2-i)+1` vs `2-(i-1)`) and absorbing the
`ladderMapG2` unit sign `(-1)^{|i-1|+1}` — `Function.Exact` is invariant under
post/pre-composition with the degree-cast bijection and under rescaling either map
by a `ℤ`-unit.  These invariances are packaged as small reusable lemmas.

Blueprint `dual:abstract`(i) Step 2 (the five-lemma ladder rows).
-/

@[expose] public section

open CategoryTheory
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Generic exactness invariances -/

section Invariance

/-- **A `ℤ`-unit annihilates only zero.**  For `u` a unit of `ℤ` and `c` in an
`AddCommGroup`, `u • c = 0 ↔ c = 0`. -/
theorem zsmul_unit_eq_zero_iff {C : Type*} [AddCommGroup C] {u : ℤ} (hu : IsUnit u)
    (c : C) : u • c = 0 ↔ c = 0 := by
  obtain ⟨v, rfl⟩ := hu
  refine ⟨fun h => ?_, fun h => by rw [h, smul_zero]⟩
  have := congrArg (fun z => ((v⁻¹ : ℤˣ) : ℤ) • z) h
  simpa [smul_smul, Units.inv_mul] using this

/-- **Exactness is preserved on the second map by a `ℤ`-unit rescale.** -/
theorem exact_zsmul_right {A B C : Type*} [AddCommGroup B] [AddCommGroup C]
    {f : A → B} {g : B →+ C} {u : ℤ} (hu : IsUnit u)
    (h : Function.Exact f ⇑g) : Function.Exact f ⇑(u • g) := by
  intro y
  rw [AddMonoidHom.coe_smul, Pi.smul_apply, zsmul_unit_eq_zero_iff hu]
  exact h y

/-- **Exactness is preserved on the first map by a `ℤ`-unit rescale.** -/
theorem exact_zsmul_left {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →+ B} {g : B → C} {u : ℤ} (hu : IsUnit u)
    (h : Function.Exact ⇑f g) : Function.Exact ⇑(u • f) g := by
  obtain ⟨v, rfl⟩ := hu
  intro y
  rw [h y]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨((v⁻¹ : ℤˣ) : ℤ) • x, by
      rw [AddMonoidHom.coe_smul, Pi.smul_apply, map_zsmul, smul_smul, Units.mul_inv, one_smul]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨((v : ℤ)) • x, ?_⟩
    rw [map_zsmul, AddMonoidHom.coe_smul, Pi.smul_apply]

/-- **Exactness is preserved on the first map by a surjective precomposition.** -/
theorem exact_comp_surjective {A A' B C : Type*} [Zero C]
    {f : A → B} {g : B → C} {σ : A' → A} (hσ : Function.Surjective σ)
    (h : Function.Exact f g) : Function.Exact (f ∘ σ) g := by
  intro y
  rw [h y]
  constructor
  · rintro ⟨x, rfl⟩; obtain ⟨a, rfl⟩ := hσ x; exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨σ a, rfl⟩

end Invariance

/-! ## Degree-cast bijection on `tateProfinite` -/

section DegCast

/-- **The additive degree-cast bijection** `tateProfinite B m ≃+ tateProfinite B n`
induced by a numerical degree equality `m = n`.  Used to reconcile the `eqToHom`
degree casts baked into the ladder maps (`(i-1)+1` vs `i`). -/
noncomputable def tpCast (B : Rep ℤ G) {m n : ℤ} (h : m = n) :
    (↥(tateProfinite B m)) ≃+ (↥(tateProfinite B n)) := by
  subst h; exact AddEquiv.refl _

omit [TotallyDisconnectedSpace G] in
/-- The degree cast along `rfl` is the identity. -/
@[simp] theorem tpCast_rfl (B : Rep ℤ G) (m : ℤ) : tpCast B (rfl : m = m) = AddEquiv.refl _ :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- The coercion of a `tateProfinite` degree-cast `eqToHom` is the `tpCast`
bijection. -/
theorem eqToHom_toAddMonoidHom_eq_tpCast {B : Rep ℤ G} {m n : ℤ} (h : m = n)
    (hc : tateProfinite B m = tateProfinite B n) :
    (eqToHom hc).hom.toAddMonoidHom = (tpCast B h).toAddMonoidHom := by
  subst h
  rw [tpCast_rfl]
  ext x
  simp [eqToHom_refl]

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the degree cast** for any degree-parametrised family of
`tateProfinite` maps. -/
theorem tpCast_comp_natural {X Y : Rep ℤ G}
    (Φ : (k : ℤ) → (tateProfinite X k ⟶ tateProfinite Y k)) {m n : ℤ} (h : m = n) :
    (Φ n).hom.toAddMonoidHom.comp (tpCast X h).toAddMonoidHom
      = (tpCast Y h).toAddMonoidHom.comp (Φ m).hom.toAddMonoidHom := by
  subst h
  rw [tpCast_rfl, tpCast_rfl]
  ext x
  rfl

/-- `ladderMapF2` factors as the degree cast after the connecting map. -/
theorem ladderMapF2_eq {B₁ B₂ B₃ : Rep ℤ G} (S : LevelCompactSES B₁ B₂ B₃) (i : ℤ)
    (hi : i ≤ 0) :
    ladderMapF2 S i hi
      = (tpCast B₁ (show (i - 1) + 1 = i from by ring)).toAddMonoidHom.comp
          (S.delta (i - 1) (by omega)).hom.toAddMonoidHom := by
  have hc : tateProfinite B₁ ((i - 1) + 1) = tateProfinite B₁ i := by
    rw [show (i - 1) + 1 = i from by ring]
  rw [← eqToHom_toAddMonoidHom_eq_tpCast (show (i - 1) + 1 = i from by ring) hc]
  ext x
  rw [ladderMapF2_apply]
  rfl

end DegCast

/-! ## Upper-row exactness (level-compact Tate LES of `groupCohomology.dualSC SA C`) -/

section Upper

variable {B₁ B₂ B₃ : Rep ℤ G} (S : LevelCompactSES B₁ B₂ B₃) (i : ℤ) (hi : i ≤ 0)

include hi in
/-- **`exactU₄`** (`cf:tate-les-lc`(i), node `Θⁱ(B₂)`): `Function.Exact f₃ f₄`,
the exactness at the `A`-node of the level-compact Tate LES at degree `i`. -/
-- blueprint.tex dual:abstract (i) Step 2 / cf:tate-les-lc (i) (upper row, node Θⁱ(A))
theorem exactU₄ : Function.Exact (ladderMapF3 S i) (ladderMapF4 S i) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.rowA i)).mp
    (S.exact_at_A i hi)

/-- **`exactU₂`** (`cf:tate-les-lc`(i), node `Θⁱ⁻¹(B₃)`): `Function.Exact f₁ f₂`,
the exactness at the `A''`-node at degree `i-1`.  `f₂` postcomposes the connecting
map with the `(i-1)+1 = i` degree cast, which is injective, so exactness is
preserved. -/
-- blueprint.tex dual:abstract (i) Step 2 / cf:tate-les-lc (i) (upper row, node Θⁱ⁻¹(A''))
theorem exactU₂ : Function.Exact (ladderMapF1 S i) (ladderMapF2 S i hi) := by
  have hcl : Function.Exact ⇑(ladderMapF1 S i)
      ⇑(S.delta (i - 1) (by omega)).hom.toAddMonoidHom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (S.rowA'' (i - 1) (by omega))).mp (S.exact_at_A'' (i - 1) (by omega))
  have hc : tateProfinite B₁ ((i - 1) + 1) = tateProfinite B₁ i := by
    rw [show (i - 1) + 1 = i from by ring]
  have hbij : Function.Bijective ⇑(eqToHom hc) := ConcreteCategory.bijective_of_isIso _
  exact hcl.comp_injective (g' := ⇑(eqToHom hc)) hbij.injective (by simp)

/-- **`exactU₃`** (`cf:tate-les-lc`(i), node `Θⁱ(B₁)`): `Function.Exact f₂ f₃`,
the exactness at the `A'`-node at degree `i = (i-1)+1`, reconciled with the degree
cast of `f₂`/`f₃` by the ladder-of-`AddEquiv`s lemma. -/
-- blueprint.tex dual:abstract (i) Step 2 / cf:tate-les-lc (i) (upper row, node Θⁱ(A'))
theorem exactU₃ : Function.Exact (ladderMapF2 S i hi) (ladderMapF3 S i) := by
  have hdeg : (i - 1) + 1 = i := by ring
  have hcl : Function.Exact ⇑(S.delta (i - 1) (by omega)).hom.toAddMonoidHom
      ⇑(S.mapι ((i - 1) + 1)).hom.toAddMonoidHom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (S.rowA' (i - 1) (by omega))).mp (S.exact_at_A' (i - 1) (by omega))
  refine (Function.Exact.iff_of_ladder_addEquiv (AddEquiv.refl _)
    (tpCast B₁ hdeg) (tpCast B₂ hdeg) ?_ ?_).mpr hcl
  · -- comm₁₂ : f₂ ∘ refl = tpCast B₁ ∘ delta
    rw [ladderMapF2_eq]
    ext x
    rfl
  · -- comm₂₃ : f₃ ∘ tpCast B₁ = tpCast B₂ ∘ mapι
    exact tpCast_comp_natural (fun k => S.mapι k) hdeg

end Upper

/-! ## Degree-cast bijection on the topological dual spaces -/

section DualDegCast

/-- **The additive degree-cast bijection** on the topological dual spaces
`(TateDisc M m →ₜ+ QModZd) ≃+ (TateDisc M n →ₜ+ QModZd)` from a degree equality
`m = n`. -/
noncomputable def tdCast (M : Rep ℤ G) {m n : ℤ} (h : m = n) :
    (TateDisc M m →ₜ+ QModZd) ≃+ (TateDisc M n →ₜ+ QModZd) := by
  subst h; exact AddEquiv.refl _

omit [TotallyDisconnectedSpace G] in
/-- The topological degree cast along `rfl` is the identity. -/
@[simp] theorem tdCast_rfl (M : Rep ℤ G) (m : ℤ) : tdCast M (rfl : m = m) = AddEquiv.refl _ :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **`tateDual` is contravariant on composition.** -/
theorem tateDual_comp {M M' M'' : Rep ℤ G} {j j' j'' : ℤ}
    (f : TateDisc M j →+ TateDisc M' j') (g : TateDisc M' j' →+ TateDisc M'' j'') :
    tateDual (g.comp f) = (tateDual f).comp (tateDual g) := by
  ext χ x
  rw [AddMonoidHom.comp_apply, tateDual_apply, tateDual_apply, tateDual_apply,
    AddMonoidHom.comp_apply]

omit [TotallyDisconnectedSpace G] in
/-- The `tateDual` of a `tateProfinite` degree-cast `eqToHom` is the inverse
topological degree cast. -/
theorem tateDual_eqToHom_eq {M : Rep ℤ G} {m n : ℤ} (h : m = n)
    (hc : tateProfinite M m = tateProfinite M n) :
    tateDual (M := M) (M' := M) (j := m) (j' := n) (eqToHom hc).hom.toAddMonoidHom
      = (tdCast M h).symm.toAddMonoidHom := by
  subst h
  rw [tdCast_rfl]
  ext χ x
  rw [tateDual_apply]
  simp [eqToHom_refl]

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the topological degree cast** for the lower functoriality
maps `tateDual (ρ_*)`. -/
theorem ladderMapGrho_tdCast_natural {R F : Rep ℤ G} (ρ : R ⟶ F) {m n : ℤ} (h : m = n) :
    (ladderMapGrho ρ n).comp (tdCast F h).toAddMonoidHom
      = (tdCast R h).toAddMonoidHom.comp (ladderMapGrho ρ m) := by
  subst h
  rw [tdCast_rfl, tdCast_rfl]
  ext χ x
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **`tateDual` of a degree-cast-composed map factors** as the `tateDual` of the
base map, precomposed with the inverse topological degree cast. -/
theorem tateDual_comp_eqToHom {M M' : Rep ℤ G} {j j' j'' : ℤ}
    (f : tateProfinite M j ⟶ tateProfinite M' j') (h : j' = j'')
    (hc : tateProfinite M' j' = tateProfinite M' j'') :
    tateDual (M := M) (M' := M') (j := j) (j' := j'') (f ≫ eqToHom hc).hom.toAddMonoidHom
      = (tateDual (M := M) (M' := M') (j := j) (j' := j') f.hom.toAddMonoidHom).comp
          (tdCast M' h).symm.toAddMonoidHom := by
  subst h
  rw [tdCast_rfl]
  ext χ x
  rw [tateDual_apply, AddMonoidHom.comp_apply, tateDual_apply]
  simp [eqToHom_refl]

end DualDegCast

/-! ## Lower-row exactness (`ℚ/ℤ`-dual of the A-side positive Tate LES) -/

section Lower

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {i : ℤ} {hi : i ≤ 0} {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticals C fmC hCd i hi A F R)

/-- **`exactL₄`** (`dual:abstract`(i) Step 2, dual node `D(F,2-i)`):
`Function.Exact g₃ g₄`, exactness at the `D(F)`-node of the `ℚ/ℤ`-dual lower row
at degree `2-i`.  Read directly off the first clause of
`V.dualLowerRow_functionExact_rows` at `n = 2-i`. -/
-- blueprint.tex dual:abstract (i) Step 2 (lower row, dual node D(F,2-i))
theorem exactL₄ :
    Function.Exact (ladderMapGpi V.π (2 - i)) (ladderMapGrho V.ρ (2 - i)) := by
  obtain ⟨δ, _hagree, hFcl, _hAcl, _hRcl⟩ := V.dualLowerRow_functionExact_rows
  rw [ladderMapGpi_def, ladderMapGrho_def]
  exact hFcl (2 - i) (by omega)

/-- **`exactL₃`** (`dual:abstract`(i) Step 2, dual node `D(A,2-i)`):
`Function.Exact g₂ g₃`, exactness at the `D(A)`-node of the `ℚ/ℤ`-dual lower row.
The connecting map `g₂ = ladderMapG2` carries the unit sign `(-1)^{|i-1|+1}` (peeled
by `exact_zsmul_left`) and a `(2-i)+1 = 2-(i-1)` degree cast on its domain (a
surjective precomposition, `exact_comp_surjective`); the underlying exactness is the
second dual clause of `V.dualLowerRow_functionExact_rows` at `n = 2-i`. -/
-- blueprint.tex dual:abstract (i) Step 2 (lower row, dual node D(A,2-i))
theorem exactL₃ :
    Function.Exact
      (ladderMapG2 (ShortComplex.mk V.ρ V.π V.hρπ) V.hSE V.hRd V.hFd V.hAd i hi)
      (ladderMapGpi V.π (2 - i)) := by
  obtain ⟨δ, _hagree, _hFcl, hAcl, _hRcl⟩ := V.dualLowerRow_functionExact_rows
  have hcl := hAcl (2 - i) (by omega)
  have h : (2 - i) + 1 = 2 - (i - 1) := by ring
  rw [ladderMapG2_def, ladderMapGpi_def]
  refine exact_zsmul_left ((isUnit_one.neg).pow _) ?_
  rw [tateDual_comp_eqToHom _ h, AddMonoidHom.coe_comp]
  exact exact_comp_surjective (tdCast _ h).symm.surjective hcl

/-- **`exactL₂`** (`dual:abstract`(i) Step 2, dual node `D(R,2-(i-1))`):
`Function.Exact g₁ g₂`, exactness at the `D(R)`-node of the `ℚ/ℤ`-dual lower row.
The unit sign of `g₂` is peeled by `exact_zsmul_right`; the residual `(2-i)+1`
vs `2-(i-1)` degree mismatch across the node is absorbed by the ladder-of-`AddEquiv`s
lemma against the third dual clause of `V.dualLowerRow_functionExact_rows` at
`n = 2-i`. -/
-- blueprint.tex dual:abstract (i) Step 2 (lower row, dual node D(R,2-(i-1)))
theorem exactL₂ :
    Function.Exact (ladderMapGrho V.ρ (2 - (i - 1)))
      (ladderMapG2 (ShortComplex.mk V.ρ V.π V.hρπ) V.hSE V.hRd V.hFd V.hAd i hi) := by
  obtain ⟨δ, _hagree, _hFcl, _hAcl, hRcl⟩ := V.dualLowerRow_functionExact_rows
  have hcl := hRcl (2 - i) (by omega)
  have h : (2 - i) + 1 = 2 - (i - 1) := by ring
  rw [ladderMapG2_def, ladderMapGrho_def]
  refine exact_zsmul_right ((isUnit_one.neg).pow _) ?_
  rw [tateDual_comp_eqToHom _ h]
  refine (Function.Exact.iff_of_ladder_addEquiv
    (tdCast F h) (tdCast R h) (AddEquiv.refl _) ?_ ?_).mpr hcl
  · rw [← ladderMapGrho_def, ← ladderMapGrho_def]
    exact ladderMapGrho_tdCast_natural V.ρ h
  · ext χ x
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddMonoidHom.coe_ofClass,
      AddEquiv.symm_apply_apply, AddEquiv.refl_apply]

end Lower

end TateCohomology
