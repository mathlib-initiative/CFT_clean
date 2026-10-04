/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateLESBoundaryZeroSnakeExactInput
import CFT.ClassFormations.TateLESBoundaryZeroSnakeCoeff

/-!
# Part 9: the A-side snake-target `J`-limit reconcile with the true degree-`0` limit

Task `class-formations-6-2-4-3-2-3-3-2` (prerequisite for the terminal degree-`0`
snake-model assembly `class-formations-6-2-4-3-2-3-3`).  This module delivers the
target-side reconcile isomorphism (`τ₃`) the final `ShortComplex.exact_of_iso`
conjugation needs:

    unSnakeTargetALimitReconcileIso … :
      limit ((unNormImageSurjProperty A A'' j).ι ⋙ unSnakeTargetADiagram A)
        ≅ limit (layerTateZeroDiagram A).

It mirrors the A'-side `unSnakeTargetLimitLayerIso`
(`TateLESBoundaryZeroSnakeCoeff.lean`), but on the honest `\UN`-layer A-diagram
`unSnakeTargetADiagram A` (`TateLESBoundaryZeroSnakeExactInput.lean`, objects
`unSnakeTargetA A U = cokernel (ofHom (unLayerNorm A U)) = A^G/N_{G/U}(\UN_U A)`).

## Route (mirror of the A'-side `unSnakeTargetLimitLayerIso`)

1. **Cofinality** `limit ((…).ι ⋙ unSnakeTargetADiagram A) ≅ limit (unSnakeTargetADiagram A)`
   via `Functor.Initial.limitIso` (from `unNormImageSurjProperty_ι_initial`,
   supplied by `UNSurjHyp A A'' j`), exactly as `unSnakeδFactoredLimit` /
   `unSnakeTargetLimit` use it on the A'-side.
2. **A-side full-poset reconcile** `limit (unSnakeTargetADiagram A) ≅ A^G/N_G A`
   (`unSnakeTargetAReconcileIso`), the A-side mirror of `unSnakeTargetReconcileIso`:
   the concrete `k`-submodule inverse-limit presentation `unSnakeTargetAInvLimIso`
   followed by the universal-norm linear quotient equiv
   `unSnakeTargetALinearQuotEquiv`.
3. `limit (layerTateZeroDiagram A) ≅ A^G/N_G A` is `layerTateZeroLimitQuotIso A hA`
   (`TateLESBoundaryZeroSnakeCoeff.lean`).
4. Compose `(1) ≪≫ (2) ≪≫ (3).symm`.

Because the A-side vertical leg is the honest `\UN`-layer norm
`unLayerNorm A U : \UN_U(A) → A^G` (NOT the residual `unResidualNorm` the A'-side
snake target uses), the diagonal-kernel and denominator-closedness steps are
strictly cleaner than the A'-side: there is no residual-vs-`\UN` gap on this leg.
The `⊇` layer-comparison direction is the *same* Cantor compactness input
`exists_mem_layerUniversalNorms_layerNorm_eq` (`TateLESBoundaryZeroSnake.lean`),
here applied directly to `A`, and the denominator closedness reuses the
`\UN`-layer closedness `layerUniversalNorms_isClosed` transported by the
`tateZeroDenom_isClosed`-style continuous-norm map into `A^G`.

Per the `-3-2-3-1` note, we AVOID the `cokernel.desc`/`cokernel.π_desc` API on
`cokernel (ofHom (unLayerNorm A U))` per-level and work through the concrete
`k`-submodule limit presentation and universal-norm quotient equiv.

-- blueprint.tex cf:tate-les-lc(i) (A-side snake-target `J`-limit reconcile with `Θ⁰(G,A)`)
-- blueprint.tex cf:universal-norms-lc (`limit (unSnakeTargetADiagram A) ≅ A^G/N_G A`)
-/

open CategoryTheory CategoryTheory.Limits Representation CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Concrete `k`-submodule inverse-limit presentation of the A-side snake target

Mirrors `unSnakeTargetLimitSub` / `unSnakeTargetLimitCone` / `unSnakeTargetInvLimIso`
(`TateLESBoundaryZeroSnake.lean`), on the honest `\UN`-layer A-diagram.  Purely
formal — no `IsLevelCompact` hypothesis is required. -/

/-- The coherent-family `k`-submodule of the A-side snake-target diagram: tuples
`(x_U)` with `unSnakeTargetATransition A h (x_V) = x_U` for every `V ≤ U`.  The
concrete carrier of `varprojlim_U (A^G/N_{G/U}(\UN_U A))` over the non-opposite
poset `OpenNormalSubgroup G`. -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_U (A^G/N_{G/U}(\UN_U A))` as a `k`-submodule)
noncomputable def unSnakeTargetALimitSub (A : Rep k G) :
    Submodule k (∀ U : OpenNormalSubgroup G, unSnakeTargetA A U) where
  carrier := { x | ∀ (V U : OpenNormalSubgroup G) (h : V ≤ U),
    (unSnakeTargetATransition A h).hom (x V) = x U }
  zero_mem' := by intro V U h; simp
  add_mem' hx hy := by intro V U h; simp only [Pi.add_apply, map_add, hx V U h, hy V U h]
  smul_mem' c x hx := by intro V U h; simp only [Pi.smul_apply, map_smul, hx V U h]

omit [TotallyDisconnectedSpace G] in
theorem mem_unSnakeTargetALimitSub (A : Rep k G) {x} :
    x ∈ unSnakeTargetALimitSub A
      ↔ ∀ (V U : OpenNormalSubgroup G) (h : V ≤ U),
          (unSnakeTargetATransition A h).hom (x V) = x U :=
  Iff.rfl

/-- Evaluation-at-`U` `k`-linear map on `↥(unSnakeTargetALimitSub A)`. -/
noncomputable def unSnakeTargetALimitSubEval (A : Rep k G) (U : OpenNormalSubgroup G) :
    ↥(unSnakeTargetALimitSub A) →ₗ[k] unSnakeTargetA A U :=
  (LinearMap.proj U).comp (unSnakeTargetALimitSub A).subtype

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem unSnakeTargetALimitSubEval_apply (A : Rep k G) (U : OpenNormalSubgroup G)
    (x : ↥(unSnakeTargetALimitSub A)) :
    unSnakeTargetALimitSubEval A U x = x.1 U := rfl

/-- The explicit cone over `unSnakeTargetADiagram A` with cone point
`ModuleCat.of k ↥(unSnakeTargetALimitSub A)`; the leg at `U` is evaluation at `U`. -/
-- blueprint.tex cf:tate-les-lc(i) (limit cone of the A-side snake-target inverse system)
noncomputable def unSnakeTargetALimitCone (A : Rep k G) :
    Cone (unSnakeTargetADiagram A) where
  pt := ModuleCat.of k ↥(unSnakeTargetALimitSub A)
  π :=
    { app := fun U => ModuleCat.ofHom (unSnakeTargetALimitSubEval A U)
      naturality := fun V U φ => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (x.2 V U (leOfHom φ)).symm }

/-- The cone `unSnakeTargetALimitCone` is a limit cone. -/
-- blueprint.tex cf:tate-les-lc(i) (limit-cone universality of the A-side snake target)
noncomputable def unSnakeTargetALimitConeIsLimit (A : Rep k G) :
    IsLimit (unSnakeTargetALimitCone A) where
  lift s := ModuleCat.ofHom <|
    LinearMap.codRestrict (unSnakeTargetALimitSub A)
      (LinearMap.pi fun U => (s.π.app U).hom)
      (fun x V U h => by
        have hw := congrArg (fun m => m x) (s.w (homOfLE h))
        exact hw)
  fac s U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  uniq s m hm := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext U
    have hval := congrArg (fun mm => mm x) (hm U)
    exact hval

/-- **The concrete `k`-submodule inverse-limit presentation of the A-side snake
target.**  `limit (unSnakeTargetADiagram A) = varprojlim_U (A^G/N_{G/U}(\UN_U A))`
is the concrete `k`-module inverse limit `↥(unSnakeTargetALimitSub A)`.  Purely
formal — no `IsLevelCompact` hypothesis is required. -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_U (A^G/N_{G/U}(\UN_U A))` inverse-limit
-- presentation)
noncomputable def unSnakeTargetAInvLimIso (A : Rep k G) :
    limit (unSnakeTargetADiagram A) ≅ ModuleCat.of k ↥(unSnakeTargetALimitSub A) :=
  limit.isoLimitCone ⟨unSnakeTargetALimitCone A, unSnakeTargetALimitConeIsLimit A⟩

/-! ## The `k`-linear diagonal of invariants into the A-side snake-target limit

Mirrors `unSnakeTargetDiagLinear` (`TateLESBoundaryZeroSnake.lean`): the constant
coherent family `c ↦ [c]_U = cokernel.π (ofHom (unLayerNorm A U)) c`, coherent by
`unSnakeTargetATransition_cokernelπ`. -/

/-- **The `k`-linear diagonal** `A^G →ₗ[k] varprojlim_U (A^G/N_{G/U}(\UN_U A))`.
Sends an invariant `c` to the constant coherent family of its classes
`[c]_U = cokernel.π (unLayerNorm A U) c`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A^G → varprojlim_U (A^G/N_{G/U}(\UN_U A))`)
noncomputable def unSnakeTargetADiagLinear (A : Rep k G) :
    invariants A.ρ →ₗ[k] ↥(unSnakeTargetALimitSub A) where
  toFun c := ⟨fun U => (cokernel.π (ModuleCat.ofHom (unLayerNorm A U))).hom c,
    fun V U h => unSnakeTargetATransition_cokernelπ A h c⟩
  map_add' a b := by
    apply Subtype.ext; funext U
    exact map_add (cokernel.π (ModuleCat.ofHom (unLayerNorm A U))).hom a b
  map_smul' r a := by
    apply Subtype.ext; funext U
    exact map_smul (cokernel.π (ModuleCat.ofHom (unLayerNorm A U))).hom r a

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem unSnakeTargetADiagLinear_apply (A : Rep k G) (c : invariants A.ρ)
    (U : OpenNormalSubgroup G) :
    (unSnakeTargetADiagLinear A c).1 U
      = (cokernel.π (ModuleCat.ofHom (unLayerNorm A U))).hom c := rfl

/-! ## Layer comparison for the A-side (the clean `\UN`-leg) -/

omit [TotallyDisconnectedSpace G] in
/-- **`⊆`-per-level layer comparison (A-side).**  Every `\UN`-layer norm image lies
inside the full-layer norm image `normImage A U`: for `x ∈ \UN_U(A) ⊆ A^U`,
`N_{G/U}(x) = layerNorm A U x`, a generator of `normImage A U`.  A-side mirror of
`unResidualNorm_mem_normImage`, but with no residual gap: the vertical leg is the
honest `\UN`-layer norm `unLayerNorm A`. -/
-- blueprint.tex cf:tate-les-lc(i) (`range(unLayerNorm A U) ⊆ normImage A U`)
theorem unLayerNorm_mem_normImage (A : Rep k G) (U : OpenNormalSubgroup G)
    (x : layerUniversalNorms A U) :
    ((unLayerNorm A U x : invariants A.ρ) : A) ∈ normImage A U := by
  rw [normImage]
  refine Submodule.mem_map.2
    ⟨layerNorm A U (x : Rep.quotientToInvariants A U.toSubgroup),
      LinearMap.mem_range_self _ _, ?_⟩
  rw [Submodule.subtype_apply, unLayerNorm_coe]

omit [TotallyDisconnectedSpace G] in
/-- **`c` is a `\UN`-layer norm at each level, from universal-norm membership.**
If `(↑c)` is a full-layer norm image from *every* level `V`, then already at a
*fixed* level `U` there is an `x' ∈ \UN_U(A)` with `unLayerNorm A U x' = c`.

This is the A-side of `mem_unResidualNorm_range_of_forall_mem_normImage`, but here
the `⊇`-per-level direction is the *same* Cantor step
`exists_mem_layerUniversalNorms_layerNorm_eq` applied directly to `A` (no residual
preimage): the compactness lemma already produces a layer *universal* norm
`x' ∈ \UN_U(A)` with `layerNorm A U x' = c`, which is exactly a preimage under
`unLayerNorm A U`. -/
-- blueprint.tex cf:tate-les-lc(i) / cf:universal-norms-lc (`⋂_U range(unLayerNorm A U) = N_G A`)
theorem mem_unLayerNorm_range_of_forall_mem_normImage (A : Rep k G)
    (hA : IsLevelCompact A) (c : invariants A.ρ)
    (h : ∀ V : OpenNormalSubgroup G, ((c : invariants A.ρ) : A) ∈ normImage A V)
    (U : OpenNormalSubgroup G) :
    c ∈ LinearMap.range (unLayerNorm A U) := by
  obtain ⟨x', hx'UN, hx'norm⟩ :=
    exists_mem_layerUniversalNorms_layerNorm_eq A hA c h U
  refine ⟨⟨x', hx'UN⟩, ?_⟩
  apply Subtype.ext
  rw [unLayerNorm_coe]
  exact hx'norm

/-! ## Kernel of the A-side snake-target diagonal -/

omit [TotallyDisconnectedSpace G] in
/-- **Kernel of the A-side snake-target diagonal.**  `c ∈ ker` iff every class
`[c]_U` vanishes, i.e. `c` is a `\UN`-layer norm at every level, which (via the
layer comparison) is exactly `(↑c) ∈ N_G A`, i.e.
`c ∈ (universalNorms A).comap (invariants A.ρ).subtype`.  A-side mirror of
`unSnakeTargetDiagLinear_ker`. -/
-- blueprint.tex cf:tate-les-lc(i) (`ker(A-diagonal) = N_G A ∩ A^G`)
theorem unSnakeTargetADiagLinear_ker (A : Rep k G) (hA : IsLevelCompact A) :
    LinearMap.ker (unSnakeTargetADiagLinear A)
      = (universalNorms A).comap (invariants A.ρ).subtype := by
  ext c
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply,
    mem_universalNorms]
  constructor
  · intro hker U
    have hzero := congrArg (fun z => z.1 U) hker
    simp only [unSnakeTargetADiagLinear_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at hzero
    obtain ⟨x, hx⟩ := (cokernelπ_hom_apply_eq_zero_iff
      (ModuleCat.ofHom (unLayerNorm A U)) c).mp hzero
    rw [ModuleCat.hom_ofHom] at hx
    have hmem := unLayerNorm_mem_normImage A U x
    rwa [hx] at hmem
  · intro h
    apply Subtype.ext; funext U
    rw [unSnakeTargetADiagLinear_apply]
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
    refine (cokernelπ_hom_apply_eq_zero_iff
      (ModuleCat.ofHom (unLayerNorm A U)) c).mpr ?_
    rw [ModuleCat.hom_ofHom]
    exact mem_unLayerNorm_range_of_forall_mem_normImage A hA c h U

/-! ## Denominator closedness and diagonal surjectivity (A-side) -/

omit [TotallyDisconnectedSpace G] in
/-- **Closedness of the A-side `\UN`-layer norm denominator.**  For level-compact
`A`, each `range(unLayerNorm A U)` is a closed subset of the compact Hausdorff
`A^G` (topology `invariantsTopology hA`).  It is the continuous image, under the
norm-into-invariants map `Φ`, of the compact `\UN`-layer `\UN_U(A)`
(`layerUniversalNorms_isClosed`), hence compact, hence closed in the Hausdorff
`A^G`.  A-side (clean `\UN`-leg) mirror of `unResidualNorm_range_isClosed` — no
residual preimage layer is needed. -/
-- blueprint.tex cf:tate-les-lc(i) (`range(N_{G/U} : \UN_U A → A^G)` closed in `A^G`)
theorem unLayerNorm_range_isClosed (A : Rep k G) (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @IsClosed _ (invariantsTopology hlc)
      (SetLike.coe (LinearMap.range (unLayerNorm A U))) := by
  let := invariantsTopology hlc
  let tU := hlc.topology U.toOpenSubgroup
  let tT := hlc.topology (⊤ : OpenSubgroup G)
  have := invariants_t2Space hlc
  have := hlc.compactSpace U.toOpenSubgroup
  have := hlc.compactSpace (⊤ : OpenSubgroup G)
  have := hlc.t2Space U.toOpenSubgroup
  -- the inclusion `A^⊤ → A^U` (action of `1`), a continuous embedding
  have hincl : ∀ v : G, v ∈ U.toOpenSubgroup →
      (1 : G)⁻¹ * v * 1 ∈ (⊤ : OpenSubgroup G) := fun v _ => Subgroup.mem_top _
  set incl : invSub A (⊤ : OpenSubgroup G) →ₗ[k] invSub A U.toOpenSubgroup :=
    sigmaMap A (1 : G) hincl with hincl_def
  have hincl_cont : @Continuous _ _ tT tU incl :=
    hlc.continuous_sigmaMap (⊤ : OpenSubgroup G) U.toOpenSubgroup (1 : G) hincl
  have hincl_inj : Function.Injective incl := by
    intro a b hab
    apply Subtype.ext
    have := congrArg (Subtype.val) hab
    simpa [hincl_def, sigmaMap_apply] using this
  have hincl_emb : @Topology.IsEmbedding _ _ tT tU incl :=
    (hincl_cont.isClosedEmbedding hincl_inj).isEmbedding
  -- the norm as a map `A^U → A^⊤`
  have hmem_top : ∀ a : Rep.quotientToInvariants A U.toSubgroup,
      ((layerNorm A U a : A)) ∈ invSub A (⊤ : OpenSubgroup G) := by
    intro a u
    have h := congrArg (Subtype.val)
      (Representation.self_norm_apply (Rep.quotientToInvariants A U.toSubgroup).ρ (u : G) a)
    exact h
  set normToTop :
      Rep.quotientToInvariants A U.toSubgroup →ₗ[k] invSub A (⊤ : OpenSubgroup G) :=
    { toFun := fun a => ⟨(layerNorm A U a : A), hmem_top a⟩
      map_add' := fun a b => by apply Subtype.ext; simp
      map_smul' := fun m a => by apply Subtype.ext; simp } with hnormToTop_def
  have hcomp : (incl : invSub A (⊤ : OpenSubgroup G) → invSub A U.toOpenSubgroup) ∘ normToTop
      = ⇑(layerNorm A U) := by
    funext a
    apply Subtype.ext
    simp [hincl_def, hnormToTop_def, sigmaMap_apply]
  have hnorm_cont : @Continuous _ _ tU tT normToTop := by
    rw [hincl_emb.continuous_iff, hcomp]
    exact layerNorm_continuous hlc U
  -- transport into `A^G` along the homeomorphism
  set Φ : Rep.quotientToInvariants A U.toSubgroup → invariants A.ρ :=
    fun a => (invariantsEquivTop A).symm (normToTop a) with hΦ_def
  have hΦ_cont : @Continuous _ _ tU (invariantsTopology hlc) Φ := by
    have hsymm := (invariantsHomeomorph hlc).symm.continuous
    exact hsymm.comp hnorm_cont
  have hΦ_val : ∀ a, ((Φ a : invariants A.ρ) : A) = ((layerNorm A U a : A)) := by
    intro a
    rw [hΦ_def]
    change ((invariantsEquivTop A).symm (normToTop a) : A) = _
    rw [invariantsEquivTop, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
    rfl
  -- `range(unLayerNorm A U) = Φ '' (\UN_U A)`
  have hrange : SetLike.coe (LinearMap.range (unLayerNorm A U))
      = Φ '' (SetLike.coe (layerUniversalNorms A U)) := by
    ext c
    simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_image]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(x : Rep.quotientToInvariants A U.toSubgroup), x.2, ?_⟩
      apply Subtype.ext
      rw [hΦ_val, unLayerNorm_coe]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨⟨a, ha⟩, ?_⟩
      apply Subtype.ext
      rw [unLayerNorm_coe, hΦ_val]
  rw [hrange]
  have hcl : @IsClosed _ tU (SetLike.coe (layerUniversalNorms A U)) :=
    layerUniversalNorms_isClosed hlc U
  exact (hcl.isCompact.image hΦ_cont).isClosed

omit [TotallyDisconnectedSpace G] in
/-- **Per-level component of the A-side diagonal is surjective.**  The map
`c ↦ [c]_U = (unSnakeTargetADiagLinear A c).1 U` is onto `unSnakeTargetA A U`,
because `cokernel.π` is epi.  A-side mirror of
`unSnakeTargetDiag_component_surjective`. -/
-- blueprint.tex cf:tate-les-lc(i) (A-side per-level `[·]_U` onto)
theorem unSnakeTargetADiag_component_surjective (A : Rep k G) (U : OpenNormalSubgroup G) :
    Function.Surjective (fun c => (unSnakeTargetADiagLinear A c).1 U) := by
  intro z
  have hsurj : Function.Surjective
      (cokernel.π (ModuleCat.ofHom (unLayerNorm A U))).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨c, hc⟩ := hsurj z
  refine ⟨c, ?_⟩
  change (unSnakeTargetADiagLinear A c).1 U = z
  rw [unSnakeTargetADiagLinear_apply]
  exact hc

omit [TotallyDisconnectedSpace G] in
/-- **Fibre description of the A-side diagonal component.**  Two invariants have
the same class `[·]_U` iff their difference is a `\UN`-layer norm at level `U`.
A-side mirror of `unSnakeTargetDiag_component_eq_iff`. -/
-- blueprint.tex cf:tate-les-lc(i) (A-side `[c]_U = [c']_U ↔ c - c' ∈ range(N_{G/U})`)
theorem unSnakeTargetADiag_component_eq_iff (A : Rep k G) (U : OpenNormalSubgroup G)
    (c c' : invariants A.ρ) :
    (unSnakeTargetADiagLinear A c).1 U = (unSnakeTargetADiagLinear A c').1 U
      ↔ c - c' ∈ LinearMap.range (unLayerNorm A U) := by
  change (cokernel.π (ModuleCat.ofHom (unLayerNorm A U))).hom c
      = (cokernel.π (ModuleCat.ofHom (unLayerNorm A U))).hom c'
    ↔ c - c' ∈ LinearMap.range (unLayerNorm A U)
  rw [← sub_eq_zero, ← map_sub, cokernelπ_hom_apply_eq_zero_iff, ModuleCat.hom_ofHom]

omit [TotallyDisconnectedSpace G] in
/-- **Surjectivity of the A-side snake-target diagonal.**  For level-compact `A`,
the diagonal `A^G → varprojlim_U (A^G/N_{G/U}(\UN_U A))` is onto.  Cantor's
nested-closed-set intersection over `OpenNormalSubgroup G` on the compact Hausdorff
`A^G`: each fibre `S U` is a coset of the closed denominator
`range(unLayerNorm A U)` (`unLayerNorm_range_isClosed`), nonempty because the
component is onto, and antitone in `U` by coherence.  A-side mirror of
`unSnakeTargetDiagLinear_surjective`, needing only `IsLevelCompact A`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A^G → varprojlim_U (A^G/N_{G/U}(\UN_U A))` onto)
theorem unSnakeTargetADiagLinear_surjective (A : Rep k G) (hlc : IsLevelCompact A) :
    Function.Surjective (unSnakeTargetADiagLinear A) := by
  let := invariantsTopology hlc
  have := invariants_compactSpace hlc
  have := invariants_t2Space hlc
  have := invariants_topologicalAddGroup hlc
  have : Nonempty (OpenNormalSubgroup G) := ⟨topOpenNormal⟩
  intro y
  set S : OpenNormalSubgroup G → Set (invariants A.ρ) :=
    fun U => {c | (unSnakeTargetADiagLinear A c).1 U = y.1 U} with hS
  have hanti : ∀ {V U : OpenNormalSubgroup G}, V ≤ U → S V ⊆ S U := by
    intro V U h c hc
    simp only [hS, Set.mem_ofPred_eq] at hc ⊢
    rw [← (unSnakeTargetADiagLinear A c).2 V U h, hc, y.2 V U h]
  have hdir : Directed (· ⊇ ·) S :=
    fun U₁ U₂ => ⟨U₁ ⊓ U₂, hanti inf_le_left, hanti inf_le_right⟩
  have hne : ∀ U, (S U).Nonempty := by
    intro U
    obtain ⟨c, hc⟩ := unSnakeTargetADiag_component_surjective A U (y.1 U)
    exact ⟨c, hc⟩
  have hcl : ∀ U, IsClosed (S U) := by
    intro U
    obtain ⟨c₀, hc₀⟩ := unSnakeTargetADiag_component_surjective A U (y.1 U)
    have hSeq : S U =
        (· + c₀) '' (SetLike.coe (LinearMap.range (unLayerNorm A U))) := by
      ext c
      simp only [hS, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
      rw [← hc₀, unSnakeTargetADiag_component_eq_iff A U c c₀]
      constructor
      · intro h
        exact ⟨c - c₀, h, by abel⟩
      · rintro ⟨z, hz, rfl⟩
        simpa using hz
    rw [hSeq]
    exact isClosedMap_add_right c₀ _ (unLayerNorm_range_isClosed A hlc U)
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hdir hne (fun U => (hcl U).isCompact) hcl
  refine ⟨c, ?_⟩
  apply Subtype.ext
  funext U'
  exact Set.mem_iInter.mp hc U'

/-! ## The A-side full-poset reconcile `limit (unSnakeTargetADiagram A) ≅ A^G/N_G A` -/

/-- **`k`-linear form of the A-side snake-target limit.**  For level-compact `A`,
the concrete A-side snake-target inverse limit
`↥(unSnakeTargetALimitSub A) = varprojlim_U (A^G/N_{G/U}(\UN_U A))` is `k`-linearly
isomorphic to `A^G / (N_G A ∩ A^G)`, via the diagonal (surjective, with the
universal-norm kernel).  A-side mirror of `unSnakeTargetLinearQuotEquiv`. -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_U (A^G/N_{G/U}(\UN_U A)) ≅ A^G/N_G A`)
noncomputable def unSnakeTargetALinearQuotEquiv (A : Rep k G) (hA : IsLevelCompact A) :
    ↥(unSnakeTargetALimitSub A) ≃ₗ[k]
      ((invariants A.ρ) ⧸ (universalNorms A).comap (invariants A.ρ).subtype) :=
  ((LinearMap.quotKerEquivOfSurjective (unSnakeTargetADiagLinear A)
        (unSnakeTargetADiagLinear_surjective A hA)).symm.trans
    (Submodule.quotEquivOfEq _ _ (unSnakeTargetADiagLinear_ker A hA)))

/-- **A-side full-poset reconcile iso.**  `limit (unSnakeTargetADiagram A) ≅
A^G/N_G A = invariants A.ρ ⧸ (universalNorms A).comap …`, the concrete inverse-limit
presentation `unSnakeTargetAInvLimIso` followed by the `k`-linear universal-norm
identification `unSnakeTargetALinearQuotEquiv`.  A-side mirror of
`unSnakeTargetReconcileIso`; cleaner because the vertical leg is the honest
`\UN`-layer norm (no residual layers). -/
-- blueprint.tex cf:tate-les-lc(i) / cf:universal-norms-lc
-- (`limit (unSnakeTargetADiagram A) ≅ A^G/N_G A`)
noncomputable def unSnakeTargetAReconcileIso (A : Rep k G) (hA : IsLevelCompact A) :
    limit (unSnakeTargetADiagram A) ≅
      ModuleCat.of k
        ((invariants A.ρ) ⧸ (universalNorms A).comap (invariants A.ρ).subtype) :=
  unSnakeTargetAInvLimIso A ≪≫ (unSnakeTargetALinearQuotEquiv A hA).toModuleIso

/-! ## The A-side snake-target `J`-limit reconcile (τ₃) -/

/-- **The A-side snake-target `J`-limit reconcile isomorphism (`τ₃`).**  Identifies
the A-side snake-target `J`-limit
`limit ((unNormImageSurjProperty A A'' j).ι ⋙ unSnakeTargetADiagram A)` with the
true degree-`0` limit `limit (layerTateZeroDiagram A) = Θ⁰(G,A)`, mirroring the
A'-side `unSnakeTargetLimitLayerIso` on the honest `\UN`-layer A-diagram.

Composite of:
* cofinality `Functor.Initial.limitIso` (from `unNormImageSurjProperty_ι_initial`,
  supplied by `UNSurjHyp A A'' j`);
* the A-side full-poset reconcile `unSnakeTargetAReconcileIso A hA`
  (`limit (unSnakeTargetADiagram A) ≅ A^G/N_G A`);
* `(layerTateZeroLimitQuotIso A hA).symm`
  (`A^G/N_G A ≅ limit (layerTateZeroDiagram A)`).

The full LES standing hypotheses (`A' A'' i hij hexact hmono hA' hA''`,
continuity `hi hj`) are carried faithfully; only `A''`/`j`/`h` (the cofinal index)
and `A`/`hA` enter the construction, since the A-side reconcile depends only on the
A-diagram. -/
-- blueprint.tex cf:tate-les-lc(i) (A-side snake-target `J`-limit reconcile τ₃, ~7466)
noncomputable def unSnakeTargetALimitReconcileIso (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (_hij : i ≫ j = 0)
    (_hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (_hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (_hi : IsContinuousFixedMap hA' hA i) (_hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) :
    limit ((unNormImageSurjProperty A A'' j).ι ⋙ unSnakeTargetADiagram A)
      ≅ limit (layerTateZeroDiagram A) :=
  haveI := unNormImageSurjProperty_ι_initial A A'' j h
  Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι (unSnakeTargetADiagram A)
    ≪≫ unSnakeTargetAReconcileIso A hA
    ≪≫ (layerTateZeroLimitQuotIso A hA).symm

end CFT.ClassFormations
