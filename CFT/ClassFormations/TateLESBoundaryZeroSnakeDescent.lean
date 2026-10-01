/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CFT.ClassFormations.TateLESBoundaryZeroSnakePresentation

/-!
# δ kills `Y`: the terminal snake connecting map vanishes on the augmentation submodule

This module records the descent fact underlying the δ-kills-`Y` factorization
`unSnakeδFactored_U` (blueprint `cf:tate-les-lc`(i), blueprint.tex ~7455–7466):
the unfactored terminal-snake connecting map

  `unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj :
     unSnakeSource A'' U ⟶ unSnakeTarget A' A A'' i j hij hexact hmono U`

**KILLS** the augmentation submodule
`Y(A'',U) = I_{G/U}·\UN_U(A'') ⊆ X(A'',U) = unSnakeSource A'' U`
(fixed as `unSnakeAug A'' U` in `TateLESBoundaryZeroSnakePresentation`).

## Strategy

The connecting map of the honest snake `normSnakeInputUN` satisfies the snake-lemma
identity `L₀.g ≫ δ = 0` (`ShortComplex.SnakeInput.L₀_g_δ`).  Conjugating by the two
objectwise presentation isos (which is exactly the definition of `unSnakeδ_U`), the
composite

  `unSnakeSourceFromL₀ = (normSnakeInputUN …).L₀.g ≫ (unSnakeL₀X₃Iso …).hom
     : (normSnakeInputUN …).L₀.X₂ ⟶ unSnakeSource A'' U`

therefore also satisfies `unSnakeSourceFromL₀ ≫ unSnakeδ_U = 0`
(`unSnakeSourceFromL₀_comp_unSnakeδ_U`).  Since the augmentation submodule
`Y = unSnakeAug A'' U` is contained in the range of `unSnakeSourceFromL₀`
(`unSnakeAug_le_range_unSnakeSourceFromL₀`; this is the concrete augmentation /
`\UN`-surjectivity content, deferred to a follow-up proof task), every element of `Y`
lies in `ker(unSnakeδ_U)`, i.e. the composite `(Y ↪ unSnakeSource) ≫ unSnakeδ_U`
vanishes (`unSnakeδ_U_comp_unSnakeAug_subtype`).
-/

open CategoryTheory Limits Representation CFT.ProfiniteCohomology CFT.Foundations

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

section Descent

variable (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
  (hsurj : UNNormImageSurjAt A A'' j U)

/-- The snake-source leg `L₀.g` of `normSnakeInputUN`, presented into the honest
snake source `unSnakeSource A'' U` via the objectwise kernel iso `unSnakeL₀X₃Iso`.
Concretely this is the restriction of `N_U(j) : \UN_U(A) → \UN_U(A'')` to the kernels
of the two norm legs; its image is the augmentation `Y(A'',U)`
(`unSnakeAug_le_range_unSnakeSourceFromL₀`), and it is killed by `unSnakeδ_U`
(`unSnakeSourceFromL₀_comp_unSnakeδ_U`). -/
-- blueprint.tex cf:tate-les-lc(i) (`L₀.g` presented into `X(A'',U)`)
noncomputable def unSnakeSourceFromL₀ :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₀.X₂ ⟶ unSnakeSource A'' U :=
  (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₀.g
    ≫ (unSnakeL₀X₃Iso A' A A'' i j hij hexact hmono U hsurj).hom

attribute [implicit_reducible] unSnakeSourceFromL₀

-- maxHeartbeats override RETIRED (hygiene-heartbeats-27-1): builds at the 200000 default (measured).
/-- **The snake-lemma identity, conjugated to the honest source.**  The presented
snake leg `unSnakeSourceFromL₀` is killed by the terminal connecting map `unSnakeδ_U`:
this is `ShortComplex.SnakeInput.L₀_g_δ` (`L₀.g ≫ δ = 0`) transported across the source
presentation iso `unSnakeL₀X₃Iso` (which cancels against the same iso in the definition
of `unSnakeδ_U`). -/
-- blueprint.tex cf:tate-les-lc(i) (`L₀.g ≫ δ = 0`, terminal snake)
theorem unSnakeSourceFromL₀_comp_unSnakeδ_U :
    unSnakeSourceFromL₀ A' A A'' i j hij hexact hmono U hsurj
        ≫ unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj = 0 := by
  simp only [unSnakeSourceFromL₀, unSnakeδ_U, Category.assoc, Iso.hom_inv_id_assoc]
  -- Goal: `L₀.g ≫ unSnakeδRaw ≫ (unSnakeL₃X₁Iso …).hom = 0`.
  rw [show unSnakeδRaw A' A A'' i j hij hexact hmono U hsurj
        = (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).δ from rfl,
    ← Category.assoc,
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₀_g_δ, zero_comp]

/-! ## Concrete augmentation / `\UN`-surjectivity content

The categorical range statement reduces to the following purely algebraic facts
about the finite-layer norm map `N_U(j) = unNormImageMap` and the level-`U` norm
`N_{G/U} = unLayerNorm`, phrased over the residual `G/U`-representations
`\UN_U(·) = (univNormFamily ·).residualRep U`. -/

-- BUMP (A.1, translation 5): `unNormImageMap`/`unLayerNorm` (stated on `↥(layerUniversalNorms …)`)
-- are applied to elements of the `def`-wrapped carrier `↑((univNormFamily _).residualRep U)`, and
-- `unSnakeL₀X₂Iso` is typed through `(normSnakeInputUN …).L₀.X₂`; these goals are type-correct only
-- at `default`, so `rw` needs the `.types` knob off.

/-- **`N_U(j)` is `G/U`-equivariant** on the residual representations: it intertwines
the residual actions on `\UN_U(A)` and `\UN_U(A'')`.  Restriction of the equivariant
layer coefficient map `fixedRepMap` (`Rep.hom_comm_apply`). -/
-- blueprint.tex cf:tate-les-lc(i) (`N_U(j)` equivariant, residual actions)
private lemma unNormImageMap_residual_ρ (g : G ⧸ U.toSubgroup)
    (v : (univNormFamily A).residualRep U) :
    unNormImageMap A A'' j U (((univNormFamily A).residualRep U).ρ g v)
      = ((univNormFamily A'').residualRep U).ρ g (unNormImageMap A A'' j U v) := by
  apply Subtype.ext
  rw [unNormImageMap_coe, FlexibleFamily.residualRep_ρ_coe,
    FlexibleFamily.residualRep_ρ_coe, unNormImageMap_coe, Rep.hom_comm_apply]


/-- **`N_{G/U}` kills the residual augmentation direction**: the finite-group norm is
invariant under the residual `G/U`-action, `N_{G/U}(ρ g v) = N_{G/U}(v)`
(`Representation.norm_self_apply`). -/
-- blueprint.tex cf:tate-les-lc(i) (`N(ρ g a) = N a`, norm kills augmentation)
private lemma unLayerNorm_residual_ρ (g : G ⧸ U.toSubgroup)
    (v : (univNormFamily A).residualRep U) :
    unLayerNorm A U (((univNormFamily A).residualRep U).ρ g v) = unLayerNorm A U v := by
  apply Subtype.ext
  rw [unLayerNorm_coe, unLayerNorm_coe, FlexibleFamily.residualRep_ρ_coe, layerNorm,
    Representation.norm_self_apply]


/-- **Augmentation surjectivity.**  Every element of the coinvariant augmentation
kernel `I_{G/U}·\UN_U(A'') = Coinvariants.ker` is the image under `N_U(j)` of a
norm-killed element of `\UN_U(A)`: each generator `(σ - 1)·m` equals
`N_U(j)((σ - 1)·a)` with `a` a `\UN`-preimage of `m` (`hsurj`) and `(σ - 1)·a` killed
by `N_{G/U}` (`unLayerNorm_residual_ρ`). -/
-- blueprint.tex cf:tate-les-lc(i) (`I_{G/U}\UN_U(A'') ⊆ N_U(j)(ker N_{G/U})`)
private lemma unSnakeAug_aug_surj (hsurjU : UNNormImageSurjAt A A'' j U)
    {x : layerUniversalNorms A'' U}
    (hx : x ∈ Representation.Coinvariants.ker ((univNormFamily A'').residualRep U).ρ) :
    x ∈ Submodule.map (unNormImageMap A A'' j U) (LinearMap.ker (unLayerNorm A U)) := by
  have hle : Representation.Coinvariants.ker ((univNormFamily A'').residualRep U).ρ
      ≤ Submodule.map (unNormImageMap A A'' j U) (LinearMap.ker (unLayerNorm A U)) := by
    rw [Representation.Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨g, y⟩, rfl⟩
    rw [UNNormImageSurjAt] at hsurjU
    obtain ⟨a, ha⟩ := hsurjU y
    set b : (univNormFamily A).residualRep U := ⟨a.1, a.2⟩ with hb
    -- The preimage `w = (σ - 1)·b` of the generator `(σ - 1)·m` (`m = N_U(j) b = y`), living in
    -- `ker(N_{G/U}(A))` by `unLayerNorm_residual_ρ` and mapping onto `(σ - 1)·m` by
    -- `unNormImageMap_residual_ρ`.
    --
    -- Carrier reconciliation.  `w` lands in the residual carrier `↥residualRep`, while
    -- `unLayerNorm`/`unNormImageMap`/`ker` are stated over `↥layerUniversalNorms`.  The two
    -- carriers are DEFEQ (the residual rep's `V` is `ModuleCat.of k ↥layerUniversalNorms`) but
    -- not syntactically equal, so `rw`-based `map_sub`/`mem_ker` (instances transparency) fail
    -- directly on `w`.  We build `map_sub` in TERM mode (default transparency splits the residual
    -- subtraction up to defeq into a residual-carrier subtraction), rewrite the residual-ρ
    -- helpers (whose argument is now residual-typed, matching `b` without a stray coercion node)
    -- on that hypothesis, then discharge each subgoal with `exact`, whose defeq check bridges the
    -- residual/`layerUniversalNorms` carrier gap.
    refine ⟨((univNormFamily A).residualRep U).ρ g b - b, ?_, ?_⟩
    · -- `w = (σ-1)·b ∈ ker(N_{G/U})`: `N_{G/U}(ρ g b) = N_{G/U}(b)`, so their difference is 0.
      -- All combination is term-mode: `map_sub` splits `w`, `unLayerNorm_residual_ρ` gives
      -- `N(ρ g b) = N b`, and `sub_eq_zero.mpr` closes `N(ρ g b) - N b = 0`.
      have e1 := map_sub (unLayerNorm A U) (((univNormFamily A).residualRep U).ρ g b) b
      exact LinearMap.mem_ker.mpr
        (e1.trans (sub_eq_zero.mpr (unLayerNorm_residual_ρ (g := g) (v := b))))
    · -- `N_U(j)(w) = (σ-1)·y`: equivariance of `N_U(j)` plus `N_U(j) b = y` (from `ha`).
      have hby : unNormImageMap A A'' j U b = y := ha
      have e1 := map_sub (unNormImageMap A A'' j U) (((univNormFamily A).residualRep U).ρ g b) b
      -- `N_U(j)(ρ g b) = ρ g (N_U(j) b) = ρ g y` and `N_U(j) b = y`; assemble by `congr_arg₂`.
      have h4a : unNormImageMap A A'' j U (((univNormFamily A).residualRep U).ρ g b)
          = ((univNormFamily A'').residualRep U).ρ g (unNormImageMap A A'' j U b) :=
        unNormImageMap_residual_ρ (A := A) (A'' := A'') (j := j) (U := U) (g := g) (v := b)
      have h4 : unNormImageMap A A'' j U (((univNormFamily A).residualRep U).ρ g b)
          = ((univNormFamily A'').residualRep U).ρ g y :=
        h4a.trans (congrArg (((univNormFamily A'').residualRep U).ρ g) hby)
      exact e1.trans (congr_arg₂ (· - ·) h4 hby)
  exact hle hx

/-! ## Categorical presentation of the snake leg as the concrete `N_U(j)` restriction -/

-- maxHeartbeats override RETIRED (hygiene-heartbeats-27-1): builds at the 200000 default (measured).
/-- The source presentation iso `L₀.X₃ ≅ unSnakeSource A'' U`, in inclusion form:
composed with the kernel inclusion it is the `τ₃` of the snake vertical `v₀₁`
(`kernelComparison_comp_ι`). -/
lemma unSnakeL₀X₃Iso_hom_ι :
    (unSnakeL₀X₃Iso A' A A'' i j hij hexact hmono U hsurj).hom
        ≫ kernel.ι (ModuleCat.ofHom (unLayerNorm A'' U))
      = ((normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).v₀₁).τ₃ := by
  rw [unSnakeL₀X₃Iso, PreservesKernel.iso_hom]
  exact kernelComparison_comp_ι (normVertUN A' A A'' i j hij hexact hmono U) ShortComplex.π₃

/-- The middle objectwise kernel presentation `L₀.X₂ ≅ kernel N_{G/U}(A)`. -/
noncomputable def unSnakeL₀X₂Iso :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₀.X₂
      ≅ kernel (ModuleCat.ofHom (unLayerNorm A U)) :=
  PreservesKernel.iso ShortComplex.π₂ (normVertUN A' A A'' i j hij hexact hmono U)

-- maxHeartbeats override RETIRED (hygiene-heartbeats-27-1): builds at the 200000 default (measured).
-- see `unSnakeL₀X₃Iso_hom_ι`.
/-- Inclusion form of `unSnakeL₀X₂Iso`: composed with the kernel inclusion it is the
`τ₂` of the snake vertical `v₀₁`. -/
lemma unSnakeL₀X₂Iso_hom_ι :
    (unSnakeL₀X₂Iso A' A A'' i j hij hexact hmono U hsurj).hom
        ≫ kernel.ι (ModuleCat.ofHom (unLayerNorm A U))
      = ((normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).v₀₁).τ₂ := by
  rw [unSnakeL₀X₂Iso, PreservesKernel.iso_hom]
  exact kernelComparison_comp_ι (normVertUN A' A A'' i j hij hexact hmono U) ShortComplex.π₂

-- maxHeartbeats override RETIRED (hygiene-heartbeats-27-1): builds at the 200000 default (measured).
-- The identity chains the two objectwise kernel presentations across the heavy
-- `normSnakeInputUN` structure.
/-- **The presented snake leg is the concrete `N_U(j)` restriction.**  Conjugating
`unSnakeSourceFromL₀` by the concrete kernel isos `unSnakeL₀X₂Iso`/`unSnakeSourceIsoKer`
and postcomposing with the kernel subtype, the presented leg is exactly
`N_U(j) = unNormImageMap` restricted to `ker(N_{G/U}(A))`.  Assembled from the
snake-lemma identity `v₀₁.comm₂₃` (`L₀.g ≫ v₀₁.τ₃ = v₀₁.τ₂ ≫ L₁.g`) and the four
kernel-presentation inclusion lemmas. -/
-- blueprint.tex cf:tate-les-lc(i) (`unSnakeSourceFromL₀` = restricted `N_U(j)`)
lemma unSnakeSourceFromL₀_conj_subtype :
    (unSnakeL₀X₂Iso A' A A'' i j hij hexact hmono U hsurj
        ≪≫ ModuleCat.kernelIsoKer (ModuleCat.ofHom (unLayerNorm A U))).inv
      ≫ (unSnakeSourceFromL₀ A' A A'' i j hij hexact hmono U hsurj
          ≫ (unSnakeSourceIsoKer A'' U).hom
          ≫ ModuleCat.ofHom (LinearMap.ker (unLayerNorm A'' U)).subtype)
    = ModuleCat.ofHom (LinearMap.ker (unLayerNorm A U)).subtype
        ≫ ModuleCat.ofHom (unNormImageMap A A'' j U) := by
  have hsub'' : (unSnakeSourceIsoKer A'' U).hom
        ≫ ModuleCat.ofHom (LinearMap.ker (unLayerNorm A'' U)).subtype
      = kernel.ι (ModuleCat.ofHom (unLayerNorm A'' U)) := by
    rw [unSnakeSourceIsoKer]
    exact ModuleCat.kernelIsoKer_hom_ker_subtype _
  have hX₂ := unSnakeL₀X₂Iso_hom_ι A' A A'' i j hij hexact hmono U hsurj
  have hL₁g : (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₁.g
      = ModuleCat.ofHom (unNormImageMap A A'' j U) := by
    change ((unSurjColumn A A'' j U).map
        (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat.{u} k))).g = _
    rw [ShortComplex.map_g, unSurjColumn_g]
    ext x
    exact unNormImageRepHom_hom_apply A A'' j U x
  -- LHS reduces, via the snake-lemma identity `v₀₁.comm₂₃`, to `v₀₁.τ₂ ≫ L₁.g`.
  have hLHS : unSnakeSourceFromL₀ A' A A'' i j hij hexact hmono U hsurj
        ≫ (unSnakeSourceIsoKer A'' U).hom
        ≫ ModuleCat.ofHom (LinearMap.ker (unLayerNorm A'' U)).subtype
      = ((normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).v₀₁).τ₂
          ≫ (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₁.g := by
    rw [unSnakeSourceFromL₀, Category.assoc, hsub'', unSnakeL₀X₃Iso_hom_ι]
    exact (((normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).v₀₁).comm₂₃).symm
  -- RHS reduces to the same via `kernelIsoKer_hom_ker_subtype` and `hX₂`.
  rw [Iso.inv_comp_eq, hLHS, hL₁g, Iso.trans_hom, Category.assoc,
    ← Category.assoc (ModuleCat.kernelIsoKer (ModuleCat.ofHom (unLayerNorm A U))).hom,
    ModuleCat.kernelIsoKer_hom_ker_subtype, ← Category.assoc, hX₂]

/-- **The augmentation submodule lies in the range of the presented snake leg.**
`Y(A'',U) = I_{G/U}·\UN_U(A'')` is exactly the image of `N_U(j)` restricted to
`ker(N_{G/U})`: every generator `(σ - 1)·m` of the augmentation is `N_U(j)` of the
(norm-killed) element `(σ - 1)·a`, where `a` is a `\UN`-preimage of `m` supplied by the
surjectivity hypothesis `hsurj`.  This is the concrete augmentation / `\UN`-surjectivity
content of `cf:tate-les-lc`(i). -/
-- blueprint.tex cf:tate-les-lc(i) (`Y = I_{G/U}\UN_U(A'') ⊆ N_U(j)(ker N)`)
theorem unSnakeAug_le_range_unSnakeSourceFromL₀ :
    unSnakeAug A'' U ≤
      LinearMap.range (unSnakeSourceFromL₀ A' A A'' i j hij hexact hmono U hsurj).hom := by
  intro z hz
  rw [mem_unSnakeAug_iff] at hz
  -- augmentation surjectivity: the class of `z` is `N_U(j)` of a norm-killed element `a`.
  obtain ⟨a, ha, haeq⟩ := Submodule.mem_map.1 (unSnakeAug_aug_surj A A'' j U hsurj hz)
  set aK : ↥(LinearMap.ker (unLayerNorm A U)) := ⟨a, ha⟩ with haK
  -- the categorical preimage in `L₀.X₂`.
  set w := (unSnakeL₀X₂Iso A' A A'' i j hij hexact hmono U hsurj
      ≪≫ ModuleCat.kernelIsoKer (ModuleCat.ofHom (unLayerNorm A U))).inv aK with hw
  refine ⟨w, ?_⟩
  apply (unSnakeSourceIsoKer A'' U).toLinearEquiv.injective
  apply Subtype.ext
  rw [← haeq]
  -- evaluate the conjugation identity at `aK`.
  have hconj := unSnakeSourceFromL₀_conj_subtype A' A A'' i j hij hexact hmono U hsurj
  have hval := congrArg (fun m : ModuleCat.of k ↥(LinearMap.ker (unLayerNorm A U))
      ⟶ ModuleCat.of k ↥(layerUniversalNorms A'' U) => m aK) hconj
  simp only [ModuleCat.hom_ofHom] at hval ⊢
  exact hval

/-- **δ kills `Y`.**  The composite of the augmentation inclusion `Y ↪ unSnakeSource A'' U`
(`(unSnakeAug A'' U).subtype`) with the terminal snake connecting map `unSnakeδ_U`
vanishes.  This is the descent hypothesis that lets `unSnakeδ_U` factor through the
cokernel/quotient epi `q_U` of `unSnakePresIso` to give `unSnakeδFactored_U`. -/
-- blueprint.tex cf:tate-les-lc(i) (`(Y ↪ X) ≫ δ_U = 0`, δ-kills-Y descent)
theorem unSnakeδ_U_comp_unSnakeAug_subtype :
    ModuleCat.ofHom (unSnakeAug A'' U).subtype
        ≫ unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  -- `y : ↥(unSnakeAug A'' U)`; its value lies in the range of `unSnakeSourceFromL₀`.
  obtain ⟨w, hw⟩ :=
    unSnakeAug_le_range_unSnakeSourceFromL₀ A' A A'' i j hij hexact hmono U hsurj y.2
  have hA := unSnakeSourceFromL₀_comp_unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj
  have := congrArg ModuleCat.Hom.hom hA
  rw [ModuleCat.hom_comp, ModuleCat.hom_zero] at this
  have hval := congrArg (fun f : _ →ₗ[k] _ => f w) this
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply] at hval
  -- `hw : (unSnakeSourceFromL₀ …).hom w = ↑y`; rewrite and finish.
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    ModuleCat.hom_zero, LinearMap.zero_apply]
  change (unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj).hom
      ((unSnakeAug A'' U).subtype y) = 0
  rw [Submodule.subtype_apply, ← hw]
  exact hval

/-- **The `j`-side source map on honest kernels of the terminal snake.**  The
restriction of `N_U(j) : \UN_U(A) → \UN_U(A'')` to the honest kernels of the norm
legs, i.e. `unSnakeSourceFromL₀` presented through the middle objectwise kernel iso
`unSnakeL₀X₂Iso`.  Its domain is `kernel N_{G/U}(A) = unSnakeSource A U` and its
codomain `unSnakeSource A'' U = kernel N_{G/U}(A'')`.  This is the honest-kernel model
of the degree-`(-1)` layer `j`-map, before descending through the augmentation
quotient `unSnakeQ` (see `unSnakeQ_comp_gmap`). -/
-- blueprint.tex cf:tate-les-lc(i) (`N_U(j)` restricted to `ker N_{G/U}`)
noncomputable def unSnakeSourceGMap :
    unSnakeSource A U ⟶ unSnakeSource A'' U :=
  (unSnakeL₀X₂Iso A' A A'' i j hij hexact hmono U hsurj).inv
    ≫ unSnakeSourceFromL₀ A' A A'' i j hij hexact hmono U hsurj


/-- **Snake exactness at `X(A'',U)`, honest-kernel form.**  The honest-kernel `j`-map
`unSnakeSourceGMap` is killed by the terminal connecting map `unSnakeδ_U`.  Immediate
from `unSnakeSourceFromL₀_comp_unSnakeδ_U` (the conjugated `SnakeInput.L₀_g_δ`) since
`unSnakeSourceGMap = unSnakeL₀X₂Iso.inv ≫ unSnakeSourceFromL₀`. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_U(j)|_{ker N} ≫ δ_U = 0`)
theorem unSnakeSourceGMap_comp_unSnakeδ_U :
    unSnakeSourceGMap A' A A'' i j hij hexact hmono U hsurj
        ≫ unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj = 0 := by
  rw [unSnakeSourceGMap, Category.assoc,
    unSnakeSourceFromL₀_comp_unSnakeδ_U, comp_zero]

end Descent

end CFT.ClassFormations
