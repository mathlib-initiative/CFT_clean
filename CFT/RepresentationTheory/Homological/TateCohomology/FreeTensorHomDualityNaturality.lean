/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.DualStandardComplexDifferential

public import Mathlib.RepresentationTheory.Coinvariants

/-!
# Foundations: finite free tensor–Hom self-duality, natural in the free module

blueprint.tex `foundations:tate-def` (Def. 1.11), `foundations:shapiro` (Prop. 1.13).

For a finite group `G` and a finite type `β`, the free permutation module
`Rep.free k G β = β →₀ k[G]` is self-dual (`Rep.freeDualIso`), and the
`⊗`-coinvariants `(C ⊗ free k G β)_G` are identified with the `G`-Hom out of the
`k`-linear dual `(free k G β)^∨ = Hom_k(free k G β, k)` into `C`
(`TateCohomology.freeTensorHomDuality`).  The point of this module is that this
identification is **natural in `G`-maps of free modules**
(`freeTensorHomDuality_naturality`): for any `h : free k G β ⟶ free k G γ`,

  `T_β ≫ Hom_G(h^∨, C) = (C ⊗ h)_G ≫ T_γ`,

where `h^∨ = (kLinearDualFunctor k G).map h.op` is the `k`-linear transpose.

This is the generic "duality-naturality square for an *arbitrary* `G`-map `h`"
(step (3a) of the `p15-degree-one-anchor-1-4-1-4-1` route): the comparison maps
between complete standard resolutions are `Classical.choose`-opaque, so the
Hom-side transport `Hom(g, C)` can only be matched against the tensor-side
transport `(C ⊗ ℓ)_G` through a statement valid for *every* `h`, never through a
formula for `g`.  It is stated over an arbitrary finite group (no subgroup, no
`Fintype.ofFinite` local instance) so that it can be consumed from the
`Fintype`-heavy intertwiner modules without the giant-object `whnf` walls
recorded in that task's ledger.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Finsupp

universe u

namespace Rep

variable {k G : Type u} [CommRing k] [Group G]

/-- The standard `k`-basis `e_{(i, g)} = single i (single g 1)` of the free module
`free k G β = β →₀ k[G]`, indexed by `β × G`. -/
noncomputable def freeBasis (β : Type u) :
    Module.Basis (β × G) k (β →₀ MonoidAlgebra k G) :=
  (Finsupp.basis fun _ : β => MonoidAlgebra.basis G k).reindex (Equiv.sigmaEquivProd β G)

@[simp]
lemma freeBasis_apply (β : Type u) (i : β × G) :
    freeBasis (k := k) (G := G) β i = Finsupp.single i.1 (MonoidAlgebra.single i.2 1) := by
  rw [freeBasis]
  simp [Module.Basis.reindex_apply, MonoidAlgebra.basis_apply]

/-- The `G`-action on `free k G β` permutes the standard basis:
`g • e_{(i, h)} = e_{(i, g h)}`. -/
lemma free_ρ_freeBasis (β : Type u) (g : G) (i : β × G) :
    (Rep.free k G β).ρ g (freeBasis (k := k) (G := G) β i)
      = freeBasis (k := k) (G := G) β (i.1, g * i.2) := by
  simp

/-- **Self-duality of a finite free module.**  For a finite group `G` and a finite
type `β`, the free module `free k G β = β →₀ k[G]` is isomorphic to its `k`-linear
(contragredient) dual `Hom_k(free k G β, k) = (ihom (free k G β)).obj (trivial k G k)`
via the dual-basis map `e_{(i,g)} ↦ e_{(i,g)}^*` (cf. `Rep.ofMulActionDualIso`). -/
noncomputable def freeDualIso (β : Type u) [Finite β] [Finite G] [DecidableEq β]
    [DecidableEq G] :
    Rep.free k G β ≅ (ihom (Rep.free k G β)).obj (Rep.trivial k G k) := by
  set b : Module.Basis (β × G) k (β →₀ MonoidAlgebra k G) := freeBasis β with hb_def
  have hb : ∀ (g : G) (i : β × G), (Representation.free k G β) g (b i) = b (i.1, g * i.2) :=
    fun g i => free_ρ_freeBasis β g i
  refine Rep.mkIso (Representation.Equiv.mk b.toDualEquiv (fun g => ?_))
  refine b.ext fun i => b.ext fun j => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    Module.Basis.toDualEquiv_apply, hb, Module.Basis.toDual_apply,
    Representation.linHom_apply, Representation.trivial_apply]
  obtain ⟨i₁, i₂⟩ := i
  obtain ⟨j₁, j₂⟩ := j
  simp only [Prod.mk.injEq]
  by_cases h₁ : i₁ = j₁
  · subst h₁
    by_cases h₂ : g * i₂ = j₂
    · subst h₂; simp
    · have : i₂ ≠ g⁻¹ * j₂ := fun h => h₂ (by rw [h, mul_inv_cancel_left])
      simp [h₂, this]
  · simp [h₁]

/-- The underlying map of `freeDualIso` is the dual-basis map of `freeBasis`. -/
@[simp]
lemma freeDualIso_hom_hom_apply (β : Type u) [Finite β] [Finite G] [DecidableEq β]
    [DecidableEq G] (v : β →₀ MonoidAlgebra k G) :
    (freeDualIso (k := k) (G := G) β).hom.hom v = (freeBasis (k := k) (G := G) β).toDual v := rfl

/-- The underlying map of `freeDualIso.inv` is the inverse dual-basis equivalence. -/
lemma freeDualIso_inv_hom_apply (β : Type u) [Finite β] [Finite G] [DecidableEq β]
    [DecidableEq G]
    (f : Module.Dual k (β →₀ MonoidAlgebra k G)) :
    (freeDualIso (k := k) (G := G) β).inv.hom f
      = (freeBasis (k := k) (G := G) β).toDualEquiv.symm f := rfl

end Rep

namespace TateCohomology

open Rep

variable {k G : Type u} [CommRing k] [Group G]

section Duality

variable [Finite G] [DecidableEq G] (C : Rep k G) (β : Type u) [Finite β] [DecidableEq β]

/-- **Finite free tensor–Hom self-duality (linear form).**  For a finite group `G` and a
finite type `β`, the `⊗`-coinvariants `(C ⊗ free k G β)_G` are `k`-linearly equivalent
to the `G`-Hom out of the `k`-linear dual `(free k G β)^∨ = Hom_k(free k G β, k)` into
`C`:

  `(C ⊗ free k G β)_G  ≃ₗ[k]  ((free k G β)^∨ ⟶ C)`,

`⟦c ⊗ e_{(i,g)}⟧ ↦ (e_{(i',g')}^* ↦ δ_{i i'} ρ(g') ρ(g⁻¹) c)`.  Assembled from Mathlib's
`Rep.coinvariantsTensorFreeLEquiv` (`⟦c ⊗ single i (single g r)⟧ ↦ single i (r • ρ(g⁻¹) c)`),
`Rep.freeLiftLEquiv` and the self-duality `Rep.freeDualIso`. -/
-- Transparent wrapper: a composite of four Mathlib `LinearEquiv`s, no data of its own; tagged
-- `implicit_reducible` below (dashboard/definitions.json).
noncomputable def freeTensorHomDualityEquiv :
    Representation.Coinvariants (C ⊗ Rep.free k G β).ρ ≃ₗ[k]
      ((ihom (Rep.free k G β)).obj (Rep.trivial k G k) ⟶ C) :=
  Rep.coinvariantsTensorFreeLEquiv C β ≪≫ₗ Finsupp.linearEquivFunOnFinite k C β ≪≫ₗ
    (Rep.freeLiftLEquiv k G β C).symm ≪≫ₗ Linear.homCongr k (freeDualIso β) (Iso.refl C)

/-- **Finite free tensor–Hom self-duality (`ModuleCat` iso form).**  The domain is the
value of the coinvariants-tensor functor `(coinvariantsTensor k G).obj C` on
`free k G β`, the codomain the value of `(linearYoneda k (Rep k G)).obj C` on the
`k`-linear dual `(free k G β)^∨`, so this iso composes directly with the functorial
images `((coinvariantsTensor k G).obj C).map h` and
`((linearYoneda k (Rep k G)).obj C).map ((kLinearDualFunctor k G).map h.op).op`. -/
-- Transparent wrapper: `LinearEquiv.toModuleIso` relabel of `freeTensorHomDualityEquiv`; tagged
-- `implicit_reducible` below (dashboard/definitions.json).
noncomputable def freeTensorHomDualityIso :
    ((coinvariantsTensor k G).obj C).obj (Rep.free k G β) ≅
      ((linearYoneda k (Rep k G)).obj C).obj
        (Opposite.op ((kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G β)))) :=
  (freeTensorHomDualityEquiv C β).toModuleIso

-- Both duality wrappers unfold at `.implicit` transparency: the consumers below compare the
-- `LinearEquiv`/`ModuleCat`-iso spellings of the same map, and no proof should have to unfold a
-- plain `def` to do that (PORT_STANDARD.md rule 2/3; dashboard/definitions.json).
attribute [implicit_reducible] freeTensorHomDualityEquiv freeTensorHomDualityIso

lemma freeTensorHomDualityIso_hom_apply (x : Representation.Coinvariants (C ⊗ Rep.free k G β).ρ) :
    (freeTensorHomDualityIso C β).hom x = freeTensorHomDualityEquiv C β x := rfl

/-- `IntertwiningMap.comp_apply` for a precomposition with `freeDualIso.inv`, stated at the
`Module.Dual k (β →₀ k[G])` spelling of the functional (the spelling the goals below carry), so
that it rewrites with plain `rw`; Mathlib's `comp_apply` is stated at the
`↥((ihom (free k G β)).obj (trivial k G k))` spelling, which differs from this one by unfolding
Mathlib's `Rep.ihom` (upstream). -/
lemma comp_freeDualIso_inv_hom_apply (f : Rep.free k G β ⟶ C)
    (ψ : Module.Dual k (β →₀ MonoidAlgebra k G)) :
    (f.hom.comp (freeDualIso (k := k) (G := G) β).inv.hom) ψ
      = f.hom ((freeDualIso (k := k) (G := G) β).inv.hom ψ) := rfl

omit [Finite G] [DecidableEq G] [Finite β] [DecidableEq β] in
/-- `IntertwiningMap.toLinearMap_apply` for a `G`-map out of the dual of a free module, stated at
the `Module.Dual k (β →₀ k[G])` spelling of the functional, so that it rewrites with plain `rw`
(Mathlib's lemma carries the functional at the `Rep.ihom` carrier). -/
lemma freeDual_hom_toLinearMap_apply (f : (ihom (Rep.free k G β)).obj (Rep.trivial k G k) ⟶ C)
    (ψ : Module.Dual k (β →₀ MonoidAlgebra k G)) :
    f.hom.toLinearMap ψ = f.hom ψ := rfl

/-- Value of the duality on a coinvariants generator, evaluated on a dual-basis functional:
`⟦c ⊗ single i (single g r)⟧ ↦ (e_{(i',g')}^* ↦ δ_{i i'} r • ρ(g') ρ(g⁻¹) c)`. -/
lemma freeTensorHomDualityEquiv_mk_tmul_single_apply_toDual
    (c : C) (i : β) (g : G) (r : k) (j : β × G) :
    (freeTensorHomDualityEquiv C β
        (Representation.Coinvariants.mk _ (c ⊗ₜ Finsupp.single i (MonoidAlgebra.single g r)))).hom
      ((freeBasis (k := k) (G := G) β).toDual (freeBasis β j))
      = if j.1 = i then r • C.ρ j.2 (C.ρ g⁻¹ c) else 0 := by
  simp only [freeTensorHomDualityEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply,
    Iso.refl_hom, Category.comp_id, Rep.hom_comp]
  rw [comp_freeDualIso_inv_hom_apply, freeDualIso_inv_hom_apply,
    ← Module.Basis.toDualEquiv_apply, LinearEquiv.symm_apply_apply, freeBasis_apply]
  simp [Rep.freeLiftLEquiv, Rep.homLinearEquiv, eq_comm]
  simp [Rep.homEquiv, Pi.single_apply]
  by_cases h : j.1 = i
  · subst h; simp
  · simp [h, Ne.symm h]

end Duality

section Naturality

variable [Finite G] [DecidableEq G] (C : Rep k G)

omit [Finite G] [DecidableEq G] in
/-- The coinvariants-tensor functor on a generator: `(C ⊗ h)_G ⟦c ⊗ v⟧ = ⟦c ⊗ h v⟧`. -/
lemma coinvariantsTensor_map_mk_tmul {X Y : Rep k G} (h : X ⟶ Y) (c : C) (v : X) :
    ((coinvariantsTensor k G).obj C).map h (Representation.Coinvariants.mk (C ⊗ X).ρ (c ⊗ₜ[k] v))
      = Representation.Coinvariants.mk (C ⊗ Y).ρ (c ⊗ₜ[k] h.hom v) := rfl

omit [Finite G] [DecidableEq G] in
/-- **The transpose acts by precomposition**, with the functional `φ` kept at the carrier of
`(kLinearDualFunctor k G).obj (op Y)` (the type `LinearMap.ext` introduces it at), so that it
rewrites with plain `rw`; `(φ : Y.V →ₗ[k] k)` reads it through Mathlib's `Rep.ihom` (upstream).
(`FreeDualTranspose.kLinearDualFunctor_map_op_hom_apply` is the `Y.V →ₗ[k] k`-typed twin.) -/
lemma kLinearDualFunctor_map_op_hom_toLinearMap_apply {X Y : Rep k G} (f : X ⟶ Y)
    (φ : (kLinearDualFunctor k G).obj (Opposite.op Y)) :
    ((kLinearDualFunctor k G).map f.op).hom.toLinearMap φ
      = (φ : Y.V →ₗ[k] k) ∘ₗ f.hom.toLinearMap :=
  ihomPrecomp_hom f (Rep.trivial k G k) φ

/-- The `k`-linear transpose `h ↦ h^∨ = (kLinearDualFunctor k G).map h.op`, bundled as a
`k`-linear map (the dual functor is `k`-linear on Hom-modules). -/
noncomputable def kLinearDualMapLinear (X Y : Rep k G) :
    (X ⟶ Y) →ₗ[k] ((kLinearDualFunctor k G).obj (Opposite.op Y) ⟶
      (kLinearDualFunctor k G).obj (Opposite.op X)) where
  toFun h := (kLinearDualFunctor k G).map h.op
  map_add' h₁ h₂ := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun φ => ?_))
    rw [Rep.add_hom, Representation.IntertwiningMap.add_toLinearMap, LinearMap.add_apply,
      kLinearDualFunctor_map_op_hom_toLinearMap_apply,
      kLinearDualFunctor_map_op_hom_toLinearMap_apply,
      kLinearDualFunctor_map_op_hom_toLinearMap_apply, Rep.add_hom,
      Representation.IntertwiningMap.add_toLinearMap]
    -- The functional `φ` lives in the `Rep.ihom` carrier and is composed as a `Y.V →ₗ[k] k`; the
    -- two agree only by unfolding Mathlib's `Rep.ihom` (upstream seam, dashboard/annotations.json).
    exact LinearMap.comp_add _ _ _
  map_smul' r h := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun φ => ?_))
    rw [Rep.smul_hom, Representation.IntertwiningMap.toLinearMap_smul, LinearMap.smul_apply,
      kLinearDualFunctor_map_op_hom_toLinearMap_apply,
      kLinearDualFunctor_map_op_hom_toLinearMap_apply, Rep.smul_hom,
      Representation.IntertwiningMap.toLinearMap_smul, RingHom.id_apply]
    -- Same `Rep.ihom` carrier crossing as in `map_add'` (upstream seam).
    exact LinearMap.comp_smul _ _ _

-- Transparent wrapper: bundles `h ↦ (kLinearDualFunctor k G).map h.op` as a `LinearMap`
-- (the two fields are linearity proofs); tagged `implicit_reducible` like
-- `coinvariantsTensorMapEval` below (see the ledger verdict for `kLinearDualMapLinear`).
attribute [implicit_reducible] kLinearDualMapLinear

variable {β γ : Type u} [Finite β] [DecidableEq β] [Finite γ] [DecidableEq γ]

/-- Evaluation `h ↦ (C ⊗ h)_G x` at a fixed `x`, bundled as a `k`-linear map in `h`. -/
-- Transparent wrapper: bundles `h ↦ ((coinvariantsTensor k G).obj C).map h x` as a `LinearMap`;
-- tagged `implicit_reducible` below (dashboard/definitions.json).
noncomputable def coinvariantsTensorMapEval (X Y : Rep k G)
    (x : ((coinvariantsTensor k G).obj C).obj X) :
    (X ⟶ Y) →ₗ[k] ((coinvariantsTensor k G).obj C).obj Y where
  toFun h := ((coinvariantsTensor k G).obj C).map h x
  map_add' h₁ h₂ := by rw [Functor.map_add]; rfl
  map_smul' r h := by rw [Functor.map_smul]; rfl

attribute [implicit_reducible] coinvariantsTensorMapEval

omit [Finite G] [DecidableEq G] [Finite β] [Finite γ] [DecidableEq γ] in
/-- The elementary `G`-map `e_{(i',1)} ↦ e_{(j,g')}` (zero on the other generators) on a
standard basis vector: `e_{(i'',g'')} r ↦ δ_{i'' i'} e_{(j, g'' g')} r`. -/
lemma freeLiftLEquiv_symm_single_apply (i' : β) (j : γ) (g' : G) (i'' : β) (g'' : G) (r : k) :
    ((Rep.freeLiftLEquiv k G β (Rep.free k G γ)).symm
        (Pi.single i' (Finsupp.single j (MonoidAlgebra.single g' (1 : k))))).hom
      (Finsupp.single i'' (MonoidAlgebra.single g'' r))
      = if i'' = i' then Finsupp.single j (MonoidAlgebra.single (g'' * g') r) else 0 := by
  simp only [Rep.freeLiftLEquiv, Rep.homLinearEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply]
  simp [Rep.homEquiv, Pi.single_apply]
  split_ifs <;> simp [MonoidAlgebra.smul_single]

omit [Finite G] in
/-- Dual-basis functionals on standard basis vectors: `e_{(a,u)}^*(e_{(b,v)}) = δ`. -/
lemma toDual_freeBasis_single (α : Type u) [Finite α] [DecidableEq α] (a b : α) (u v : G) :
    (freeBasis (k := k) (G := G) α).toDual (Finsupp.single a (MonoidAlgebra.single u 1))
        (Finsupp.single b (MonoidAlgebra.single v 1))
      = if a = b ∧ u = v then 1 else 0 := by
  rw [← freeBasis_apply (k := k) (G := G) α (a, u), ← freeBasis_apply (k := k) (G := G) α (b, v),
    Module.Basis.toDual_apply]
  simp only [Prod.mk.injEq]

omit [Finite G] in
/-- Transpose of the elementary map `e_{(i',1)} ↦ e_{(j,g')}` on a dual-basis functional:
`e_{(j',u)}^* ∘ h = δ_{j' j} e_{(i', u g'⁻¹)}^*`. -/
lemma toDual_comp_freeLiftLEquiv_symm_single (i' : β) (j : γ) (g' : G) (j' : γ) (u : G) :
    (freeBasis (k := k) (G := G) γ).toDual (freeBasis γ (j', u)) ∘ₗ
        ((Rep.freeLiftLEquiv k G β (Rep.free k G γ)).symm
          (Pi.single i' (Finsupp.single j (MonoidAlgebra.single g' (1 : k))))).hom.toLinearMap
      = if j' = j then (freeBasis (k := k) (G := G) β).toDual (freeBasis β (i', u * g'⁻¹))
        else 0 := by
  refine (freeBasis (k := k) (G := G) β).ext fun ⟨i'', g''⟩ => ?_
  rw [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply, freeBasis_apply,
    freeBasis_apply, freeLiftLEquiv_symm_single_apply]
  dsimp only
  by_cases hi : i'' = i'
  · subst hi
    simp only [ite_true, toDual_freeBasis_single]
    by_cases hj : j' = j
    · subst hj
      simp only [ite_true, true_and]
      by_cases hg : g'' = u * g'⁻¹
      · subst hg; simp [toDual_freeBasis_single]
      · have : u ≠ g'' * g' := fun h => hg (by rw [h, mul_inv_cancel_right])
        simp [this, Ne.symm hg, toDual_freeBasis_single]
    · simp [hj]
  · rw [ite_eq_right hi, map_zero]
    split_ifs
    · rw [freeBasis_apply, toDual_freeBasis_single, ite_eq_right (fun h => hi h.1.symm)]
    · rfl

/-- **Naturality of the finite free tensor–Hom duality in the free module.**  For any
`G`-map `h : free k G β ⟶ free k G γ`, the duality isos intertwine the tensor-side
transport `(C ⊗ h)_G` with the Hom-side transport `Hom_G(h^∨, C)` along the `k`-linear
transpose `h^∨ = (kLinearDualFunctor k G).map h.op`:

  `T_β ≫ Hom_G(h^∨, C) = (C ⊗ h)_G ≫ T_γ`.

Proved for an *arbitrary* `h` (no formula): both sides are `k`-linear in `h`, so it
suffices to check the elementary maps `e_{(i',1)} ↦ e_{(j,g')}`, where both sides are
computed on generators. -/
-- Long proof (73 lines), the three questions (PORT_STANDARD.md rule 7):
-- * Is the length necessary?  Mostly yes: the statement quantifies over an *arbitrary* `h`, for
--   which no formula exists (the comparison maps that consume it are `Classical.choose`-opaque),
--   so the proof must (i) reduce to coinvariants generators `⟦c ⊗ e_{(i,g)}⟧`, (ii) reduce to the
--   elementary maps `e_{(i',1)} ↦ e_{(j,g')}` through the two `k`-linear-in-`h` bundles `ΦL`/`ΦR`,
--   (iii) compute both sides on a dual basis vector with the `i = i'` / `j' = j` case split.
-- * A general lemma to extract, or a wrong construction?  The three genuinely reusable steps are
--   already separate lemmas above (`freeTensorHomDualityEquiv_mk_tmul_single_apply_toDual`,
--   `toDual_comp_freeLiftLEquiv_symm_single`, `freeLiftLEquiv_symm_single_apply`, plus
--   `coinvariantsTensor_map_mk_tmul`); what is left is the `ΦL`/`ΦR` scaffold, whose statement is
--   longer than its single use, and the four-way case computation.  No construction is at fault:
--   after tagging `freeTensorHomDualityEquiv/Iso` and `coinvariantsTensorMapEval`
--   `@[implicit_reducible]` the proof no longer leans on unfolding any of our definitions.
-- * Suboptimal or circular?  Not circular — the extracted lemmas are proved from the definitions,
--   never from this theorem.  The only cheaper strategy would be a closed formula for `h`, which
--   is exactly what this lemma exists to avoid needing.
theorem freeTensorHomDuality_naturality (h : Rep.free k G β ⟶ Rep.free k G γ) :
    (freeTensorHomDualityIso C β).hom ≫
        ((linearYoneda k (Rep k G)).obj C).map ((kLinearDualFunctor k G).map h.op).op
      = ((coinvariantsTensor k G).obj C).map h ≫ (freeTensorHomDualityIso C γ).hom := by
  refine coinvariantsTensor_hom_ext ?_
  refine LinearMap.ext fun c => Finsupp.lhom_ext' fun i => MonoidAlgebra.lhom_ext' fun g =>
    LinearMap.ext_ring ?_
  simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    MonoidAlgebra.lsingle_apply, freeTensorHomDualityIso, LinearEquiv.toModuleIso_hom,
    linearYoneda_obj_map, Quiver.Hom.unop_op]
  -- Both sides are `k`-linear in `h`; compare them as linear maps in `h` and reduce to the
  -- elementary maps `e_{(i',1)} ↦ e_{(j,g')}`.
  set x := Representation.Coinvariants.mk (C ⊗ Rep.free k G β).ρ
    (c ⊗ₜ[k] Finsupp.single i (MonoidAlgebra.single g (1 : k))) with hx
  let ΦL : (β → Rep.free k G γ) →ₗ[k]
      ((kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G γ)) ⟶ C) :=
    Linear.rightComp k _ (freeTensorHomDualityEquiv C β x) ∘ₗ
      kLinearDualMapLinear (Rep.free k G β) (Rep.free k G γ) ∘ₗ
      (Rep.freeLiftLEquiv k G β (Rep.free k G γ)).symm.toLinearMap
  let ΦR : (β → Rep.free k G γ) →ₗ[k]
      ((kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G γ)) ⟶ C) :=
    (freeTensorHomDualityEquiv C γ).toLinearMap ∘ₗ
      coinvariantsTensorMapEval C (Rep.free k G β) (Rep.free k G γ) x ∘ₗ
      (Rep.freeLiftLEquiv k G β (Rep.free k G γ)).symm.toLinearMap
  have key : ΦL = ΦR := by
    refine LinearMap.pi_ext' fun i' => Finsupp.lhom_ext' fun j => MonoidAlgebra.lhom_ext' fun g' =>
      LinearMap.ext_ring ?_
    change (kLinearDualFunctor k G).map ((Rep.freeLiftLEquiv k G β (Rep.free k G γ)).symm
          (Pi.single i' (Finsupp.single j (MonoidAlgebra.single g' (1 : k))))).op ≫
        freeTensorHomDualityEquiv C β x
      = freeTensorHomDualityEquiv C γ (((coinvariantsTensor k G).obj C).map
          ((Rep.freeLiftLEquiv k G β (Rep.free k G γ)).symm
            (Pi.single i' (Finsupp.single j (MonoidAlgebra.single g' (1 : k))))) x)
    set h₀ := (Rep.freeLiftLEquiv k G β (Rep.free k G γ)).symm
      (Pi.single i' (Finsupp.single j (MonoidAlgebra.single g' (1 : k)))) with hh₀
    refine Rep.hom_ext (Representation.IntertwiningMap.ext
      ((freeBasis (k := k) (G := G) γ).dualBasis.ext fun j' => ?_))
    rw [Module.Basis.dualBasis, Module.Basis.map_apply, Module.Basis.toDualEquiv_apply]
    change (freeTensorHomDualityEquiv C β x).hom.toLinearMap
        (((kLinearDualFunctor k G).map h₀.op).hom.toLinearMap
          ((freeBasis (k := k) (G := G) γ).toDual (freeBasis γ j')))
      = (freeTensorHomDualityEquiv C γ (((coinvariantsTensor k G).obj C).map h₀ x)).hom.toLinearMap
          ((freeBasis (k := k) (G := G) γ).toDual (freeBasis γ j'))
    have e : ((kLinearDualFunctor k G).map h₀.op).hom.toLinearMap
          ((freeBasis (k := k) (G := G) γ).toDual (freeBasis γ j'))
        = (freeBasis (k := k) (G := G) γ).toDual (freeBasis γ j') ∘ₗ h₀.hom.toLinearMap :=
      ihomPrecomp_hom h₀ (Rep.trivial k G k) _
    rw [e]
    obtain ⟨j', u⟩ := j'
    rw [toDual_comp_freeLiftLEquiv_symm_single, hx, coinvariantsTensor_map_mk_tmul, hh₀,
      freeLiftLEquiv_symm_single_apply]
    rw [freeDual_hom_toLinearMap_apply, freeDual_hom_toLinearMap_apply]
    by_cases hij : i = i'
    · subst hij
      rw [ite_eq_left rfl, freeTensorHomDualityEquiv_mk_tmul_single_apply_toDual]
      by_cases hj : j' = j
      · subst hj
        rw [ite_eq_left rfl, freeTensorHomDualityEquiv_mk_tmul_single_apply_toDual]
        simp [mul_inv_rev, map_mul]
      · simp only [hj, ite_false]
        exact map_zero (freeTensorHomDualityEquiv C β _).hom.toLinearMap
    · rw [ite_eq_right hij]
      simp only [TensorProduct.tmul_zero, map_zero]
      split_ifs with hj
      · rw [freeTensorHomDualityEquiv_mk_tmul_single_apply_toDual, ite_eq_right (Ne.symm hij)]
        rfl
      · exact map_zero (freeTensorHomDualityEquiv C β _).hom.toLinearMap
  have := LinearMap.congr_fun key (Rep.freeLiftLEquiv k G β (Rep.free k G γ) h)
  have this' : (kLinearDualFunctor k G).map ((Rep.freeLiftLEquiv k G β (Rep.free k G γ)).symm
          (Rep.freeLiftLEquiv k G β (Rep.free k G γ) h)).op ≫ freeTensorHomDualityEquiv C β x
      = freeTensorHomDualityEquiv C γ (((coinvariantsTensor k G).obj C).map
          ((Rep.freeLiftLEquiv k G β (Rep.free k G γ)).symm
            (Rep.freeLiftLEquiv k G β (Rep.free k G γ) h)) x) := this
  rw [LinearEquiv.symm_apply_apply] at this'
  exact this'

end Naturality

end TateCohomology
