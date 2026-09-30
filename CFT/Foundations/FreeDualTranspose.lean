/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.FreeTensorHomDualityNaturality

/-!
# Foundations: the `k`-linear dual is fully faithful on finite free modules

blueprint.tex `foundations:tate-def` (Def. 1.11), `foundations:restr-complete` (Lemma 1.19).

For a finite group `G` and finite types `β, γ`, every `G`-map between the `k`-linear
duals of the free permutation modules,

  `h : (free k G γ)^∨ ⟶ (free k G β)^∨`      (`^∨ = (kLinearDualFunctor k G).obj ∘ op`),

is the transpose of a **unique** `G`-map `ℓ : free k G β ⟶ free k G γ`
(`kLinearDualFunctor_map_freeDualTranspose`, `freeDualTranspose_kLinearDualFunctor_map`).
The inverse `ℓ = freeDualTranspose h` is the double-dual inverse
`e_{(i,g)} ↦ ∑_{(j,g')} h(e_{(j,g')}^*)(e_{(i,g)}) • e_{(j,g')}`, assembled from the
self-duality `Rep.freeDualIso` and the functoriality of `kLinearDualFunctor`, so no
equivariance proof is needed.

This is step (1) of the `p15-degree-one-anchor-1-4-1-4-1` route: the negative half of
the complete-standard comparison `g : cs_K → res cs_G` (whose components are
`Classical.choose`-opaque) is a chain map between `k`-linear duals of finite free
modules; `freeDualTranspose` turns each component into a `G`-map of the free modules
themselves, and `kLinearDualFunctor_map_freeDualTranspose` says its transpose is *exactly*
the given component -- which is what the duality-naturality square
`freeTensorHomDuality_naturality` (step (3a)) consumes.  Faithfulness
(`kLinearDualFunctor_map_op_injective`) transports the chain-map identities of `g` back
to the transposed maps.
-/

open CategoryTheory MonoidalClosed

universe u

namespace CFT.Foundations

open Rep

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]

section BasisLemmas

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι] [DecidableEq ι]
  (b : Module.Basis ι R M)

omit [Finite ι] in
/-- The dual-basis pairing `toDual` of a basis is symmetric. -/
lemma toDual_symm_apply (m n : M) : b.toDual m n = b.toDual n m := by
  have : b.toDual m = b.toDual.flip m := by
    refine b.ext fun j => ?_
    rw [Module.Basis.toDual_apply_left, LinearMap.flip_apply, Module.Basis.toDual_apply_right]
  rw [this, LinearMap.flip_apply]

/-- Evaluating the dual-basis functional `e_j^*` on `toDualEquiv.symm ψ` recovers `ψ(e_j)`. -/
lemma toDual_toDualEquiv_symm_apply (ψ : Module.Dual R M) (j : ι) :
    b.toDual (b j) (b.toDualEquiv.symm ψ) = ψ (b j) := by
  rw [toDual_symm_apply, ← Module.Basis.toDualEquiv_apply, LinearEquiv.apply_symm_apply]

end BasisLemmas

variable {β γ : Type u} [Finite β] [DecidableEq β] [Finite γ] [DecidableEq γ]

omit [Finite G] [DecidableEq G] in
/-- **The dual functor is internal-hom precomposition** — the definitional unfolding point of
`ihomPrecomp` at the `kLinearDualFunctor` spelling, so that the consumers below never have to
unfold the `def` (PORT_STANDARD.md rule 2/3, `rfl`-API). -/
lemma kLinearDualFunctor_map_op_eq_ihomPrecomp {X Y : Rep k G} (f : X ⟶ Y) :
    (kLinearDualFunctor k G).map f.op = ihomPrecomp f (Rep.trivial k G k) := rfl

omit [Finite G] [DecidableEq G] in
/-- **The transpose acts by precomposition**: `(f^∨) φ = φ ∘ f` on underlying `k`-linear maps.
The `ihomPrecomp`-free API lemma the proofs below use. -/
lemma kLinearDualFunctor_map_op_hom_apply {X Y : Rep k G} (f : X ⟶ Y) (φ : Y.V →ₗ[k] k) :
    ((kLinearDualFunctor k G).map f.op).hom.toLinearMap φ = φ ∘ₗ f.hom.toLinearMap := by
  rw [kLinearDualFunctor_map_op_eq_ihomPrecomp]
  exact ihomPrecomp_hom f (Rep.trivial k G k) φ

/-- **Double-dual inverse (transpose) of a `G`-map between duals of finite free modules.**
For `h : (free k G γ)^∨ ⟶ (free k G β)^∨`, the unique `G`-map
`ℓ : free k G β ⟶ free k G γ` with `ℓ^∨ = h`:

  `ℓ = θ_β ≫ (θ_β⁻¹)^∨ ≫ h^∨ ≫ (θ_γ)^∨ ≫ θ_γ⁻¹`   (`θ = Rep.freeDualIso`),

i.e. `X → X^∨ → X^∨∨ → Y^∨∨ → Y^∨ → Y`; on the standard basis
`e_{(i,g)} ↦ ∑_{(j,g')} h(e_{(j,g')}^*)(e_{(i,g)}) • e_{(j,g')}`. -/
noncomputable def freeDualTranspose
    (h : (kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G γ)) ⟶
      (kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G β))) :
    Rep.free k G β ⟶ Rep.free k G γ :=
  (freeDualIso β).hom
    ≫ (kLinearDualFunctor k G).map (freeDualIso β).inv.op
    ≫ (kLinearDualFunctor k G).map h.op
    ≫ (kLinearDualFunctor k G).map (freeDualIso γ).hom.op
    ≫ (freeDualIso γ).inv

/-- The underlying map of `freeDualTranspose h` on a basis vector `e_i`, before the final
`toDualEquiv.symm`: it is the functional `y ↦ h(y^*)(e_i)` (using the symmetry of the
self-duality). -/
lemma freeDualTranspose_hom_apply
    (h : (kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G γ)) ⟶
      (kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G β))) (i : β × G) :
    (freeDualTranspose h).hom (freeBasis (k := k) (G := G) β i)
      = (freeBasis (k := k) (G := G) γ).toDualEquiv.symm
          ((freeBasis (k := k) (G := G) β).toDual (freeBasis β i)
            ∘ₗ (freeDualIso β).inv.hom.toLinearMap
            ∘ₗ h.hom.toLinearMap
            ∘ₗ (freeDualIso γ).hom.hom.toLinearMap) := by
  rfl

/-- The dual-basis coordinate of `freeDualTranspose h e_i`:
`e_j^*(ℓ e_i) = h(e_j^*)(e_i)`. -/
lemma toDual_freeDualTranspose_hom_apply
    (h : (kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G γ)) ⟶
      (kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G β))) (i : β × G) (j : γ × G) :
    (freeBasis (k := k) (G := G) γ).toDual (freeBasis γ j)
        ((freeDualTranspose h).hom (freeBasis (k := k) (G := G) β i))
      = (show (β →₀ MonoidAlgebra k G) →ₗ[k] k from
            h.hom.toLinearMap ((freeBasis (k := k) (G := G) γ).toDual (freeBasis γ j)))
          (freeBasis β i) := by
  rw [freeDualTranspose_hom_apply, toDual_toDualEquiv_symm_apply]
  change (freeBasis (k := k) (G := G) β).toDual (freeBasis β i)
      ((freeDualIso β).inv.hom (h.hom ((freeDualIso γ).hom.hom (freeBasis γ j)))) = _
  rw [freeDualIso_hom_hom_apply]
  -- `rw` fails on both lemmas here (re-tested individually): the goal carries the `Rep.ihom`
  -- carrier spelling of `(free k G γ)^∨`, which `kabstract` does not match at `instances`
  -- transparency.
  erw [freeDualIso_inv_hom_apply, toDual_toDualEquiv_symm_apply]
  rfl

/-- **The transpose of `freeDualTranspose h` is `h`.**  The `k`-linear dual functor is
*full* on finite free modules: every `G`-map `(free k G γ)^∨ ⟶ (free k G β)^∨` is
`ℓ^∨ = (kLinearDualFunctor k G).map ℓ.op` for `ℓ = freeDualTranspose h`. -/
theorem kLinearDualFunctor_map_freeDualTranspose
    (h : (kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G γ)) ⟶
      (kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G β))) :
    (kLinearDualFunctor k G).map (freeDualTranspose h).op = h := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext
    ((freeBasis (k := k) (G := G) γ).dualBasis.ext fun j => ?_))
  rw [Module.Basis.dualBasis, Module.Basis.map_apply, Module.Basis.toDualEquiv_apply]
  change ((kLinearDualFunctor k G).map (freeDualTranspose h).op).hom.toLinearMap
      ((freeBasis (k := k) (G := G) γ).toDual (freeBasis γ j))
    = h.hom.toLinearMap ((freeBasis (k := k) (G := G) γ).toDual (freeBasis γ j))
  have e : ((kLinearDualFunctor k G).map (freeDualTranspose h).op).hom.toLinearMap
        ((freeBasis (k := k) (G := G) γ).toDual (freeBasis γ j))
      = (freeBasis (k := k) (G := G) γ).toDual (freeBasis γ j)
          ∘ₗ (freeDualTranspose h).hom.toLinearMap :=
    kLinearDualFunctor_map_op_hom_apply (freeDualTranspose h) _
  refine e.trans ?_
  refine (freeBasis (k := k) (G := G) β).ext fun i => ?_
  rw [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
    toDual_freeDualTranspose_hom_apply]

/-- **`freeDualTranspose` inverts the transpose.**  For `ℓ : free k G β ⟶ free k G γ`,
`freeDualTranspose ℓ^∨ = ℓ`. -/
theorem freeDualTranspose_kLinearDualFunctor_map (ℓ : Rep.free k G β ⟶ Rep.free k G γ) :
    freeDualTranspose ((kLinearDualFunctor k G).map ℓ.op) = ℓ := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext
    ((freeBasis (k := k) (G := G) β).ext fun i => ?_))
  rw [Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.toLinearMap_apply]
  refine (freeBasis (k := k) (G := G) γ).toDualEquiv.injective ?_
  refine (freeBasis (k := k) (G := G) γ).ext fun j => ?_
  rw [Module.Basis.toDualEquiv_apply, Module.Basis.toDualEquiv_apply,
    toDual_symm_apply _ _ (freeBasis γ j), toDual_freeDualTranspose_hom_apply]
  have e : ((kLinearDualFunctor k G).map ℓ.op).hom.toLinearMap
        ((freeBasis (k := k) (G := G) γ).toDual (freeBasis γ j))
      = (freeBasis (k := k) (G := G) γ).toDual (freeBasis γ j) ∘ₗ ℓ.hom.toLinearMap :=
    kLinearDualFunctor_map_op_hom_apply ℓ _
  rw [e, LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
    toDual_symm_apply]

omit [DecidableEq G] [DecidableEq β] [DecidableEq γ] in
/-- **The `k`-linear dual is faithful on finite free modules**:
`ℓ₁^∨ = ℓ₂^∨ → ℓ₁ = ℓ₂`. -/
theorem kLinearDualFunctor_map_op_injective :
    Function.Injective fun ℓ : Rep.free k G β ⟶ Rep.free k G γ =>
      (kLinearDualFunctor k G).map ℓ.op := by
  classical
  intro ℓ₁ ℓ₂ h
  rw [← freeDualTranspose_kLinearDualFunctor_map ℓ₁,
    ← freeDualTranspose_kLinearDualFunctor_map ℓ₂]
  exact congrArg freeDualTranspose h

/-- **The transpose as an equivalence**: `G`-maps `free k G β ⟶ free k G γ` correspond
bijectively to `G`-maps `(free k G γ)^∨ ⟶ (free k G β)^∨` of the `k`-linear duals. -/
noncomputable def freeDualHomEquiv :
    (Rep.free k G β ⟶ Rep.free k G γ) ≃
      ((kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G γ)) ⟶
        (kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G β))) where
  toFun ℓ := (kLinearDualFunctor k G).map ℓ.op
  invFun := freeDualTranspose
  left_inv := freeDualTranspose_kLinearDualFunctor_map
  right_inv := kLinearDualFunctor_map_freeDualTranspose

/-- Composition is preserved by the transpose (contravariantly). -/
theorem freeDualTranspose_comp {δ : Type u} [Finite δ] [DecidableEq δ]
    (h₁ : (kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G γ)) ⟶
      (kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G β)))
    (h₂ : (kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G δ)) ⟶
      (kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G γ))) :
    freeDualTranspose (h₂ ≫ h₁) = freeDualTranspose h₁ ≫ freeDualTranspose h₂ := by
  apply kLinearDualFunctor_map_op_injective
  simp only [kLinearDualFunctor_map_freeDualTranspose, op_comp, Functor.map_comp]

/-- The transpose of the identity is the identity. -/
theorem freeDualTranspose_id :
    freeDualTranspose (𝟙 ((kLinearDualFunctor k G).obj (Opposite.op (Rep.free k G β))))
      = 𝟙 (Rep.free k G β) := by
  apply kLinearDualFunctor_map_op_injective
  dsimp only
  rw [kLinearDualFunctor_map_freeDualTranspose, op_id, CategoryTheory.Functor.map_id]

omit [DecidableEq G] [DecidableEq β] [DecidableEq γ] in
/-- **Faithfulness transported along isomorphisms with free modules.**  If
`X ≅ free k G β` and `Y ≅ free k G γ`, then `ℓ ↦ ℓ^∨` is injective on `X ⟶ Y`.  This is
the form needed to prove chain-map identities for transposed maps between complexes whose
terms are only *isomorphic* to free modules (e.g. `res` of a bar complex, via
`resFreeIso`). -/
theorem kLinearDualFunctor_map_op_injective_of_iso {X Y : Rep k G}
    (eX : X ≅ Rep.free k G β) (eY : Y ≅ Rep.free k G γ) :
    Function.Injective fun ℓ : X ⟶ Y => (kLinearDualFunctor k G).map ℓ.op := by
  classical
  intro ℓ₁ ℓ₂ h
  have h' : (kLinearDualFunctor k G).map ℓ₁.op = (kLinearDualFunctor k G).map ℓ₂.op := h
  have key : (kLinearDualFunctor k G).map (eX.inv ≫ ℓ₁ ≫ eY.hom).op
      = (kLinearDualFunctor k G).map (eX.inv ≫ ℓ₂ ≫ eY.hom).op := by
    simp only [op_comp, Functor.map_comp, h']
  have := kLinearDualFunctor_map_op_injective key
  refine (cancel_epi eX.inv).1 ((cancel_mono eY.hom).1 ?_)
  rw [Category.assoc, Category.assoc]
  exact this

end CFT.Foundations

namespace Rep

variable {k G : Type u} [CommRing k] [Group G]

/-- **Restriction commutes with the `k`-linear dual on objects, definitionally:**
`res (X^∨) = (res X)^∨` for a subgroup `K ≤ G`.  (The contragredient action restricted to
`K` is the contragredient of the restricted action.) -/
theorem res_kLinearDualFunctor_obj (K : Subgroup G) (X : Rep k G) :
    (Rep.resFunctor K.subtype).obj ((kLinearDualFunctor k G).obj (Opposite.op X))
      = (kLinearDualFunctor k ↥K).obj (Opposite.op ((Rep.resFunctor K.subtype).obj X)) := rfl

/-- **Restriction commutes with the `k`-linear dual on morphisms, definitionally:**
`res (f^∨) = (res f)^∨`. -/
theorem res_kLinearDualFunctor_map (K : Subgroup G) {X Y : Rep k G} (f : X ⟶ Y) :
    (Rep.resFunctor K.subtype).map ((kLinearDualFunctor k G).map f.op)
      = (kLinearDualFunctor k ↥K).map ((Rep.resFunctor K.subtype).map f).op := rfl

end Rep

-- Port note (task port-foundations-p15-payload, PORT_STANDARD.md §3 rules 2-3): transparency
-- tag(s) for the transparent wrapper definition(s) named below.  Written as separate
-- `attribute` commands so the declaration signatures stay byte-identical to `port-source`
-- (rule 5, `sigdiff`).  Why each is a wrapper: see dashboard/definitions/<name>.json.
attribute [implicit_reducible] CFT.Foundations.freeDualTranspose
