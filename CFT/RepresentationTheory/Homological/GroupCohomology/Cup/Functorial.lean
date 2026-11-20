/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Cohomology

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.ChangeOfGroup

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Tate

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.GradedCommShift

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.Corestriction

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat

public import CFT.RepresentationTheory.Homological.TateCohomology.CorestrictionDimensionShift


/-!
# Functoriality of the cup product (`cup:functorial`, `cup:res-cor-inf`)

This module scaffolds the two functoriality propositions of Part 2 of the CFT
blueprint, phrased **elementwise** against the cohomology-level cup product
`groupCohomology.cupH` (and its pairing-composed variant `groupCohomology.cupHPairing`) and the
change-of-group maps of `TateCohomology` (`res`, `inf`, `conj`, `cor`). Proofs
are deferred; nothing new is *defined* here.

## Main statements

* `groupCohomology.cupH_naturality` / `groupCohomology.cupHPairing_naturality` — blueprint
  `\label{cup:functorial}` (Naturality in the module arguments): `∪` is natural in
  both module arguments, both in the plain `A ⊗ B` form and in the general
  pairing-compatible form. (`sorry -- proof: cup-9`)

* `groupCohomology.cupH_conj` / `cupH_res` — blueprint `\label{cup:res-cor-inf}` (i),(iii):
  the change-of-group maps `σ_*`, `res` are ring maps for `∪` in the ordinary range
  `p, q ≥ 0` (proved, via the change-of-group naturality `cupH_map`).

* `groupCohomology.cupH_cor_proj` — blueprint `\label{cup:res-cor-inf}`(iv): the projection
  formula `cor(α ∪ res β) = (cor α) ∪ β` in the ordinary range `p, q ≥ 0`.
  (`sorry -- proof: cup-10-1`)

* `groupCohomology.invMul` / `groupCohomology.cupH_inf` — blueprint `\label{cup:res-cor-inf}`(ii):
  the canonical invariants-multiplication pairing `μ : Aᴴ ⊗ Bᴴ ⟶ (A ⊗ B)ᴴ` and the
  inflation ring-map rule `inf(α ∪_μ β) = (inf α) ∪ (inf β)` in the ordinary range
  `p, q ≥ 0` (proved, via `cupH_map` and functoriality of `groupCohomology.map`).

## Notes on the coefficient identifications

For a group homomorphism `φ : H →* G` the restriction functor is *strict*
monoidal on the underlying modules: `Rep.res φ (A ⊗ B) = (Rep.res φ A) ⊗
(Rep.res φ B)` holds definitionally (both are `Rep.of` of the tensor
representation composed with `φ`). This is what lets the conjugation (i),
restriction (iii) and projection-formula (iv) squares be stated directly, with
the cup over the subgroup landing in the same object that the change-of-group map
consumes.

Inflation (ii) is genuinely different: `(A ⊗ B)^H ≠ A^H ⊗ B^H` in general, so the
cup over `G/H` (which lands in `A^H ⊗ B^H` coefficients) must be transported to
`(A ⊗ B)^H` along the canonical *invariants-multiplication* pairing
`μ : A^H ⊗ B^H ⟶ (A ⊗ B)^H` before applying inflation. We therefore phrase (ii)
in the pairing-composed form `cupHPairing`, taking `μ` as a hypothesis pinned
down by its defining property (compatibility with the invariants inclusions).
The obstruction discussed in the blueprint remark is only in *Tate* degree `0`,
not ordinary `H⁰`, so the ordinary statement holds for all `p, q ≥ 0`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct
open scoped groupCohomology

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

-- p15-finite-refactor-2 (acceptance-sweep justification): the `[Fintype (G / H)]`
-- binders on the corestriction theorems below are the *coset-index* finiteness axis
-- (open/finite-index subgroup `H` of `G`), NOT the `[Fintype G]` finite-group axis that
-- the Finite refactor generalizes to `[Finite G]`. Here `G` carries no finiteness at all
-- (it may be profinite, where `[Finite G]` is false while `G / H` is still finite for
-- open `H`), and these binders are consumed as data at the signature boundary of the
-- upstream corestriction API (`TateCohomology.cor`, `corNorm`, `corCochain`,
-- `TateCohomology.res`) which -- like the whole library (Foundations/ClassFormations/
-- ProfiniteCohomology) -- carries `[Fintype (G / H)]`. They are therefore out of scope
-- for the `[Fintype G]` -> `[Finite G]` refactor and are retained deliberately; do not
-- generalize them here.

/-! ## Cochain-level naturality helpers (for `cup:functorial`) -/

open groupCohomology _root_.groupCohomology.inhomogeneousCochains

/-- **Cochain-level naturality of the cup product.** For `G`-module maps
`f : A ⟶ A'`, `g : B ⟶ B'` the cochain-level cup `cupCochain` commutes with the
induced (post-composition) maps: `(f ⊗ g) ∘ (a ∪ b) = (f ∘ a) ∪ (g ∘ b)`. The
only non-formal input is `g`-equivariance (`Rep.hom_comm_apply`), used to move
`g.hom` past the prefix action `B.ρ (σ₁⋯σ_p)`. -/
theorem cupCochain_naturality (A A' B B' : Rep k G) (f : A ⟶ A') (g : B ⟶ B')
    (p q : ℕ) (a : (Fin p → G) → A) (b : (Fin q → G) → B) :
    (fun t => (MonoidalCategory.tensorHom f g).hom (cupCochain A B p q a b t))
      = cupCochain A' B' p q (fun t => f.hom (a t)) (fun t => g.hom (b t)) := by
  funext t
  rw [cupCochain_apply, cupCochain_apply, Rep.hom_tensorHom,
    Representation.IntertwiningMap.tensor_apply, Rep.hom_comm_apply]

/-- The underlying cochain of an induced cocycle map: `cocyclesMap (id) φ` post-
composes the cocycle representative with `φ.hom`. Proved from the naturality
square `cyclesMap ≫ iCycles = iCycles ≫ cochainsMap.f`. -/
theorem iCocycles_cocyclesMap (A B : Rep k G) (φ : A ⟶ B) (n : ℕ)
    (c : groupCohomology.cocycles A n) :
    groupCohomology.iCocycles B n (cocyclesMap (MonoidHom.id G) φ n c)
      = (fun t => φ.hom (groupCohomology.iCocycles A n c t)) := by
  have hmi := HomologicalComplex.cyclesMap_i (cochainsMap (MonoidHom.id G) (A := A) (B := B) φ) n
  have happ := ConcreteCategory.congr_hom hmi c
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at happ
  rw [happ]
  change ((cochainsMap (MonoidHom.id G) (A := A) (B := B) φ).f n).hom _ = _
  rw [cochainsMap_id_f_hom_eq_compLeft]; rfl

/-- A representation morphism carries cocycles to cocycles at the cochain level:
if `x` is an inhomogeneous `n`-cocycle then so is `φ ∘ x`. -/
theorem hom_comp_cocycle (A B : Rep k G) (φ : A ⟶ B) (n : ℕ) (x : (Fin n → G) → A)
    (hx : (inhomogeneousCochains.d A n).hom x = 0) :
    (inhomogeneousCochains.d B n).hom (fun t => φ.hom (x t)) = 0 := by
  have hstep : (inhomogeneousCochains.d B n).hom (fun t => φ.hom (x t))
      = fun g => φ.hom ((inhomogeneousCochains.d A n).hom x g) := by
    funext g
    simp only [inhomogeneousCochains.d_hom_apply, map_add, map_sum, map_smul,
      Rep.hom_comm_apply]
  rw [hstep]
  funext g
  rw [hx, Pi.zero_apply, Pi.zero_apply, map_zero]

/-- The induced cocycle map computed on an explicit cocycle representative:
`cocyclesMap (id) φ` sends the class of `x` to the class of the post-composed
cochain `φ ∘ x`. -/
theorem cocyclesMap_cocyclesMk (A B : Rep k G) (φ : A ⟶ B) (n : ℕ)
    (x : (Fin n → G) → A) (hx : (inhomogeneousCochains.d A n).hom x = 0)
    (hφ : (inhomogeneousCochains.d B n).hom (fun t => φ.hom (x t)) = 0) :
    cocyclesMap (MonoidHom.id G) φ n (cocyclesMk x hx)
      = cocyclesMk (fun t => φ.hom (x t)) hφ := by
  refine (ModuleCat.mono_iff_injective (groupCohomology.iCocycles B n)).1 inferInstance ?_
  rw [iCocycles_cocyclesMap, iCocycles_mk, iCocycles_mk]

/-! ## Naturality in the module arguments (`cup:functorial`) -/

-- blueprint.tex cup:functorial (Prop.: naturality of `∪` in both module arguments)
/-- **Naturality of the cup product in the module arguments** (blueprint
`cup:functorial`, plain tensor form). For `G`-module maps `f : A ⟶ A'` and
`g : B ⟶ B'`, the induced maps `f_* = groupCohomology.map (id G) f`,
`g_*`, `(f ⊗ g)_*` (blueprint `foundations:Hn`) commute with `∪`:
`(f ⊗ g)_*(α ∪ β) = (f_* α) ∪ (g_* β)`. -/
theorem cupH_naturality (A A' B B' : Rep k G) (f : A ⟶ A') (g : B ⟶ B') (p q : ℕ)
    (α : groupCohomology A p) (β : groupCohomology B q) :
    (groupCohomology.map (MonoidHom.id G) (MonoidalCategory.tensorHom f g) (p + q)).hom
        (cupH A B p q α β)
      = cupH A' B' p q ((groupCohomology.map (MonoidHom.id G) f p).hom α)
          ((groupCohomology.map (MonoidHom.id G) g q).hom β) := by
  induction α using groupCohomology_induction_on_cocyclesMk with
  | h a ha =>
  induction β using groupCohomology_induction_on_cocyclesMk with
  | h b hb =>
  have hfa := hom_comp_cocycle A A' f p a ha
  have hgb := hom_comp_cocycle B B' g q b hb
  have hLcoc := hom_comp_cocycle (A ⊗ B) (A' ⊗ B') (MonoidalCategory.tensorHom f g) (p + q)
    (cupCochain A B p q a b) (cupCochain_cocycle A B p q a b ha hb)
  rw [cupH_π_π]
  -- The `A ⊗ B` instance of `π_map_apply` needs its coefficients named: elaborated from
  -- `f ⊗ₘ g` alone, its source is spelled as the raw `tensorObj` projection.
  rw [groupCohomology.π_map_apply, groupCohomology.π_map_apply,
    groupCohomology.π_map_apply (A := A ⊗ B) (B := A' ⊗ B') (MonoidHom.id G)
      (MonoidalCategory.tensorHom f g)]
  rw [cocyclesMap_cocyclesMk (A ⊗ B) (A' ⊗ B') (MonoidalCategory.tensorHom f g) (p + q)
      (cupCochain A B p q a b) (cupCochain_cocycle A B p q a b ha hb) hLcoc,
    cocyclesMap_cocyclesMk A A' f p a ha hfa,
    cocyclesMap_cocyclesMk B B' g q b hb hgb, cupH_π_π]
  congr 1
  refine (ModuleCat.mono_iff_injective (groupCohomology.iCocycles (A' ⊗ B') (p + q))).1
    inferInstance ?_
  rw [iCocycles_mk, iCocycles_mk, cupCochain_naturality]

-- blueprint.tex cup:functorial (Prop.: generalized pairing-compatible form)
/-- **Naturality of the cup product, general pairing form** (blueprint
`cup:functorial`, second square). Given pairings `φ : A ⊗ B ⟶ C`,
`φ' : A' ⊗ B' ⟶ C'` and module maps `f : A ⟶ A'`, `g : B ⟶ B'`, `h : C ⟶ C'`
compatible with the pairings (`hcompat : (f ⊗ g) ≫ φ' = φ ≫ h`, i.e.
`h(a · b) = f(a) · g(b)`), the induced maps commute with the paired cup:
`h_*(α ∪_φ β) = (f_* α) ∪_{φ'} (g_* β)`. This realises the blueprint remark that
`∪` is a natural transformation of bifunctors `Hᵖ(G,-) × Hᵍ(G,-) ⇒
H^{p+q}(G, -⊗-)`. -/
theorem cupHPairing_naturality (A A' B B' C C' : Rep k G)
    (φ : A ⊗ B ⟶ C) (φ' : A' ⊗ B' ⟶ C') (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')
    (hcompat : MonoidalCategory.tensorHom f g ≫ φ' = φ ≫ h) (p q : ℕ)
    (α : groupCohomology A p) (β : groupCohomology B q) :
    (groupCohomology.map (MonoidHom.id G) h (p + q)).hom (cupHPairing A B C φ p q α β)
      = cupHPairing A' B' C' φ' p q ((groupCohomology.map (MonoidHom.id G) f p).hom α)
          ((groupCohomology.map (MonoidHom.id G) g q).hom β) := by
  -- The pairing form reduces to the plain form: `cupHPairing` is `cupH`
  -- post-composed with `φ`/`φ'`, and the pairing-compatibility `hcompat`
  -- transports the induced map `h_*` across the two pairings.
  rw [cupHPairing_apply, cupHPairing_apply, ← cupH_naturality,
    ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    ← groupCohomology.map_id_comp, ← groupCohomology.map_id_comp, hcompat]

/-! ## Compatibility with change of group (`cup:res-cor-inf`) -/

open TateCohomology

/-- The underlying linear map of `cupCoeff` of two identities is the identity. -/
theorem cupCoeff_id_hom_toLinearMap {H : Type u} [Group H] (φ : H →* G) (A B : Rep k G) :
    (cupCoeff φ A B (Rep.res φ A) (Rep.res φ B) (𝟙 _) (𝟙 _)).hom.toLinearMap
      = LinearMap.id := by
  rw [cupCoeff_hom_toLinearMap, Rep.hom_id, Rep.hom_id,
    Representation.IntertwiningMap.toLinearMap_id, Representation.IntertwiningMap.toLinearMap_id]
  exact TensorProduct.map_id

/-- `cupCoeff` of two identities is the identity of `Rep.res φ (A ⊗ B)` (restriction is
strict monoidal on the underlying modules). -/
theorem cupCoeff_id {H : Type u} [Group H] (φ : H →* G) (A B : Rep k G) :
    cupCoeff φ A B (Rep.res φ A) (Rep.res φ B) (𝟙 _) (𝟙 _) = 𝟙 (Rep.res φ (A ⊗ B)) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  dsimp only
  rw [cupCoeff_id_hom_toLinearMap]
  rfl

/-- The conjugation coefficient map of a tensor product is the `cupCoeff` of the two
conjugation coefficient maps: `(A ⊗ B).ρ σ (a ⊗ b) = (A.ρ σ a) ⊗ (B.ρ σ b)`. -/
theorem cupCoeff_conjCoeff (A B : Rep k G) (H : Subgroup G) (σ : G) :
    cupCoeff (conjHom H σ) (Rep.res H.subtype A) (Rep.res H.subtype B)
      (Rep.res (conjSubgroup H σ).subtype A) (Rep.res (conjSubgroup H σ).subtype B)
      (conjCoeff A H σ) (conjCoeff B H σ) = conjCoeff (A ⊗ B) H σ := rfl

-- blueprint.tex cup:res-cor-inf (i): conjugation is a ring map for `∪`
/-- **Conjugation compatibility** (blueprint `cup:res-cor-inf`(i)). For a closed
subgroup `H ⊆ G` and `σ ∈ G`, conjugation `σ_*` (`foundations:conj`) commutes with
the cup product: `σ_*(α ∪ β) = (σ_* α) ∪ (σ_* β)`. The identification
`Rep.res H.subtype (A ⊗ B) = (Rep.res H.subtype A) ⊗ (Rep.res H.subtype B)` (and
likewise over the conjugate subgroup) is definitional, so both sides land in
`Hᵖ⁺ᵍ(σHσ⁻¹, A ⊗ B)`. Holds for all `p, q ≥ 0`. -/
theorem cupH_conj (A B : Rep k G) (H : Subgroup G) (σ : G) (p q : ℕ)
    (α : groupCohomology (Rep.res H.subtype A) p)
    (β : groupCohomology (Rep.res H.subtype B) q) :
    (conj (A ⊗ B) H σ (p + q)).hom
        (cupH (Rep.res H.subtype A) (Rep.res H.subtype B) p q α β)
      = cupH (Rep.res (conjSubgroup H σ).subtype A) (Rep.res (conjSubgroup H σ).subtype B) p q
          ((conj A H σ p).hom α) ((conj B H σ q).hom β) := by
  -- Conjugation `σ_* = map (conjHom) (conjCoeff)` is a change-of-group map, so
  -- this is `cupH_map`; the coefficient map on the tensor is `cupCoeff` of the
  -- two `conjCoeff` maps, which agrees with `conjCoeff (A ⊗ B)` because
  -- `(A ⊗ B).ρ σ (a ⊗ b) = (A.ρ σ a) ⊗ (B.ρ σ b)`.
  rw [cupH_map (conjHom H σ) (Rep.res H.subtype A) (Rep.res H.subtype B)
    (Rep.res (conjSubgroup H σ).subtype A) (Rep.res (conjSubgroup H σ).subtype B)
    (conjCoeff A H σ) (conjCoeff B H σ) p q α β]
  refine congrFun (congrArg _ ?_)
    (cupH (Rep.res H.subtype A) (Rep.res H.subtype B) p q α β)
  refine congrArg ModuleCat.Hom.hom
    (groupCohomology.map_congr (φ := conjCoeff (A ⊗ B) H σ) rfl ?_ (p + q))
  rw [cupCoeff_conjCoeff]

-- blueprint.tex cup:res-cor-inf (iii): restriction is a ring map for `∪`
/-- **Restriction compatibility** (blueprint `cup:res-cor-inf`(iii)). For a closed
subgroup `H ⊆ G`, restriction `res` (`foundations:res`) commutes with the cup
product: `res(α ∪ β) = (res α) ∪ (res β)`. Both sides land in
`Hᵖ⁺ᵍ(H, A ⊗ B)` via the definitional identification of `Rep.res H.subtype` with
the tensor product. Holds for all `p, q ≥ 0`. -/
theorem cupH_res (A B : Rep k G) (H : Subgroup G) (p q : ℕ)
    (α : groupCohomology A p) (β : groupCohomology B q) :
    (res (A ⊗ B) H (p + q)).hom (cupH A B p q α β)
      = cupH (Rep.res H.subtype A) (Rep.res H.subtype B) p q
          ((res A H p).hom α) ((res B H q).hom β) := by
  -- Restriction `res A H = map H.subtype (𝟙 _)` is a change-of-group map, so this
  -- is the general `cupH_map` naturality with identity coefficient maps; the
  -- resulting coefficient map on the tensor `cupCoeff … 𝟙 𝟙` is the identity.
  rw [cupH_map H.subtype A B (Rep.res H.subtype A) (Rep.res H.subtype B)
    (𝟙 _) (𝟙 _) p q α β]
  refine congrFun (congrArg _ ?_) (cupH A B p q α β)
  refine congrArg ModuleCat.Hom.hom (groupCohomology.map_congr (φ := 𝟙 _) rfl ?_ (p + q))
  rw [cupCoeff_id]

/-! ### Degree-`(0,0)` base case of the projection formula (`cup:res-cor-inf`(iv))

The dimension-shift reduction of `cupH_cor_proj` (task `cup-10-1-4`) bottoms out at
Tate/ordinary degree `(0,0)`, where the projection formula becomes the elementary
**norm identity** `N_{G/H}(a ⊗ res b) = (N_{G/H} a) ⊗ b` for `a ∈ Aᴴ`, `b ∈ Bᴳ`
(blueprint `cup:res-cor-inf`(iv)). This is pure algebra: `corNorm = N_{G/H}` acts by
the diagonal tensor action and `σ · b = b` for `b ∈ Bᴳ`, so the `b`-factor is
constant across coset summands and factors out of the sum. -/

/-- The underlying element of `resInv X H x` is `↑x`. -/
theorem _root_.TateCohomology.resInv_apply_coe (X : Rep k G) (H : Subgroup G)
    (x : X.ρ.invariants) :
    ((resInv X H x : (Rep.res H.subtype X).ρ.invariants) : X) = (x : X) := rfl

/-- `cup00_apply_coe` for the restricted modules, read in `(Rep.res H.subtype (A ⊗ B))ᴴ`:
the junction across Mathlib's strict-monoidal identification
`Rep.res H.subtype (A ⊗ B) = Rep.res H.subtype A ⊗ Rep.res H.subtype B`, spelled so that
it rewrites the coercion `corNorm (A ⊗ B) H` produces. -/
theorem cup00_res_apply_coe (A B : Rep k G) (H : Subgroup G)
    (a : (Rep.res H.subtype A).ρ.invariants) (b : (Rep.res H.subtype B).ρ.invariants) :
    @Subtype.val _ (fun x => x ∈ (Rep.res H.subtype (A ⊗ B)).ρ.invariants)
        (cup00 (Rep.res H.subtype A) (Rep.res H.subtype B) a b) = (a : A) ⊗ₜ[k] (b : B) :=
  cup00_apply_coe _ _ a b

-- blueprint.tex cup:res-cor-inf (iv): (0,0) norm identity N_{G/H}(a ⊗ b) = (N a) ⊗ b
/-- **Invariants-level norm identity** underlying the `(0,0)` base case of the
corestriction projection formula (blueprint `cup:res-cor-inf`(iv)). For `a ∈ Aᴴ` and
`b ∈ Bᴳ` (included into `Bᴴ` via `resInv`), the degree-0 norm `N_{G/H} = corNorm`
satisfies `N_{G/H}(a ⊗ b) = (N_{G/H} a) ⊗ b`. The tensor action is diagonal and
`σ · b = b` for every `σ ∈ G`, so each coset summand keeps the same `b`-factor and
the norm factors through the `A`-slot. -/
theorem corNorm_cup00 (A B : Rep k G) (H : Subgroup G) [Fintype (G ⧸ H)]
    (a : (Rep.res H.subtype A).ρ.invariants) (b : B.ρ.invariants) :
    corNorm (A ⊗ B) H
        (cup00 (Rep.res H.subtype A) (Rep.res H.subtype B) a (resInv B H b))
      = cup00 A B (corNorm A H a) b := by
  apply Subtype.ext
  rw [corNorm_apply_coe (A ⊗ B) H
      (cup00 (Rep.res H.subtype A) (Rep.res H.subtype B) a (resInv B H b)),
    cup00_res_apply_coe, resInv_apply_coe, cup00_apply_coe, corNorm_apply_coe]
  simp only [corNormRaw, LinearMap.sum_apply]
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul,
    show B.ρ (corRep H q)⁻¹ (b : B) = (b : B) from b.property _]

/-- `cor` in degree `0`, read through `H0Iso` on both sides, is the norm `corNorm`
(elementwise form of `cor_zero`). -/
theorem cor_zero_H0Iso_inv_apply (X : Rep k G) (H : Subgroup G) [Fintype (G ⧸ H)]
    (x : (Rep.res H.subtype X).ρ.invariants) :
    (cor X H 0).hom ((groupCohomology.H0Iso (Rep.res H.subtype X)).inv.hom x)
      = (groupCohomology.H0Iso X).inv.hom (corNorm X H x) := by
  have hcor : cor X H 0 = (groupCohomology.H0Iso (Rep.res H.subtype X)).hom
        ≫ ModuleCat.ofHom (corNorm X H)
        ≫ (groupCohomology.H0Iso X).inv := by
    rw [← cor_zero X H]; simp
  rw [hcor]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Iso.inv_hom_id_apply]

/-- `res` in degree `0`, read through `H0Iso` on both sides, is the inclusion `resInv`
(elementwise form of `res_zero_H0Iso`). -/
theorem res_zero_H0Iso_inv_apply (X : Rep k G) (H : Subgroup G) (x : X.ρ.invariants) :
    (res X H 0).hom ((groupCohomology.H0Iso X).inv.hom x)
      = (groupCohomology.H0Iso (Rep.res H.subtype X)).inv.hom (resInv X H x) := by
  have hres : res X H 0 = (groupCohomology.H0Iso X).hom
        ≫ ModuleCat.ofHom (resInv X H)
        ≫ (groupCohomology.H0Iso (Rep.res H.subtype X)).inv := by
    rw [← Category.assoc, ← res_zero_H0Iso X H, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [hres]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Iso.inv_hom_id_apply]

-- blueprint.tex cup:res-cor-inf (iv): degree-(0,0) case of the projection formula
/-- **Degree-`(0,0)` base case of the projection formula** (blueprint
`cup:res-cor-inf`(iv)), the specialisation of `cupH_cor_proj` to `p = q = 0`. It is
the norm identity `N_{G/H}(a ⊗ res b) = (N_{G/H} a) ⊗ b` transported to the
degree-`0` group cohomology `H⁰` via the identifications `groupCohomology.H0Iso`
(`H⁰(-, X) ≅ Xᴳ`), `cor_zero` (`cor` in degree 0 is `corNorm`), `res_zero_H0Iso`
(`res` in degree 0 is the inclusion `resInv`) and `cupH_zero_zero` (`∪` at
`(0,0)` is `cup00`). The remaining algebra is `corNorm_cup00`. -/
theorem cupH_cor_proj_zero (A B : Rep k G) (H : Subgroup G) [Fintype (G ⧸ H)]
    (α : groupCohomology (Rep.res H.subtype A) 0) (β : groupCohomology B 0) :
    (cor (A ⊗ B) H (0 + 0)).hom
        (cupH (Rep.res H.subtype A) (Rep.res H.subtype B) 0 0 α ((res B H 0).hom β))
      = cupH A B 0 0 ((cor A H 0).hom α) β := by
  -- Present `α`, `β` as `H0Iso`-images of invariants `a ∈ Aᴴ`, `b ∈ Bᴳ`.
  set a := (groupCohomology.H0Iso (Rep.res H.subtype A)).hom.hom α with ha
  set b := (groupCohomology.H0Iso B).hom.hom β with hb
  have hα : (groupCohomology.H0Iso (Rep.res H.subtype A)).inv.hom a = α := by
    rw [ha, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  have hβ : (groupCohomology.H0Iso B).inv.hom b = β := by
    rw [hb, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  -- The `(A ⊗ B)`-corestriction transport, spelled with the tensor of restrictions
  -- so it matches the output of `cupH_zero_zero` (defeq to `Rep.res H.subtype (A ⊗ B)`).
  have hcorAB : (cor (A ⊗ B) H (0 + 0)).hom
        ((groupCohomology.H0Iso ((Rep.res H.subtype A) ⊗ (Rep.res H.subtype B))).inv.hom
          (cup00 (Rep.res H.subtype A) (Rep.res H.subtype B) a (resInv B H b)))
      = (groupCohomology.H0Iso (A ⊗ B)).inv.hom
          (corNorm (A ⊗ B) H
            (cup00 (Rep.res H.subtype A) (Rep.res H.subtype B) a (resInv B H b))) :=
    cor_zero_H0Iso_inv_apply (A ⊗ B) H _
  rw [← hα, ← hβ, res_zero_H0Iso_inv_apply B H b, cupH_zero_zero, hcorAB, corNorm_cup00,
    cor_zero_H0Iso_inv_apply A H a, cupH_zero_zero]

/-! ## Cochain representatives of `cor` and `res` on `π`-classes

The following two lemmas are the corestriction/restriction analogues of
`groupCohomology.cupH_π_π`: they compute the change-of-group maps `cor` and `res` on a
cohomology class presented as `π (cocyclesMk …)` by pushing the representing
cochain through the underlying cochain-complex morphism (`corCochainMap` for
`cor`, the restriction cochain map `cochainsMap H.subtype (𝟙 _)` for `res`).
They are the bridge lemmas that reduce the cohomology-level projection formula
(`cupH_cor_proj`) to a cochain/coset computation (cup-10-1-2). -/

-- blueprint.tex foundations:cor (cochain representative of `cor` on a `π`-class)
/-- The image under the coset-transfer cochain map `corCochain` of a cochain
satisfying the cocycle equation is again a cocycle: `d (corCochain a) = 0`. This
is exactly the chain-map property of `corCochainMap` evaluated at a cocycle. -/
theorem d_corCochain_eq_zero (A : Rep k G) (H : Subgroup G) [Fintype (G ⧸ H)]
    (n : ℕ) (a : (Fin n → ↥H) → (Rep.res H.subtype A))
    (ha : (inhomogeneousCochains.d (Rep.res H.subtype A) n).hom a = 0) :
    (inhomogeneousCochains.d A n).hom ((TateCohomology.corCochain A H n).hom a) = 0 := by
  have hcomm := (TateCohomology.corCochainMap A H).comm n (n + 1)
  rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def] at hcomm
  have hc := congrArg (fun m : _ ⟶ _ => (ModuleCat.Hom.hom m) a) hcomm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  -- `hc : corCochain (n+1) (d (res A) n a) = d A n (corCochain n a)`.
  rw [ha, map_zero] at hc
  exact hc

-- blueprint.tex foundations:cor (`cor` on `π (cocyclesMk a)` is `π (cocyclesMk (corCochain a))`)
/-- **Cochain representative of corestriction on a `π`-class.** For a degree-`n`
cocycle `a` of the restricted representation `A ↓ H`, corestriction of its class
is the class of the coset-transferred cochain `corCochain a`:
`cor (π (cocyclesMk a)) = π (cocyclesMk (corCochain a))`. Proved from the
naturality of `homologyπ` for the chain map `corCochainMap` defining `cor`,
together with the `cyclesMap`/`iCocycles` naturality square. -/
theorem cor_π (A : Rep k G) (H : Subgroup G) [Fintype (G ⧸ H)] (n : ℕ)
    (a : (Fin n → ↥H) → (Rep.res H.subtype A))
    (ha : (inhomogeneousCochains.d (Rep.res H.subtype A) n).hom a = 0) :
    (TateCohomology.cor A H n).hom
        (groupCohomology.π (Rep.res H.subtype A) n (cocyclesMk a ha))
      = groupCohomology.π A n
          (cocyclesMk ((TateCohomology.corCochain A H n).hom a)
            (d_corCochain_eq_zero A H n a ha)) := by
  -- `cyclesMap corCochainMap n (cocyclesMk a) = cocyclesMk (corCochain a)`.
  have hcyc : HomologicalComplex.cyclesMap (TateCohomology.corCochainMap A H) n
        (cocyclesMk a ha)
      = cocyclesMk ((TateCohomology.corCochain A H n).hom a)
          (d_corCochain_eq_zero A H n a ha) := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles A n)).1 inferInstance
    rw [iCocycles_mk]
    have hnat := HomologicalComplex.cyclesMap_i (TateCohomology.corCochainMap A H) n
    have hn := congrArg (fun m => (ConcreteCategory.hom m) (cocyclesMk a ha)) hnat
    simp only [ConcreteCategory.comp_apply] at hn
    change (ConcreteCategory.hom (groupCohomology.iCocycles A n))
        (HomologicalComplex.cyclesMap (TateCohomology.corCochainMap A H) n
          (cocyclesMk a ha)) = (TateCohomology.corCochain A H n).hom a
    rw [hn, iCocycles_mk]
    rfl
  -- Transport up to homology via `homologyπ` naturality.
  have hnat := HomologicalComplex.homologyπ_naturality
    (TateCohomology.corCochainMap A H) n
  have happ := congrArg (fun m => (ConcreteCategory.hom m) (cocyclesMk a ha)) hnat
  simp only [ConcreteCategory.comp_apply] at happ
  rw [hcyc] at happ
  -- `happ : cor (π (cocyclesMk a)) = π (cocyclesMk (corCochain a))`.
  exact happ

-- blueprint.tex foundations:res (`res` on `π (cocyclesMk b)` is `π (cocyclesMk (pull b))`)
/-- **Cochain representative of restriction on a `π`-class.** For a degree-`n`
cocycle `b` of `B`, restriction of its class is the class of the pulled-back
cochain along `H.subtype` (the restriction cochain map): `res (π (cocyclesMk b))
= π (cocyclesMk (pull H.subtype (𝟙 _) b))`, where `pull H.subtype (𝟙 _) n b`
is `fun g : Fin n → H => b (fun i => (g i : G))`. This is the change-of-group
map `res = map H.subtype (𝟙 _)` specialised via `map_π_cocyclesMk`. -/
theorem res_π (B : Rep k G) (H : Subgroup G) (n : ℕ)
    (b : (Fin n → G) → B)
    (hb : (inhomogeneousCochains.d B n).hom b = 0) :
    (res B H n).hom (groupCohomology.π B n (cocyclesMk b hb))
      = groupCohomology.π (Rep.res H.subtype B) n
          (cocyclesMk (pull H.subtype (𝟙 (Rep.res H.subtype B)) n b)
            (d_pull_eq_zero H.subtype (𝟙 _) n b hb)) :=
  map_π_cocyclesMk H.subtype (𝟙 _) n b hb

/-! ### Uniform-in-module descent scaffold for the projection formula

The corestriction projection formula (blueprint `cup:res-cor-inf`(iv)) is proved
by dimension shifting, exactly as graded-commutativity (`cup:assoc-comm`) is
proved via the descent scaffold in `CFT/Cup/GradedCommShift.lean`. The predicate
`CorProjAt p q` records the identity *uniformly in the modules `A B` and the
subgroup `H`* — the uniformity is what lets the descent step at bidegree `(p, q)`
invoke the `(p, q)` hypothesis at the *shifted* module (`shiftUp A` for the left
slot, `shiftUp B` for the right slot). From the `(0, 0)` base case
(`cupH_cor_proj_zero`) the two descent steps
(`cupH_cor_proj_step_left` / `cupH_cor_proj_step_right`) reach every bidegree by
double induction (`cupH_cor_proj_all`), and `cupH_cor_proj` is the specialisation
to given data. -/

/-! ### `H`-side tensored dimension-shift SES (projection-formula descent)

The left-slot descent step moves the connecting map `δ` across the cup on the
*subgroup* side, so it needs the restricted dimension-shift SES
`0 → res A → res(Ind_G A) → res A₁ → 0` (over `H`) tensored on the right by
`res B`, in the reduced-module shape that `cupH_delta_left` consumes. This
mirrors `shiftUpTensorRight` (`CFT/Cup/GradedCommShift.lean`) on the `H`-side.
We supply the objects/maps of this SES in reduced `⊗`/`tensorHom` form so the
descent proof's `cupH_delta_left` application typechecks cheaply. -/

-- blueprint.tex cup:res-cor-inf (iv): restricted dim-shift SES tensored by `res B`
/-- The restricted dimension-shift SES `0 → res A → res(Ind_G A) → res A₁ → 0`
(over `H`) tensored on the right by `res B`. Because restriction is strict
monoidal on underlying modules, this coincides definitionally with
`(shiftUpTensorRight A B).map (Rep.resFunctor H.subtype)`, which is the spelling
we use so its short-exactness is inherited from `shiftUpTensorRight_shortExact`. -/
@[implicit_reducible]
noncomputable def shiftUpTensorRightRes (A B : Rep k G) (H : Subgroup G) :
    ShortComplex (Rep k H) :=
  (shiftUpTensorRight A B).map (Rep.resFunctor H.subtype)

@[simp] lemma shiftUpShortComplex_X₁ (A : Rep k G) :
    (shiftUpShortComplex A).X₁ = A := rfl

@[simp] lemma shiftUpShortComplex_X₂ (A : Rep k G) :
    (shiftUpShortComplex A).X₂ = ind A := rfl

@[simp] lemma shiftUpShortComplex_X₃ (A : Rep k G) :
    (shiftUpShortComplex A).X₃ = shiftUp A := rfl

@[simp] lemma shiftUpTensorRightRes_X₁ (A B : Rep k G) (H : Subgroup G) :
    (shiftUpTensorRightRes A B H).X₁
      = Rep.res H.subtype A ⊗ Rep.res H.subtype B := rfl

@[simp] lemma shiftUpTensorRightRes_X₂ (A B : Rep k G) (H : Subgroup G) :
    (shiftUpTensorRightRes A B H).X₂
      = Rep.res H.subtype (ind A) ⊗ Rep.res H.subtype B := rfl

@[simp] lemma shiftUpTensorRightRes_X₃ (A B : Rep k G) (H : Subgroup G) :
    (shiftUpTensorRightRes A B H).X₃
      = Rep.res H.subtype (shiftUp A) ⊗ Rep.res H.subtype B := rfl

/-- Short-exactness of the `H`-side tensored dimension-shift SES, inherited from
`shiftUpTensorRight_shortExact` by applying the exact functor `resFunctor`. -/
lemma shiftUpTensorRightRes_shortExact (A B : Rep k G) (H : Subgroup G) :
    (shiftUpTensorRightRes A B H).ShortExact :=
  (shiftUpTensorRight_shortExact A B).map_of_exact _

/-- The map `f` of the `H`-side tensored SES in reduced `tensorHom` form. -/
lemma shiftUpTensorRightRes_f (A B : Rep k G) (H : Subgroup G) :
    (shiftUpTensorRightRes A B H).f
      = MonoidalCategory.tensorHom
          (((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).f)
          (𝟙 (Rep.res H.subtype B)) := by
  change ((shiftUpTensorRight A B).map (Rep.resFunctor H.subtype)).f = _
  rw [ShortComplex.map_f, shiftUpTensorRight_f]
  rfl

/-- The map `g` of the `H`-side tensored SES in reduced `tensorHom` form. -/
lemma shiftUpTensorRightRes_g (A B : Rep k G) (H : Subgroup G) :
    (shiftUpTensorRightRes A B H).g
      = MonoidalCategory.tensorHom
          (((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).g)
          (𝟙 (Rep.res H.subtype B)) := by
  change ((shiftUpTensorRight A B).map (Rep.resFunctor H.subtype)).g = _
  rw [ShortComplex.map_g, shiftUpTensorRight_g]
  rfl

/-- Pairing-compat, sub piece (`hφ'` of `cupH_delta_left`) for the `H`-side SES. -/
lemma shiftUpTensorRightRes_hφ' (A B : Rep k G) (H : Subgroup G) :
    MonoidalCategory.tensorHom
        (((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).f)
        (𝟙 (Rep.res H.subtype B))
        ≫ 𝟙 (((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).X₂
              ⊗ Rep.res H.subtype B)
      = 𝟙 (((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).X₁
              ⊗ Rep.res H.subtype B)
          ≫ (shiftUpTensorRightRes A B H).f := by
  apply Rep.hom_ext
  rfl

/-- Pairing-compat, quotient piece (`hφ''` of `cupH_delta_left`) for the `H`-side. -/
lemma shiftUpTensorRightRes_hφ'' (A B : Rep k G) (H : Subgroup G) :
    𝟙 (((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).X₂
          ⊗ Rep.res H.subtype B)
        ≫ (shiftUpTensorRightRes A B H).g
      = MonoidalCategory.tensorHom
          (((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).g)
          (𝟙 (Rep.res H.subtype B))
        ≫ 𝟙 (((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).X₃
              ⊗ Rep.res H.subtype B) := by
  apply Rep.hom_ext
  rfl

/-- With the *identity* pairing, `cupHPairing` collapses to the plain cup product
`cupH`, over any group (needed both over `G` and over the subgroup `H`; private copy of
`GradedCommShift`'s `cupHPairing_id`). -/
private lemma cupHPairing_collapse {G' : Type u} [Group G'] (X Y : Rep k G')
    (r s : ℕ) (x : groupCohomology X r) (y : groupCohomology Y s) :
    cupHPairing X Y (X ⊗ Y) (𝟙 (X ⊗ Y)) r s x y = cupH X Y r s x y := by
  rw [cupHPairing_apply, groupCohomology.map_id]; rfl

/-- `cupHPairing_collapse` over `G` (kept for `port-source` statement preservation: the gate's
signature diff forbids removing even a private declaration). -/
private lemma cupHPairing_id' (A B : Rep k G) (p q : ℕ)
    (α : groupCohomology A p) (β : groupCohomology B q) :
    cupHPairing A B (A ⊗ B) (𝟙 (A ⊗ B)) p q α β = cupH A B p q α β :=
  cupHPairing_collapse A B p q α β

-- blueprint.tex cup:res-cor-inf (iv) via cup:delta(i): collapsed left-slot δ-move
/-- **Collapsed left-slot `δ`-move on the shifted module** (blueprint `cup:delta`(i)).
The plain-`cupH` form of `cupH_delta_left` for the dimension-shift SES
`0 → A → Ind_G A → A₁ → 0` tensored on the right by `B`: the connecting map `δ`
of `shiftUpTensorRight A B` moves across the cup and lands as the single-step
`δ` of `shiftUpShortComplex A` in the left slot. This is the `G`-side instance
used by `cupH_cor_proj_step_left`; keeping it as a standalone (`H`-free) lemma
avoids re-elaborating the identity-pairing collapse inside the descent proof. -/
lemma cupH_delta_left_shiftUp (A B : Rep k G) (p q : ℕ)
    (α : groupCohomology (shiftUp A) p) (β : groupCohomology B q) :
    (groupCohomology.δ (shiftUpTensorRight_shortExact A B) (p + q) (p + 1 + q)
        (by omega)).hom (cupH (shiftUp A) B p q α β)
      = cupH A B (p + 1) q
          ((groupCohomology.δ (shiftUpShortComplex_shortExact A) p (p + 1) rfl).hom α)
          β := by
  have hdG := cupH_delta_left (shiftUpShortComplex_shortExact A)
    (shiftUpTensorRight_shortExact A B) B
    (𝟙 ((shiftUpShortComplex A).X₂ ⊗ B)) (𝟙 ((shiftUpShortComplex A).X₁ ⊗ B))
    (𝟙 ((shiftUpShortComplex A).X₃ ⊗ B))
    (shiftUpTensorRight_hφ' A B) (shiftUpTensorRight_hφ'' A B) p q α β
  rw [show cupHPairing (shiftUpShortComplex A).X₃ B (shiftUpTensorRight A B).X₃
          (𝟙 ((shiftUpShortComplex A).X₃ ⊗ B)) p q α β
        = cupH (shiftUpShortComplex A).X₃ B p q α β
        from cupHPairing_collapse (shiftUpShortComplex A).X₃ B p q α β,
      show cupHPairing (shiftUpShortComplex A).X₁ B (shiftUpTensorRight A B).X₁
          (𝟙 ((shiftUpShortComplex A).X₁ ⊗ B)) (p + 1) q
          ((groupCohomology.δ (shiftUpShortComplex_shortExact A) p (p + 1) rfl).hom α) β
        = cupH A B (p + 1) q
            ((groupCohomology.δ (shiftUpShortComplex_shortExact A) p (p + 1) rfl).hom α)
            β
        from cupHPairing_collapse (shiftUpShortComplex A).X₁ B (p + 1) q _ β] at hdG
  exact hdG

-- blueprint.tex cup:res-cor-inf (iv): projection formula at a fixed bidegree (p, q)
/-- **Projection formula at a fixed bidegree** (blueprint `cup:res-cor-inf`(iv)).
`CorProjAt p q` asserts that the corestriction projection formula holds at
bidegree `(p, q)` *for all* modules `A B` and every finite-index subgroup `H`.
This uniform-in-`A B H` form is what the dimension-shift descent needs: the step
from `(p, q)` to `(p + 1, q)` (resp. `(p, q + 1)`) applies the `(p, q)`
hypothesis at the shifted module `shiftUp A` (resp. `shiftUp B`). -/
@[implicit_reducible]
def CorProjAt (p q : ℕ) : Prop :=
  ∀ (A B : Rep k G) (H : Subgroup G) [Fintype (G ⧸ H)]
    (α : groupCohomology (Rep.res H.subtype A) p) (β : groupCohomology B q),
    (cor (A ⊗ B) H (p + q)).hom
        (cupH (Rep.res H.subtype A) (Rep.res H.subtype B) p q α ((res B H q).hom β))
      = cupH A B p q ((cor A H p).hom α) β

-- blueprint.tex cup:res-cor-inf (iv): left-slot dimension-shift descent
-- Proof length (~80 lines, port-cup-l22-1): necessary — the blueprint step has five
-- distinct moves (δ-surjectivity on `H`, δ across the cup on `H`, δ across `cor`, the
-- induction hypothesis, δ across the cup on `G`); most lines are the explicit
-- `show … from cupHPairing_collapse` restatements that collapse identity pairings, which carry
-- the full goal terms.  General lemma: the collapse is already extracted
-- (`cupHPairing_collapse`); sharing one lemma between the left and right
-- steps would have to abstract the slot, which the `(-1)^p` sign of `cup:delta`(ii) breaks.
-- Strategy: the blueprint's dimension shift; not circular (uses the hypothesis at `(p, q)`).
/-- **Left-slot descent step** (blueprint `cup:res-cor-inf`(iv)). If the
projection formula holds at bidegree `(p, q)` for all modules, it holds at
`(p + 1, q)`. Proof (blueprint dimension-shift argument): given
`α ∈ Hᵖ⁺¹(H, A)`, write `α = δ α'` with `α' ∈ Hᵖ(H, shiftUp A)` using
surjectivity/iso of the single-step connecting map of the restricted shift SES
(`shiftUp_δ_iso` / `shiftUp_δ_surjective`); move `δ` across the cup with
`cupH_delta_left` (`cup:delta`(i), sign-free) applied to the tensored sequence
`shiftUpTensorRight A B`; move `δ` across `cor` with `cor_les_δ_shiftUp`; note
`res β` is unchanged (the shift is only in the `A`-slot); and discharge the
resulting `(p, q)` obligation with the hypothesis at module `shiftUp A`. -/
theorem cupH_cor_proj_step_left (p q : ℕ) (h : CorProjAt (k := k) (G := G) p q) :
    CorProjAt (k := k) (G := G) (p + 1) q := by
  intro A B H _ α β
  set SresA := (shiftUpShortComplex A).map (Rep.resFunctor H.subtype)
  have hSC : (shiftUpTensorRightRes A B H).ShortExact :=
    shiftUpTensorRightRes_shortExact A B H
  -- Step 1: write `α = δ_H α'` with `α' ∈ Hᵖ(H, res (shiftUp A))`.
  have hepi : Epi (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H)
      p (p + 1) rfl) := by
    cases p with
    | zero => exact shiftUp_δ_surjective A H
    | succ n => have := shiftUp_δ_iso A H (n + 1) (Nat.succ_pos n); infer_instance
  obtain ⟨α', hα'⟩ := (ModuleCat.epi_iff_surjective _).1 hepi α
  -- Step 2: move `δ` across the left slot of the cup (`cup:delta`(i), sign-free).
  have hdl := cupH_delta_left (shiftUpShortComplex_res_shortExact A H) hSC
    (Rep.res H.subtype B)
    (𝟙 (SresA.X₂ ⊗ Rep.res H.subtype B)) (𝟙 (SresA.X₁ ⊗ Rep.res H.subtype B))
    (𝟙 (SresA.X₃ ⊗ Rep.res H.subtype B))
    (shiftUpTensorRightRes_hφ' A B H) (shiftUpTensorRightRes_hφ'' A B H) p q α'
    ((res B H q).hom β)
  -- Collapse the `X₁`-side identity pairing to `cupH`, and rewrite `δ_H α' = α`.
  rw [show cupHPairing SresA.X₁ (Rep.res H.subtype B) (shiftUpTensorRightRes A B H).X₁
          (𝟙 (SresA.X₁ ⊗ Rep.res H.subtype B)) (p + 1) q
          ((groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) p (p + 1) rfl).hom α')
          ((res B H q).hom β)
        = cupH (Rep.res H.subtype A) (Rep.res H.subtype B) (p + 1) q
            ((groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) p (p + 1) rfl).hom α')
            ((res B H q).hom β)
        from cupHPairing_collapse SresA.X₁ (Rep.res H.subtype B) (p + 1) q _ _,
      show (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) p (p + 1) rfl).hom α'
          = α from hα'] at hdl
  -- Name the `X₃`-side pairing (its type is exactly `groupCohomology SC.X₃ (p+q)`).
  set wpair := cupHPairing SresA.X₃ (Rep.res H.subtype B)
      (shiftUpTensorRightRes A B H).X₃ (𝟙 (SresA.X₃ ⊗ Rep.res H.subtype B)) p q α'
      ((res B H q).hom β) with hwpair
  -- `hdl : δ_H.hom wpair = cupH (res A) (res B) (p+1) q α (res β)`; use it in the goal.
  rw [← hdl]
  -- Move `δ` across `cor` (`cor_les_δ` for the tensored SES).
  have hij : p + q + 1 = p + 1 + q := by omega
  have hcor := cor_les_δ (shiftUpTensorRight A B) (shiftUpTensorRight_shortExact A B)
    H (p + q) (p + 1 + q) hij
  simp only [shiftUpTensorRight_X₁, shiftUpTensorRight_X₃] at hcor
  have hcorw := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcor) wpair
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcorw
  -- Restate `hcorw` with `δ hSC` / `δ_G` (proof-irrelevant defeq of the two δ's).
  have key : (cor (A ⊗ B) H (p + 1 + q)).hom
        ((groupCohomology.δ hSC (p + q) (p + 1 + q) (by omega)).hom wpair)
      = (groupCohomology.δ (shiftUpTensorRight_shortExact A B) (p + q) (p + 1 + q)
            (by omega)).hom ((cor (shiftUp A ⊗ B) H (p + q)).hom wpair) := hcorw
  rw [key]
  -- Collapse `wpair` to `cupH`, then apply the induction hypothesis at `shiftUp A`.
  rw [hwpair, show cupHPairing SresA.X₃ (Rep.res H.subtype B)
        (shiftUpTensorRightRes A B H).X₃ (𝟙 (SresA.X₃ ⊗ Rep.res H.subtype B)) p q α'
        ((res B H q).hom β)
      = cupH (Rep.res H.subtype (shiftUp A)) (Rep.res H.subtype B) p q α'
          ((res B H q).hom β)
      from cupHPairing_collapse SresA.X₃ (Rep.res H.subtype B) p q _ _]
  rw [h (shiftUp A) B H α' β]
  -- G-side `δ`-move (`cup:delta`(i)) on the shifted module `shiftUp A`.
  rw [cupH_delta_left_shiftUp A B p q ((cor (shiftUp A) H p).hom α') β]
  -- Finish: `δ_G (cor (shiftUp A) α') = cor A α` from `cor_les_δ_shiftUp` and `δ_H α' = α`.
  have hfin : (groupCohomology.δ (shiftUpShortComplex_shortExact A) p (p + 1) rfl).hom
        ((cor (shiftUp A) H p).hom α') = (cor A H (p + 1)).hom α := by
    have e := congrArg (fun m => (ConcreteCategory.hom m) α') (cor_les_δ_shiftUp A H p)
    simp only [ConcreteCategory.comp_apply] at e
    rw [hα'] at e
    exact e.symm
  rw [hfin]

-- Pairing-compat over `H`, sub piece: the identity cup pairing on the restricted
-- tensored dimension-shift SES. With `φ = φ' = 𝟙`, both sides carry the same
-- underlying `k`-linear map `𝟙_A ⊗ SB.f`, since restriction does not change carriers.
private lemma cupH_cor_proj_res_hφ' (A B : Rep k G) (H : Subgroup G) :
    MonoidalCategory.tensorHom (𝟙 (Rep.res H.subtype A))
        ((shiftUpShortComplex B).map (Rep.resFunctor H.subtype)).f
      ≫ 𝟙 (Rep.res H.subtype A ⊗
          ((shiftUpShortComplex B).map (Rep.resFunctor H.subtype)).X₂)
      = 𝟙 (Rep.res H.subtype A ⊗
          ((shiftUpShortComplex B).map (Rep.resFunctor H.subtype)).X₁)
        ≫ ((shiftUpTensorLeft A B).map (Rep.resFunctor H.subtype)).f := by
  apply Rep.hom_ext
  rfl

-- Pairing-compat over `H`, quotient piece (mirror of `cupH_cor_proj_res_hφ'`).
private lemma cupH_cor_proj_res_hφ'' (A B : Rep k G) (H : Subgroup G) :
    𝟙 (Rep.res H.subtype A ⊗
          ((shiftUpShortComplex B).map (Rep.resFunctor H.subtype)).X₂)
        ≫ ((shiftUpTensorLeft A B).map (Rep.resFunctor H.subtype)).g
      = MonoidalCategory.tensorHom (𝟙 (Rep.res H.subtype A))
          ((shiftUpShortComplex B).map (Rep.resFunctor H.subtype)).g
        ≫ 𝟙 (Rep.res H.subtype A ⊗
            ((shiftUpShortComplex B).map (Rep.resFunctor H.subtype)).X₃) := by
  apply Rep.hom_ext
  rfl

-- Proof length (~85 lines, port-cup-l22-1): the mirror of `cupH_cor_proj_step_left` (see the
-- three answers there); the extra lines are the `res`/`δ` naturality on the shifted `B`-slot
-- and the cancellation of the `(-1)^p` sign of `cup:delta`(ii) on both sides.
-- blueprint.tex cup:res-cor-inf (iv): right-slot dimension-shift descent
/-- **Right-slot descent step** (blueprint `cup:res-cor-inf`(iv)). If the
projection formula holds at bidegree `(p, q)` for all modules, it holds at
`(p, q + 1)`. Symmetric to `cupH_cor_proj_step_left`, shifting the `B`-slot:
write `β = δ β'` with `β' ∈ Hᵍ(G, shiftUp B)` (`shiftUp_δ_G_iso` /
`shiftUp_δ_G_surjective`); move `δ` across the cup with `cupH_delta_right`
(`cup:delta`(ii), the `(-1)^p` sign cancels on both sides of the projection
identity); use that `res` commutes with the connecting map of the shift SES
restricted to `H` (`shiftUpShortComplex_res_shortExact` δ-naturality) so
`res(δ β') = δ_H(res β')`; move `δ` across `cor` with `cor_les_δ_shiftUp`; and
discharge the `(p, q)` obligation with the hypothesis at module `shiftUp B`. -/
theorem cupH_cor_proj_step_right (p q : ℕ) (h : CorProjAt (k := k) (G := G) p q) :
    CorProjAt (k := k) (G := G) p (q + 1) := by
  intro A B H _ α β
  set SB := shiftUpShortComplex B with hSB_def
  have hSB : SB.ShortExact := shiftUpShortComplex_shortExact B
  have hSC : (shiftUpTensorLeft A B).ShortExact := shiftUpTensorLeft_shortExact A B
  have hSBH : (SB.map (Rep.resFunctor H.subtype)).ShortExact :=
    (Rep.shortExact_res H.subtype).2 hSB
  have hSCH : ((shiftUpTensorLeft A B).map (Rep.resFunctor H.subtype)).ShortExact :=
    (Rep.shortExact_res H.subtype).2 hSC
  -- Step 1: write `β = δ_G β'` with `β' ∈ Hᵍ(G, shiftUp B)`.
  have hepi : Epi (groupCohomology.δ hSB q (q + 1) rfl) := by
    cases q with
    | zero => exact shiftUp_δ_G_surjective B
    | succ n => have := shiftUp_δ_G_iso B (n + 1) (Nat.succ_pos n); infer_instance
  obtain ⟨β', hβ'⟩ := (ModuleCat.epi_iff_surjective _).1 hepi β
  -- Step 2: move `δ` across the cup on the whole-group (RHS) side (`cup:delta`(ii)).
  have hdrG := cupH_delta_right hSB hSC A
    (𝟙 (A ⊗ SB.X₂)) (𝟙 (A ⊗ SB.X₁)) (𝟙 (A ⊗ SB.X₃))
    (shiftUpTensorLeft_hφ' A B) (shiftUpTensorLeft_hφ'' A B) p q
    ((cor A H p).hom α) β'
  rw [show cupHPairing A SB.X₃ (shiftUpTensorLeft A B).X₃ (𝟙 (A ⊗ SB.X₃)) p q
          ((cor A H p).hom α) β'
        = cupH A SB.X₃ p q ((cor A H p).hom α) β'
        from cupHPairing_collapse A SB.X₃ p q ((cor A H p).hom α) β',
      show cupHPairing A SB.X₁ (shiftUpTensorLeft A B).X₁ (𝟙 (A ⊗ SB.X₁)) p (q + 1)
          ((cor A H p).hom α) ((groupCohomology.δ hSB q (q + 1) rfl).hom β')
        = cupH A B p (q + 1) ((cor A H p).hom α)
          ((groupCohomology.δ hSB q (q + 1) rfl).hom β')
        from cupHPairing_collapse A SB.X₁ p (q + 1) ((cor A H p).hom α) _,
      show (groupCohomology.δ hSB q (q + 1) rfl).hom β' = β from hβ'] at hdrG
  -- hdrG : (-1)^p • δ_SC (cupH A SB.X₃ p q (cor α) β') = cupH A B p (q+1) (cor α) β
  -- Step 3: `res β = δ_{SB|H}(res β')` (δ-naturality of `res`, `res_comm_δ`).
  have hresβ : (groupCohomology.δ hSBH q (q + 1) rfl).hom ((res SB.X₃ H q).hom β')
      = (res B H (q + 1)).hom β := by
    have h2 := ConcreteCategory.congr_hom (res_comm_δ hSB H q (q + 1) rfl) β'
    rw [← hβ']
    exact h2
  -- Step 4: move `δ` across the cup on the restricted (LHS) side (`cup:delta`(ii)).
  have hdrH := cupH_delta_right hSBH hSCH (Rep.res H.subtype A)
    (𝟙 _) (𝟙 _) (𝟙 _)
    (cupH_cor_proj_res_hφ' A B H) (cupH_cor_proj_res_hφ'' A B H) p q α
    ((res SB.X₃ H q).hom β')
  rw [show cupHPairing (Rep.res H.subtype A) (SB.map (Rep.resFunctor H.subtype)).X₃
          ((shiftUpTensorLeft A B).map (Rep.resFunctor H.subtype)).X₃
          (𝟙 _)
          p q α ((res SB.X₃ H q).hom β')
        = cupH (Rep.res H.subtype A) (Rep.res H.subtype (shiftUp B)) p q α
          ((res (shiftUp B) H q).hom β')
        from cupHPairing_collapse (Rep.res H.subtype A) (SB.map (Rep.resFunctor H.subtype)).X₃
          p q α ((res SB.X₃ H q).hom β'),
      show cupHPairing (Rep.res H.subtype A) (SB.map (Rep.resFunctor H.subtype)).X₁
          ((shiftUpTensorLeft A B).map (Rep.resFunctor H.subtype)).X₁
          (𝟙 _)
          p (q + 1) α
          ((groupCohomology.δ hSBH q (q + 1) rfl).hom ((res SB.X₃ H q).hom β'))
        = cupH (Rep.res H.subtype A) (Rep.res H.subtype B) p (q + 1) α
          ((groupCohomology.δ hSBH q (q + 1) rfl).hom ((res SB.X₃ H q).hom β'))
        from cupHPairing_collapse (Rep.res H.subtype A) (SB.map (Rep.resFunctor H.subtype)).X₁
          p (q + 1) α _,
      hresβ] at hdrH
  -- hdrH : (-1)^p • δ_{SC|H} (cupH (res A) (res (shiftUp B)) p q α (res β'))
  --          = cupH (res A) (res B) p (q+1) α (res β)
  -- Step 5: move `δ` across `cor` (`cor_δ`), then apply the hypothesis at `shiftUp B`.
  have hstep : (cor (A ⊗ B) H (p + (q + 1))).hom
      ((groupCohomology.δ hSCH (p + q) (p + q + 1) rfl).hom
        (cupH (Rep.res H.subtype A) (Rep.res H.subtype (shiftUp B)) p q α
          ((res (shiftUp B) H q).hom β')))
      = (groupCohomology.δ hSC (p + q) (p + q + 1) rfl).hom
          (cupH A (shiftUp B) p q ((cor A H p).hom α) β') := by
    have hc := ConcreteCategory.congr_hom (cor_δ hSC H (p + q) (p + q + 1) rfl)
      (cupH (Rep.res H.subtype A) (Rep.res H.subtype (shiftUp B)) p q α
        ((res (shiftUp B) H q).hom β'))
    rw [← h A (shiftUp B) H α β']
    exact hc
  -- Assemble.
  rw [← hdrH]
  rw [map_smul]
  rw [hstep]
  exact hdrG

-- blueprint.tex cup:res-cor-inf (iv): every bidegree by double induction
/-- **Projection formula at every bidegree.** `CorProjAt p q` holds for all
`p, q`, by double induction from the `(0, 0)` base case `cupH_cor_proj_zero`
using the two dimension-shift descent steps: induct on `p` (via
`cupH_cor_proj_step_left`) to reach `(p, 0)`, then on `q` (via
`cupH_cor_proj_step_right`) to reach `(p, q)`. -/
theorem cupH_cor_proj_all (p q : ℕ) : CorProjAt (k := k) (G := G) p q := by
  induction q with
  | zero =>
    induction p with
    | zero => exact fun A B H _ α β => cupH_cor_proj_zero A B H α β
    | succ p ih => exact cupH_cor_proj_step_left p 0 ih
  | succ q ih => exact cupH_cor_proj_step_right p q ih

-- blueprint.tex cup:res-cor-inf (iv): projection formula for corestriction
/-- **Projection formula** (blueprint `cup:res-cor-inf`(iv)). For an open
(finite-index) subgroup `H ⊆ G`, `α ∈ Hᵖ(H, A)` and `β ∈ Hᵍ(G, B)`,
corestriction (`foundations:cor`) satisfies
`cor(α ∪ res β) = (cor α) ∪ β` in `Hᵖ⁺ᵍ(G, A ⊗ B)`. Holds for all `p, q ≥ 0`. -/
theorem cupH_cor_proj (A B : Rep k G) (H : Subgroup G) [Fintype (G ⧸ H)] (p q : ℕ)
    (α : groupCohomology (Rep.res H.subtype A) p) (β : groupCohomology B q) :
    (cor (A ⊗ B) H (p + q)).hom
        (cupH (Rep.res H.subtype A) (Rep.res H.subtype B) p q α ((res B H q).hom β))
      = cupH A B p q ((cor A H p).hom α) β :=
  cupH_cor_proj_all p q A B H α β

/-! ## The invariants-multiplication pairing `μ : Aᴴ ⊗ Bᴴ ⟶ (A ⊗ B)ᴴ`

Inflation (ii) crosses the invariants functor `(-)ᴴ`, and `(A ⊗ B)ᴴ ≠ Aᴴ ⊗ Bᴴ` in
general. To state `inf(α ∪ β) = (inf α) ∪ (inf β)` faithfully we first construct the
canonical **invariants-multiplication pairing** `μ`, a genuine `Rep k (G ⧸ H)`
morphism sending the class of `a ⊗ b` (with `a ∈ Aᴴ`, `b ∈ Bᴴ`) to the class of the
`H`-invariant element `a ⊗ b ∈ (A ⊗ B)ᴴ`. It is *not* an iso — it is the structure
map of the lax-monoidal invariants functor. Then (ii) is phrased in the
pairing-composed form `cupHPairing … μ`. -/

-- blueprint.tex cup:res-cor-inf (ii) — supporting construction of `μ`
/-- For `a ∈ Aᴴ`, `b ∈ Bᴴ` the elementary tensor `a ⊗ b` is `H`-invariant in
`A ⊗ B`: the underlying image of `Aᴴ ⊗ Bᴴ` under the inclusions lands in
`(A ⊗ B)ᴴ = invariants ((A ⊗ B).ρ|_H)`. -/
theorem invMul_mem (A B : Rep k G) (H : Subgroup G)
    (z : Representation.invariants (A.ρ.comp H.subtype) ⊗[k]
        Representation.invariants (B.ρ.comp H.subtype)) :
    TensorProduct.map (Representation.invariants (A.ρ.comp H.subtype)).subtype
        (Representation.invariants (B.ρ.comp H.subtype)).subtype z
      ∈ Representation.invariants ((A ⊗ B : Rep k G).ρ.comp H.subtype) := by
  rw [Representation.mem_invariants]
  intro h
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype, Rep.tensor_ρ,
        MonoidHom.comp_apply]
      rw [Representation.tprod_apply, TensorProduct.map_tmul,
        show (A.ρ (H.subtype h)) (a : A.V) = (a : A.V) from a.property h,
        show (B.ρ (H.subtype h)) (b : B.V) = (b : B.V) from b.property h]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The underlying `k`-linear invariants-multiplication map
`Aᴴ ⊗ Bᴴ →ₗ[k] (A ⊗ B)ᴴ`, `a ⊗ b ↦ a ⊗ b`, corestricted to the invariants of the
tensor representation via `invMul_mem`. -/
@[implicit_reducible]
noncomputable def invMulLift (A B : Rep k G) (H : Subgroup G) :
    Representation.invariants (A.ρ.comp H.subtype) ⊗[k]
        Representation.invariants (B.ρ.comp H.subtype) →ₗ[k]
      Representation.invariants ((A ⊗ B : Rep k G).ρ.comp H.subtype) :=
  (TensorProduct.map (Representation.invariants (A.ρ.comp H.subtype)).subtype
      (Representation.invariants (B.ρ.comp H.subtype)).subtype).codRestrict _ (invMul_mem A B H)

@[simp]
theorem invMulLift_tmul_coe (A B : Rep k G) (H : Subgroup G)
    (a : Representation.invariants (A.ρ.comp H.subtype))
    (b : Representation.invariants (B.ρ.comp H.subtype)) :
    ((invMulLift A B H) (a ⊗ₜ[k] b) : (A ⊗ B : Rep k G).V) = (a : A.V) ⊗ₜ[k] (b : B.V) := rfl

-- blueprint.tex cup:res-cor-inf (ii) — the invariants-multiplication pairing
/-- **The invariants-multiplication pairing** `μ : Aᴴ ⊗ Bᴴ ⟶ (A ⊗ B)ᴴ` as a genuine
`Rep k (G ⧸ H)` morphism (`H ⊴ G`). On underlying modules it is `a ⊗ b ↦ a ⊗ b`
(the image of the invariants inclusions), which lands in `(A ⊗ B)ᴴ` by `invMul_mem`;
`G/H`-equivariance holds because for a representative `g₀ ∈ G` both quotient actions
restrict `ρ g₀`, and `TensorProduct.map` intertwines them. This is the lax-monoidal
structure map of the invariants functor `(-)ᴴ : Rep k G ⥤ Rep k (G ⧸ H)`; it is
not invertible in general. -/
@[implicit_reducible]
noncomputable def invMul (A B : Rep k G) (H : Subgroup G) [H.Normal] :
    (A.quotientToInvariants H) ⊗ (B.quotientToInvariants H) ⟶
      (A ⊗ B).quotientToInvariants H :=
  -- On a representative `g₀ ∈ G` both quotient actions restrict `ρ g₀`
  -- (`ofQuotient_coe_apply`), and `TensorProduct.map` intertwines them, so the
  -- intertwining square holds definitionally.
  Rep.ofHom
    { toLinearMap := invMulLift A B H
      isIntertwining' := fun g => by
        ext v
        exact QuotientGroup.induction_on g fun _ => rfl }

/-! ## Inflation compatibility (`cup:res-cor-inf`(ii)) -/

/-- The inflated invariants-multiplication pairing followed by the inclusion
`(A ⊗ B)ᴴ ↪ A ⊗ B` is the `cupCoeff` of the two inclusions `Aᴴ ↪ A`, `Bᴴ ↪ B`: both send
`a ⊗ b ↦ (a : A) ⊗ (b : B)`. -/
theorem invMul_comp_quotientToInvariants_lift (A B : Rep k G) (H : Subgroup G) [H.Normal] :
    (Rep.resFunctor (QuotientGroup.mk' H)).map (invMul A B H) ≫
        Rep.ofHom ((A ⊗ B).ρ.quotientToInvariants_lift H)
      = cupCoeff (QuotientGroup.mk' H) (A.quotientToInvariants H) (B.quotientToInvariants H) A B
          (Rep.ofHom (A.ρ.quotientToInvariants_lift H))
          (Rep.ofHom (B.ρ.quotientToInvariants_lift H)) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  dsimp only
  rw [cupCoeff_hom_toLinearMap]
  exact TensorProduct.ext' (fun a b => rfl)

-- blueprint.tex cup:res-cor-inf (ii): inflation is a ring map for `∪`
/-- **Inflation compatibility** (blueprint `cup:res-cor-inf`(ii)). For a normal
subgroup `H ⊴ G`, `α ∈ Hᵖ(G/H, Aᴴ)`, `β ∈ Hᵍ(G/H, Bᴴ)` and all ordinary
`p, q ≥ 0`, inflation (`foundations:inf`) is a ring map for the cup product,
composed with the invariants-multiplication pairing `μ = invMul`:
`inf(α ∪_μ β) = (inf α) ∪ (inf β)` in `Hᵖ⁺ᵍ(G, A ⊗ B)`. The obstruction in the
blueprint remark occurs only in *Tate* degree `0`, not ordinary `H⁰`, so the
nonnegative-range statement is unconditional. -/
theorem cupH_inf (A B : Rep k G) (H : Subgroup G) [H.Normal] (p q : ℕ)
    (α : groupCohomology (A.quotientToInvariants H) p)
    (β : groupCohomology (B.quotientToInvariants H) q) :
    (inf (A ⊗ B) H (p + q)).hom
        (cupHPairing (A.quotientToInvariants H) (B.quotientToInvariants H)
          ((A ⊗ B).quotientToInvariants H) (invMul A B H) p q α β)
      = cupH A B p q ((inf A H p).hom α) ((inf B H q).hom β) := by
  -- Inflation `inf = map (mk' H) (incl : Aᴴ ↪ A)` is a change-of-group map along
  -- `mk' H : G →* G/H`, so `cupH A B p q (inf α) (inf β)` is `cupH_map`; and the
  -- inflated pairing on the left composes `invMul` with the inclusion, which
  -- equals `cupCoeff` of the two inclusions (`a ⊗ b ↦ (a : A) ⊗ (b : B)`).
  unfold inf
  rw [cupH_map (QuotientGroup.mk' H) (A.quotientToInvariants H) (B.quotientToInvariants H)
    A B (Rep.ofHom (A.ρ.quotientToInvariants_lift H))
    (Rep.ofHom (B.ρ.quotientToInvariants_lift H)) p q α β]
  rw [cupHPairing_apply, ← ModuleCat.comp_apply, ← groupCohomology.map_comp]
  refine congrFun (congrArg _ ?_)
    (cupH (A.quotientToInvariants H) (B.quotientToInvariants H) p q α β)
  refine congrArg ModuleCat.Hom.hom
    (groupCohomology.map_congr (MonoidHom.id_comp _) ?_ (p + q))
  rw [invMul_comp_quotientToInvariants_lift]

end groupCohomology
