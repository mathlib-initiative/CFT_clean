/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.Herbrand

public import CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.Periodicity

public import CFT.RepresentationTheory.Homological.TateCohomology.Shapiro

/-!
# Cyclic: the Herbrand quotient `h(G, A)` and its multiplicativity

For `G` finite cyclic and a `G`-module `A`, the *Herbrand quotient* of `A` is
`h(G, A) = #Ĥ⁰(G,A) / #Ĥ⁻¹(G,A)`, defined when both Tate cohomology groups are
finite (`blueprint.tex` `cyclic:herbrand-def`).  This module wires the abstract
Herbrand quotient `groupCohomology.herbrandQuotient` (from `Herbrand.lean`) and the
cyclic Tate machinery (`Periodicity.lean`) into the cyclic-`G` statements of
`cyclic:herbrand-def-identity` and `cyclic:herbrand-mult`.

## Main declarations

* `groupCohomology.dEnd σ A` — the endomorphism `D = σ - 1` of the underlying abelian
  group of `A`.  -- blueprint.tex cyclic:herbrand-def-identity (`D = σ-1`)
* `groupCohomology.normEnd A` — the endomorphism `N_G = ∑_{g∈G} ρ g` (`Representation.norm`).
  -- blueprint.tex cyclic:herbrand-def-identity (`g = N_G`)
* `groupCohomology.herbrandG A` — the cyclic Herbrand quotient `h(G,A) ∈ ℚ`.
  -- blueprint.tex cyclic:herbrand-def
* `groupCohomology.HerbrandGDefined A` — the predicate "both Tate orders are finite".
* `groupCohomology.herbrandG_eq_herbrandQuotient` — the identity `h(G,A) = q_{D,N_G}(A)`.
  -- blueprint.tex cyclic:herbrand-def-identity
* `groupCohomology.herbrandG_mul` — multiplicativity `h(G,B) = h(G,A)·h(G,C)`.
  -- blueprint.tex cyclic:herbrand-mult (i)
* `groupCohomology.herbrandG_eq_one_of_finite` — `h(G,A) = 1` for finite `A`.
  -- blueprint.tex cyclic:herbrand-mult (ii) corollary
* `groupCohomology.herbrandG_coind` — `h(G, Coind_H^G A) = h(H, A)` for `H ≤ G`, via the
  Tate–Shapiro isomorphism `TateCohomology.tateSh` in degrees `0` and `-1`.

Proofs of the three theorems are deferred to the follow-up tasks `cyclic-8-1`
(identity), `cyclic-8-2` (multiplicativity) and `cyclic-8-3` (finite corollary).
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace groupCohomology

open TateCohomology

attribute [local instance] Fintype.ofFinite

variable {G : Type} [CommGroup G] [Finite G]

/-- The endomorphism `D = σ - 1` of the underlying abelian group of a `G`-module
`A`, i.e. `a ↦ σ • a - a`, as an additive group homomorphism.  This is the `f` of
the Herbrand pair `(D, N_G)`.
-- blueprint.tex cyclic:herbrand-def-identity (`D = σ-1`) -/
noncomputable def dEnd (σ : G) (A : Rep ℤ G) : A.V →+ A.V where
  toFun a := A.ρ σ a - a
  map_zero' := by rw [map_zero, sub_zero]
  map_add' x y := by rw [map_add]; abel

/-- The norm endomorphism `N_G = ∑_{g∈G} ρ g` of the underlying abelian group of
`A` (`Representation.norm`), as an additive group homomorphism.  This is the `g`
of the Herbrand pair `(D, N_G)`.
-- blueprint.tex cyclic:herbrand-def-identity (`g = N_G`) -/
noncomputable def normEnd (A : Rep ℤ G) : A.V →+ A.V :=
  ∑ g : G, (A.ρ g).toAddMonoidHom

/-- `normEnd A` evaluated at `x` is the finite sum `∑_{g∈G} ρ g x`.  (Unfolds the
finite sum of additive homs.  We avoid the term `Representation.norm A.ρ`, which
does not elaborate on `↑A` because of the `Module ℤ`-diamond
`AddCommGroup.toIntModule ↑A` vs `A.hV2`; only applications `A.ρ g x` of the
individual `A.hV2`-typed maps are used.) -/
theorem normEnd_apply (A : Rep ℤ G) (x : A.V) :
    normEnd A x = ∑ g : G, A.ρ g x := by
  rw [normEnd, AddMonoidHom.finsetSum_apply]
  simp only [LinearMap.toAddMonoidHom_coe]

omit [Finite G] in
/-- `dEnd σ A` evaluated at `x` is `ρ σ x - x`. -/
theorem dEnd_apply (σ : G) (A : Rep ℤ G) (x : A.V) :
    dEnd σ A x = A.ρ σ x - x := rfl

/-- The underlying `A.V`-value of the norm map `N_G : A_G → Aᴳ`
(`normCoinvariantsToInvariants`) on the class of `x` is `normEnd A x = ∑_g ρ g x`.
Both the norm map (via `Representation.norm A.ρ`) and `normEnd A` evaluate to the
finite sum `∑_{g∈G} ρ g x`; they differ only in whether the sum is taken in
`Module.End` or in `AddMonoidHom`, so their images (as subsets of `A.V`) agree.
Stated on the coercion to `A.V` to sidestep the `Module ℤ`-diamond on `↑A`. -/
theorem normCoinvariants_mk_coe (A : Rep ℤ G) (x : A.V) :
    ((TateCohomology.normCoinvariantsToInvariants A).hom
        (((Rep.coinvariantsMk ℤ G).app A).hom x) : A.V) = normEnd A x := by
  let : Module ℤ ↥A.ρ.invariants := A.ρ.invariants.module
  -- `mk ≫ N_G ≫ subtype = ofHom (∑_g ρ g)` as `ℤ`-linear maps `↑A → ↑A`.
  have hcomp : (Rep.coinvariantsMk ℤ G).app A ≫
        TateCohomology.normCoinvariantsToInvariants A ≫
        ModuleCat.ofHom A.ρ.invariants.subtype
      = ModuleCat.ofHom (Representation.norm A.ρ) := by
    ext y; rfl
  have key := congrArg (fun m => (ModuleCat.Hom.hom m) x) hcomp
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at key
  -- `key : ↑(N_G (mk x)) = (∑_g ρ g) x`.
  rw [normEnd_apply,
    show ((TateCohomology.normCoinvariantsToInvariants A).hom
          (((Rep.coinvariantsMk ℤ G).app A).hom x) : A.V) = Representation.norm A.ρ x from key,
    Representation.norm, LinearMap.coe_sum, Finset.sum_apply]

/-- `D ∘ N_G = 0`: the norm image is `G`-invariant, so `(σ - 1)` kills it.  (The
reindexing `∑_g ρ(σg) = ∑_g ρ g` is the content of `Representation.self_comp_norm`,
reproved here in additive-hom form to dodge the `Module ℤ`-diamond.)
-- blueprint.tex cyclic:herbrand-def-identity -/
theorem dEnd_comp_normEnd (σ : G) (A : Rep ℤ G) :
    (dEnd σ A).comp (normEnd A) = 0 := by
  ext x
  rw [AddMonoidHom.comp_apply, dEnd_apply, normEnd_apply, AddMonoidHom.zero_apply, map_sum,
    sub_eq_zero]
  exact Fintype.sum_bijective (σ * ·) (Group.mulLeft_bijective σ) _ _
    (fun i => by rw [map_mul]; rfl)

/-- `N_G ∘ D = 0`: the norm kills every `(σ - 1)a`.  (The reindexing
`∑_g ρ(gσ) = ∑_g ρ g` is the content of `Representation.norm_comp_self`,
reproved here in additive-hom form to dodge the `Module ℤ`-diamond.)
-- blueprint.tex cyclic:herbrand-def-identity -/
theorem normEnd_comp_dEnd (σ : G) (A : Rep ℤ G) :
    (normEnd A).comp (dEnd σ A) = 0 := by
  ext x
  rw [AddMonoidHom.comp_apply, dEnd_apply, map_sub, normEnd_apply, normEnd_apply,
    AddMonoidHom.zero_apply, sub_eq_zero]
  exact Fintype.sum_bijective (· * σ) (Group.mulRight_bijective σ) _ _
    (fun i => by rw [map_mul]; rfl)

/-! The card-bridging facts `#Ĥ⁰(G,A) = [ker D : im N_G]` and
`#Ĥ⁻¹(G,A) = [ker N_G : im D]` — turning the categorical Tate subquotients
(`cyclic_low_degree_H0` / `cyclic_low_degree_Hneg1`) into the abstract Herbrand
indices of the concrete pair `(D, N_G)` — are deferred to the child tasks
`cyclic-8-1-1` (degree `0`) and `cyclic-8-1-2` (degree `-1`). -/

/-- **Blueprint `cyclic:low-degree` (card form, degree 0):**
`#Ĥ⁰(G,A) = [ker D : im N_G] = herbrandIndex D N_G`, with `D = σ-1`,
`N_G = normEnd A`.  Combines the Tate identification
`Ĥ⁰(G,A) ≅ Aᴳ/N_G A = cokernel (tateH0Norm A)` (`cyclic_low_degree_H0`) with the
cyclic identification `Aᴳ = ker(σ-1)` (`cyclic_invariants_eq_ker`). -/
-- blueprint.tex cyclic:low-degree, cyclic:herbrand-def-identity
-- Length (~60 lines). Necessary here: it is the degree-0 twin of the Foundations pair
-- `tateCohomologyNegOneIsoKerNorm` + `natCard_ker_normCoinvariants_eq`, which do the same work for
-- degree `-1` in two declarations; Foundations has no degree-0 counterpart, so the cokernel
-- identification (`cokTate`) and the subgroup transport (`hRN`, `he`) live inline. The general
-- lemma to extract is a Foundations `natCard_coker_normCoinvariants_eq` (left for the Foundations
-- owners: adding it to `Tate.lean` is outside this port chunk). The strategy is direct (one
-- transported equivalence), not circular.
theorem natCard_tateCohomology_zero_eq (A : Rep ℤ G) (σ : G)
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    Nat.card (tateCohomology A 0)
      = herbrandIndex (dEnd σ A) (normEnd A) := by
  classical
  let : Module ℤ ↥A.ρ.invariants := A.ρ.invariants.module
  -- Membership bridge: `Aᴳ = ker(σ-1)` (cyclic), so `x ∈ Aᴳ ↔ x ∈ ker D`.
  have hmem : ∀ x : A.V, x ∈ A.ρ.invariants ↔ x ∈ (dEnd σ A).ker := by
    intro x
    rw [cyclic_invariants_eq_ker A.ρ σ hσ, AddMonoidHom.mem_ker, dEnd_apply]
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  -- The identity additive equivalence `Aᴳ ≃+ ker D` (same underlying set in `A.V`).
  let e : ↥A.ρ.invariants ≃+ ↥(dEnd σ A).ker :=
    { toFun := fun x => ⟨x.val, (hmem x.val).1 x.property⟩
      invFun := fun x => ⟨x.val, (hmem x.val).2 x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  -- Surjectivity of the quotient map `A.V ↠ A_G`.
  have hsurj := (ModuleCat.epi_iff_surjective
    ((Rep.coinvariantsMk ℤ G).app A)).1 inferInstance
  -- An element `w` of `Aᴳ` lies in the norm image iff `(w : A.V) ∈ range (normEnd A)`.
  have hRN : ∀ w : ↥A.ρ.invariants,
      w ∈ LinearMap.range (TateCohomology.normCoinvariantsToInvariants A).hom ↔
        (w : A.V) ∈ (normEnd A).range := by
    intro w
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨x, rfl⟩ := hsurj c
      exact ⟨x, by rw [← hc]; exact (normCoinvariants_mk_coe A x).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨((Rep.coinvariantsMk ℤ G).app A).hom x, by
        apply Subtype.ext
        rw [← hx]; exact normCoinvariants_mk_coe A x⟩
  -- `e` carries the norm-image subgroup onto `(range N_G).addSubgroupOf (ker D)`.
  have he : ((TateCohomology.normCoinvariantsToInvariants A).hom.range).toAddSubgroup.map e
      = (normEnd A).range.addSubgroupOf (dEnd σ A).ker := by
    ext y
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup,
      AddSubgroup.mem_addSubgroupOf]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hRN w).1 hw
    · intro hy
      exact ⟨⟨y.val, (hmem y.val).2 y.property⟩, (hRN _).2 hy, Subtype.ext rfl⟩
  -- The local cokernel identification `coker (tateH0Norm A) ≅ coker N_G`.
  have cokTate : CategoryTheory.Limits.cokernel (TateCohomology.tateH0Norm A) ≅
      CategoryTheory.Limits.cokernel (TateCohomology.normCoinvariantsToInvariants A) :=
    CategoryTheory.Limits.cokernelEpiComp
        (TateCohomology.normCoinvariantsToInvariants A ≫ (groupCohomology.H0Iso A).inv)
        (groupHomology.H0Iso A).hom ≪≫
      CategoryTheory.Limits.cokernel.mapIso _
        (TateCohomology.normCoinvariantsToInvariants A) (Iso.refl _)
        (groupCohomology.H0Iso A)
        (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.refl_hom,
          Category.id_comp])
  -- Assemble the cardinality chain as a single transported equivalence:
  -- `Ĥ⁰ ≅ coker (tateH0Norm) ≅ coker N_G ≅ Aᴳ/N_G A ≅ ker D / im N_G`.
  rw [herbrandIndex]
  exact Nat.card_congr
    ((TateCohomology.tateCohomologyIsoNormQuotient A).toLinearEquiv.toEquiv.trans
      (cokTate.toLinearEquiv.toEquiv.trans
        ((ModuleCat.cokernelIsoRangeQuotient
            (TateCohomology.normCoinvariantsToInvariants A)).toLinearEquiv.toEquiv.trans
          (QuotientAddGroup.congr _ _ e he).toEquiv)))

/-- **Blueprint `cyclic:low-degree` (card form, degree -1):**
`#Ĥ⁻¹(G,A) = [ker N_G : im D] = herbrandIndex N_G D`, with `D = σ-1`,
`N_G = normEnd A`.  Combines the Tate identification
`Ĥ⁻¹(G,A) ≅ ₙA/I_G A = kernel (tateH0Norm A)` (`cyclic_low_degree_Hneg1`) with the
cyclic identification `I_G A = (σ-1)A` (`cyclic_augSubmodule_eq_range`). -/
-- blueprint.tex cyclic:low-degree, cyclic:herbrand-def-identity
theorem natCard_tateCohomology_negOne_eq (A : Rep ℤ G) (σ : G)
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    Nat.card (tateCohomology A (-1))
      = herbrandIndex (normEnd A) (dEnd σ A) := by
  classical
  -- `∑_g ρ g = normEnd A` pointwise, with the `ℤ`-module instance pinned to `A.hV2`
  -- via `@` (the `Rep ℤ` diamond `AddCommGroup.toIntModule ↑A` vs `A.hV2` only bites
  -- at `k := ℤ`; so we never write the bare `A.ρ.norm`).
  have hnrmeq : ∀ y : A.V, @Representation.norm ℤ G A.V _ _ _ _ A.hV2 A.ρ y = normEnd A y := by
    intro y; rw [normEnd_apply]; simp [Representation.norm]
  -- Step 1: `#Ĥ⁻¹ = #(ker N_G)` (concrete-kernel Tate iso).
  -- Step 2: `#(ker N_G) = #(ker(normEnd) / im(dEnd))` (foundations Herbrand bridge);
  -- the norm/augmentation hypotheses are supplied inline so their expected types
  -- (with the module instance `A.hV2`) drive elaboration and dodge the `Rep ℤ` diamond.
  -- Step 3: that subquotient is exactly `herbrandIndex (normEnd A) (dEnd σ A)`.
  rw [Nat.card_congr
      (TateCohomology.tateCohomologyNegOneIsoKerNorm A).toLinearEquiv.toEquiv,
    TateCohomology.natCard_ker_normCoinvariants_eq A (normEnd A) (dEnd σ A)
      (fun y => (hnrmeq y).symm)
      (fun y => by
        rw [@cyclic_augSubmodule_eq_range G _ _ A.V _ A.hV2 A.ρ σ hσ]
        simp only [LinearMap.mem_range, AddMonoidHom.mem_range]
        constructor
        · rintro ⟨z, hz⟩
          exact ⟨z, by simpa [LinearMap.sub_apply] using (dEnd_apply σ A z).symm.trans hz⟩
        · rintro ⟨z, hz⟩
          exact ⟨z, by rw [dEnd_apply]; simpa [LinearMap.sub_apply] using hz⟩),
    herbrandIndex]

/-- The cyclic Herbrand quotient `h(G,A) = #Ĥ⁰(G,A) / #Ĥ⁻¹(G,A) ∈ ℚ`, defined
when both Tate cohomology groups are finite (see `HerbrandGDefined`).
-- blueprint.tex cyclic:herbrand-def -/
noncomputable def herbrandG (A : Rep ℤ G) : ℚ :=
  (Nat.card (tateCohomology A 0) : ℚ) /
    (Nat.card (tateCohomology A (-1)) : ℚ)

/-- `h(G,A)` is *defined* when both Tate cohomology groups `Ĥ⁰(G,A)` and
`Ĥ⁻¹(G,A)` are finite. -/
@[implicit_reducible]
def HerbrandGDefined (A : Rep ℤ G) : Prop :=
  Finite (tateCohomology A 0) ∧ Finite (tateCohomology A (-1))

/-- **Blueprint `cyclic:herbrand-def-identity`:** the cyclic Herbrand quotient is
the abstract Herbrand quotient of `A` with respect to the pair `(D, N_G)`,
`h(G,A) = q_{D,N_G}(A)`.  This is the identity of `cyclic:herbrand-def-identity`,
definitional once the low-degree identifications `Ĥ⁰ = ker D / im N_G` and
`Ĥ⁻¹ = ker N_G / im D` of `cyclic:low-degree` are in hand. -/
-- blueprint.tex cyclic:herbrand-def-identity
theorem herbrandG_eq_herbrandQuotient (A : Rep ℤ G) (σ : G)
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    herbrandG A = herbrandQuotient (dEnd σ A) (normEnd A) := by
  rw [herbrandG, herbrandQuotient, natCard_tateCohomology_zero_eq A σ hσ,
    natCard_tateCohomology_negOne_eq A σ hσ]

/-- The six vertices of the exact hexagon of `cyclic:hexagon`, indexed by `Fin 6`
in the cyclic order `Ĥ⁰(A), Ĥ⁰(B), Ĥ⁰(C), Ĥ⁻¹(A), Ĥ⁻¹(B), Ĥ⁻¹(C)`.  Packaging
them as a `Fin 6`-family lets `herbrandG_mul` feed the exact hexagon into the
abstract counting lemmas `finite_of_neighbours` / `card_prod_even_eq_card_prod_odd`.
-- blueprint.tex cyclic:hexagon (Prop.) -/
@[implicit_reducible]
private noncomputable def hexVertex {S : ShortComplex (Rep ℤ G)} (_hS : S.ShortExact) :
    Fin 6 → ModuleCat ℤ
  | 0 => tateCohomology S.X₁ 0
  | 1 => tateCohomology S.X₂ 0
  | 2 => tateCohomology S.X₃ 0
  | 3 => tateCohomology S.X₁ (-1)
  | 4 => tateCohomology S.X₂ (-1)
  | 5 => tateCohomology S.X₃ (-1)

/-- The six edge maps of the exact hexagon, as additive group homomorphisms
`↥(hexVertex hS i) →+ ↥(hexVertex hS (i+1))` (indices mod `6`).  These are the
underlying additive maps of `hexM1, hexM2, hexCorner, hexM4, hexM5, hexM6`.
-- blueprint.tex cyclic:hexagon (Prop.) -/
@[implicit_reducible]
private noncomputable def hexMap
    (χ : tateCohomology (𝟙_ (Rep ℤ G)) 2) (σ : G)
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (hχ : Submodule.span ℤ ({χ} : Set _) = ⊤)
    {S : ShortComplex (Rep ℤ G)} (hS : S.ShortExact) :
    ∀ i : Fin 6, ↥(hexVertex hS i) →+ ↥(hexVertex hS (i + 1))
  | 0 => (hexM1 hS).hom.toAddMonoidHom
  | 1 => (hexM2 hS).hom.toAddMonoidHom
  | 2 => (hexCorner χ σ hσ hχ hS).hom.toAddMonoidHom
  | 3 => (hexM4 hS).hom.toAddMonoidHom
  | 4 => (hexM5 hS).hom.toAddMonoidHom
  | 5 => (hexM6 hS).hom.toAddMonoidHom

/-- **Blueprint `cyclic:herbrand-mult` (i):** multiplicativity of the Herbrand
quotient.  For a short exact sequence `0 → A → B → C → 0` of `G`-modules,
whenever two of the three Herbrand quotients are defined so is the third, and
`h(G,B) = h(G,A) · h(G,C)`.  The proof folds the exact hexagon
(`cyclic:hexagon`) of finite abelian groups: exactness propagates finiteness to
the two remaining vertices, and the alternating-order identity of the resulting
finite exact sequence gives the product formula. -/
-- blueprint.tex cyclic:herbrand-mult (i)
-- Length (~50 lines). Necessary: the abstract counting lemmas (`finite_of_neighbours`,
-- `card_prod_even_eq_card_prod_odd`) carry the content; what remains is feeding the six exactness
-- facts in and the three two-of-three cases out, plus the `ℚ` arithmetic. The one general step
-- (exactness in `ModuleCat` ⇒ `range = ker` of the additive maps) was shortened to a rewrite by
-- Mathlib's `LinearMap.range_toAddSubgroup`/`ker_toAddSubgroup`. Not circular.
theorem herbrandG_mul (χ : tateCohomology (𝟙_ (Rep ℤ G)) 2) (σ : G)
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (hχ : Submodule.span ℤ ({χ} : Set _) = ⊤)
    {S : ShortComplex (Rep ℤ G)} (hS : S.ShortExact)
    (h2of3 : (HerbrandGDefined S.X₁ ∧ HerbrandGDefined S.X₂) ∨
      (HerbrandGDefined S.X₂ ∧ HerbrandGDefined S.X₃) ∨
      (HerbrandGDefined S.X₁ ∧ HerbrandGDefined S.X₃)) :
    HerbrandGDefined S.X₁ ∧ HerbrandGDefined S.X₂ ∧ HerbrandGDefined S.X₃ ∧
      herbrandG S.X₂ = herbrandG S.X₁ * herbrandG S.X₃ := by
  classical
  -- Convert `ShortComplex.Exact` in `ModuleCat ℤ` into `range = ker` of the
  -- underlying additive homs.
  have exact_rk : ∀ (S' : ShortComplex (ModuleCat ℤ)), S'.Exact →
      (S'.f.hom.toAddMonoidHom).range = (S'.g.hom.toAddMonoidHom).ker := fun S' h => by
    rw [← LinearMap.range_toAddSubgroup, ← LinearMap.ker_toAddSubgroup, h.moduleCat_range_eq_ker]
  -- The exact hexagon as a cyclic exact sequence: `range (fᵢ) = ker (f₍ᵢ₊₁₎)`.
  have hex : ∀ i : Fin 6,
      ((hexMap χ σ hσ hχ hS) i).range = ((hexMap χ σ hσ hχ hS) (i + 1)).ker := by
    intro i
    match i with
    | 0 => exact exact_rk _ (hexagon_exact_H0_B hS)
    | 1 => exact exact_rk _ (hexagon_exact_H0_C χ σ hσ hχ hS)
    | 2 => exact exact_rk _ (hexagon_exact_Hneg1_A χ σ hσ hχ hS)
    | 3 => exact exact_rk _ (hexagon_exact_Hneg1_B hS)
    | 4 => exact exact_rk _ (hexagon_exact_Hneg1_C hS)
    | 5 => exact exact_rk _ (hexagon_exact_H0_A hS)
  -- Finiteness propagation: whatever two-of-three arrangement holds, all six
  -- Tate groups are finite.
  obtain ⟨fin0, fin1, fin2, fin3, fin4, fin5⟩ :
      Finite (tateCohomology S.X₁ 0) ∧
      Finite (tateCohomology S.X₂ 0) ∧
      Finite (tateCohomology S.X₃ 0) ∧
      Finite (tateCohomology S.X₁ (-1)) ∧
      Finite (tateCohomology S.X₂ (-1)) ∧
      Finite (tateCohomology S.X₃ (-1)) := by
    rcases h2of3 with ⟨⟨d0, d3⟩, d1, d4⟩ | ⟨⟨d1, d4⟩, d2, d5⟩ | ⟨⟨d0, d3⟩, d2, d5⟩
    · exact ⟨d0, d1, @finite_of_neighbours _ _ (hexMap χ σ hσ hχ hS) hex 2 d1 d3,
        d3, d4, @finite_of_neighbours _ _ (hexMap χ σ hσ hχ hS) hex 5 d4 d0⟩
    · exact ⟨@finite_of_neighbours _ _ (hexMap χ σ hσ hχ hS) hex 0 d5 d1, d1, d2,
        @finite_of_neighbours _ _ (hexMap χ σ hσ hχ hS) hex 3 d2 d4, d4, d5⟩
    · exact ⟨d0, @finite_of_neighbours _ _ (hexMap χ σ hσ hχ hS) hex 1 d0 d2, d2,
        d3, @finite_of_neighbours _ _ (hexMap χ σ hσ hχ hS) hex 4 d3 d5, d5⟩
  -- Alternating-order identity, transported from the abstract lemma.
  have alt : Nat.card (tateCohomology S.X₁ 0)
        * Nat.card (tateCohomology S.X₃ 0)
        * Nat.card (tateCohomology S.X₂ (-1))
      = Nat.card (tateCohomology S.X₂ 0)
        * Nat.card (tateCohomology S.X₁ (-1))
        * Nat.card (tateCohomology S.X₃ (-1)) :=
    card_prod_even_eq_card_prod_odd (hexMap χ σ hσ hχ hS) hex
  refine ⟨⟨fin0, fin3⟩, ⟨fin1, fin4⟩, ⟨fin2, fin5⟩, ?_⟩
  -- Positivity of the denominators (finite nonempty groups).
  have hb : (Nat.card (tateCohomology S.X₁ (-1)) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := tateCohomology S.X₁ (-1))).ne'
  have hd : (Nat.card (tateCohomology S.X₂ (-1)) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := tateCohomology S.X₂ (-1))).ne'
  have hg : (Nat.card (tateCohomology S.X₃ (-1)) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := tateCohomology S.X₃ (-1))).ne'
  have altQ := congrArg (Nat.cast : ℕ → ℚ) alt
  push_cast at altQ
  rw [herbrandG, herbrandG, herbrandG]
  rw [div_mul_div_comm, div_eq_div_iff hd (mul_ne_zero hb hg)]
  linear_combination -altQ

/-- **Blueprint `cyclic:herbrand-mult` (ii) corollary:** `h(G,A) = 1` for every
*finite* `G`-module `A`.  This is `q_{D,N_G}(A) = 1` (the finite case of the
abstract Herbrand quotient, `herbrandQuotient_eq_one_of_finite`) transported
across the identity `h(G,A) = q_{D,N_G}(A)`. -/
-- blueprint.tex cyclic:herbrand-mult (ii) corollary
theorem herbrandG_eq_one_of_finite (A : Rep ℤ G) [Finite A.V] (σ : G)
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    herbrandG A = 1 := by
  rw [herbrandG_eq_herbrandQuotient A σ hσ]
  exact herbrandQuotient_eq_one_of_finite (dEnd_comp_normEnd σ A) (normEnd_comp_dEnd σ A)

/-- **Herbrand quotients of coinduced modules.**  For `G` finite cyclic, a subgroup `H ≤ G` and
an `H`-module `A` whose Herbrand quotient is defined, the Herbrand quotient of the coinduced
`G`-module `Coind_H^G A = Rep.coind H.subtype A` is defined and equals `h(H, A)`.  The
Tate–Shapiro isomorphisms `TateCohomology.tateSh H A n : Ĥⁿ(G, Coind_H^G A) ≅ Ĥⁿ(H, A)` in
degrees `n = 0` and `n = -1` identify the two Tate groups entering each quotient
(Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, (1.7.4) and the remark after (1.6.4)).
Cyclicity of `G` is not used by the proof; it is the setting in which `herbrandG` is the Herbrand
quotient. -/
theorem herbrandG_coind [IsCyclic G] (H : Subgroup G) (A : Rep ℤ H) (hA : HerbrandGDefined A) :
    HerbrandGDefined (Rep.coind H.subtype A) ∧ herbrandG (Rep.coind H.subtype A) = herbrandG A := by
  have e : ∀ n : ℤ, ↥(tateCohomology (Rep.coind H.subtype A) n) ≃ ↥(tateCohomology A n) :=
    fun n => (tateSh H A n).toLinearEquiv.toEquiv
  obtain ⟨h0, h1⟩ := hA
  refine ⟨⟨Finite.of_equiv _ (e 0).symm, Finite.of_equiv _ (e (-1)).symm⟩, ?_⟩
  rw [herbrandG, herbrandG, Nat.card_congr (e 0), Nat.card_congr (e (-1))]

end groupCohomology
