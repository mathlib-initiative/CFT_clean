/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.InflationRestriction
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images

/-!
# Foundations: group-functoriality of inflation and the recursive inflation kernel

The `FunctorialKerInflation` section of `InflationRestriction.lean` makes the
inflation kernel `A ↦ ker (inf A H n)` and the whole recursion short exact
sequence natural in the **coefficient** `A`, over a *fixed* ambient group `G` and
normal subgroup `H`.  The profinite layer transport (task
`triviality-2-3-1-1-1-3-1-1-1-3-2-2-2-1`) instead needs the recursion engine to be
functorial in the **ambient group** along quotient surjections `q : G₂ ↠ G₁`
carrying `H₂ ↦ H₁`.

This module supplies the abstract group-functorial naturality, starting with the
naturality of inflation itself along such a surjection.
-/

universe u

open CategoryTheory CategoryTheory.Limits Rep Representation

namespace CFT.Foundations

section GroupChangeInflation

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]

/-- The quotient surjection `G₂ ⧸ H₂ →* G₁ ⧸ H₁` induced by a group homomorphism
`q : G₂ →* G₁` that carries `H₂` into `H₁` (i.e. `H₂ ≤ H₁.comap q`).  Thin wrapper
over `QuotientGroup.map`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — induced quotient map q̄
noncomputable abbrev quotMap (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) : G₂ ⧸ H₂ →* G₁ ⧸ H₁ :=
  QuotientGroup.map H₂ H₁ q h

/-- The submodule containment `A^{H₁} ≤ (Res q A)^{H₂}` inside `A.V`, valid when
`q` carries `H₂` into `H₁` (`h : H₂ ≤ H₁.comap q`): an `H₁`-invariant vector is a
fortiori invariant under `q(H₂) ⊆ H₁`, and the `Res q A` action of `s ∈ H₂` is the
`A` action of `q s`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient containment A^{H₁} ⊆ (Res q A)^{H₂}
lemma invariants_le_resInvariants (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    Representation.invariants (A.ρ.comp H₁.subtype) ≤
      Representation.invariants ((Rep.res q A).ρ.comp H₂.subtype) := by
  intro x hx s
  -- `s : H₂`; `(Res q A).ρ s = A.ρ (q s)` and `q s ∈ H₁`, so `hx ⟨q s, _⟩`.
  simpa using hx ⟨q s.1, h s.2⟩

set_option synthInstance.maxHeartbeats 400000 in
-- The nested `res`/`quotientToInvariants` layers make instance search in the
-- `IsTrivial` obligation of `Rep.ofHom` heavy; raise the synthesis budget.
/-- The coefficient morphism of the inflation naturality square along `q`:
`Res q̄ (A^{H₁}) ⟶ (Res q A)^{H₂}`, the inclusion of invariant submodules of `A.V`
(identity on underlying vectors). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient morphism of inf-naturality along q
noncomputable def quotInvariantsChange (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    Rep.res (quotMap q H₂ H₁ h) (A.quotientToInvariants H₁) ⟶
      (Rep.res q A).quotientToInvariants H₂ :=
  Rep.ofHom
    ⟨Submodule.inclusion (invariants_le_resInvariants q H₂ H₁ h A),
      fun g => QuotientGroup.induction_on g fun g => by
        refine LinearMap.ext fun x => Subtype.ext ?_
        change A.ρ (q g) (x : A.V) = A.ρ (q g) (x : A.V)
        rfl⟩

@[simp] lemma quotInvariantsChange_hom_apply (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁)
    (x : Representation.invariants (A.ρ.comp H₁.subtype)) :
    (quotInvariantsChange q H₂ H₁ h A).hom x = Submodule.inclusion
      (invariants_le_resInvariants q H₂ H₁ h A) x := rfl

/-- The induced quotient map `q̄` is compatible with the two quotient projections:
`q̄ ∘ mk'_{H₂} = mk'_{H₁} ∘ q` as monoid homs `G₂ →* G₁ ⧸ H₁`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — quotient-map compatibility for q̄
lemma quotMap_comp_mk' (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) :
    (quotMap q H₂ H₁ h).comp (QuotientGroup.mk' H₂) = (QuotientGroup.mk' H₁).comp q := by
  ext g
  rfl

/-- **Group-functorial naturality of inflation along a quotient surjection.**

For `q : G₂ →* G₁` carrying `H₂` into `H₁` (`h : H₂ ≤ H₁.comap q`), the
inflation maps over `G₁` and `G₂` intertwine the change-of-group maps
`groupCohomology.map q̄ (…)` (on the `Aᴴ` coefficients) and
`groupCohomology.map q (𝟙)` (on `A`):
```
Hⁿ(G₁/H₁, A^{H₁}) --inf--> Hⁿ(G₁, A)
     | map q̄                  | map q
     v                        v
Hⁿ(G₂/H₂, (Res q A)^{H₂}) --inf--> Hⁿ(G₂, Res q A)
```
Both composites unfold, via `groupCohomology.map_comp`, to the map induced by the
monoid hom `mk'_{H₁} ∘ q = q̄ ∘ mk'_{H₂} : G₂ →* G₁/H₁` and the coefficient inclusion
`A^{H₁} ↪ A` (identity on underlying vectors), so the square commutes by
`map_hom_congr`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality of inflation along q : G₂ ↠ G₁
theorem inf_change_of_group (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (n : ℕ) :
    groupCohomology.map (quotMap q H₂ H₁ h) (quotInvariantsChange q H₂ H₁ h A) n
        ≫ inf (Rep.res q A) H₂ n
      = inf A H₁ n ≫ groupCohomology.map q (𝟙 (Rep.res q A)) n := by
  rw [inf, inf, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine map_hom_congr (quotMap_comp_mk' q H₂ H₁ h) _ _ ?_ n
  ext x
  rfl

end GroupChangeInflation

section GroupChangeKerInflation

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]

set_option backward.isDefEq.respectTransparency false in
/-- **Group-functorial change-of-group map on the inflation kernel.**

For `q : G₂ →* G₁` carrying `H₂` into `H₁` (`h : H₂ ≤ H₁.comap q`), the naturality
square `inf_change_of_group` induces, via `kernel.map`, a change-of-group map
between the two inflation-kernel objects
`(kerInflationFunctor H₁ n).obj A = kernel (inf A H₁ n)` over `G₁` and
`(kerInflationFunctor H₂ n).obj (Res q A) = kernel (inf (Res q A) H₂ n)` over `G₂`.

This is the ambient-group transition map of the degree-`n` inflation-kernel
diagram: for the profinite layer transport (`q = G⧸V₁ ↠ G⧸V₂`) it supplies the
transition map on the middle/left kernel legs of the recursion SES.  Naturality in
`A` (as a natural transformation of the `kerInflationFunctor`s pre/post-composed
with `Rep.res q`) and the full recursion-engine compatibility are the remaining
parts of deliverables 2–3 of this task. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group map on ker(inf) along q
noncomputable def kerInflationFunctorChange (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁)
    (n : ℕ) :
    (kerInflationFunctor (k := k) H₁ n).obj A ⟶
      (kerInflationFunctor (k := k) H₂ n).obj (Rep.res q A) :=
  kernel.map (inf A H₁ n) (inf (Rep.res q A) H₂ n)
    (groupCohomology.map (quotMap q H₂ H₁ h) (quotInvariantsChange q H₂ H₁ h A) n)
    (groupCohomology.map q (𝟙 (Rep.res q A)) n)
    (inf_change_of_group q H₂ H₁ h A n).symm

set_option backward.isDefEq.respectTransparency false in
/-- The change-of-group map on `ker(inf)` is compatible with the kernel
inclusions `kernel.ι` (which land in the invariants cohomology `Hⁿ(G/H, Aᴴ)`):
composing with the codomain inclusion recovers the domain inclusion followed by
the change-of-group map `map q̄ (quotInvariantsChange)` on the invariants
cohomology.  This is `kernel.lift_ι` for the `kernel.map` defining
`kerInflationFunctorChange`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — ker(inf) change-of-group vs. kernel.ι
@[reassoc] lemma kerInflationFunctorChange_comp_ι (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁)
    (n : ℕ) :
    kerInflationFunctorChange q H₂ H₁ h A n ≫ kernel.ι (inf (Rep.res q A) H₂ n)
      = kernel.ι (inf A H₁ n)
        ≫ groupCohomology.map (quotMap q H₂ H₁ h) (quotInvariantsChange q H₂ H₁ h A) n := by
  simp [kerInflationFunctorChange, kernel.map]

set_option backward.isDefEq.respectTransparency false in
/-- **Identity law (group-functoriality) for the inflation-kernel change map.**

At the identity quotient surjection `q = 𝟙 G` (so `Res (𝟙) A = A` definitionally) the
change-of-group map `kerInflationFunctorChange` is the identity.  Mirrors
`groupCohomology.map_id` / `kerInflationFunctor.map_id`: reduce via `cancel_mono (kernel.ι …)`
and `kerInflationFunctorChange_comp_ι` to the `groupCohomology.map` identity law on the
invariants cohomology (using `map_hom_congr` for `quotMap (𝟙) = 𝟙` and
`quotInvariantsChange (𝟙) = 𝟙` on underlying vectors). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — identity law for ker(inf) change-of-group
theorem kerInflationFunctorChange_change_id (H : Subgroup G₁) [H.Normal]
    (h : H ≤ H.comap (MonoidHom.id G₁)) (A : Rep k G₁) (n : ℕ) :
    kerInflationFunctorChange (MonoidHom.id G₁) H H h A n = 𝟙 _ := by
  have hmap : groupCohomology.map (quotMap (MonoidHom.id G₁) H H h)
      (quotInvariantsChange (MonoidHom.id G₁) H H h A) n
      = groupCohomology.map (MonoidHom.id (G₁ ⧸ H)) (𝟙 (A.quotientToInvariants H)) n := by
    refine map_hom_congr ?_ _ _ ?_ n
    · ext g; rfl
    · ext x; rfl
  refine (cancel_mono (kernel.ι (inf (Rep.res (MonoidHom.id G₁) A) H n))).1 ?_
  refine (kerInflationFunctorChange_comp_ι (MonoidHom.id G₁) H H h A n).trans ?_
  rw [hmap, groupCohomology.map_id, Category.comp_id]
  exact (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Composition law (contravariant group-functoriality) for the inflation-kernel change
map.**  For a composable pair `q₁ : G₃ →* G₂`, `q₂ : G₂ →* G₁` carrying
`H₃ ≤ H₂ ≤ H₁` (`h₂₃ : H₂ ≤ H₁.comap q₂`, `h₁₂ : H₃ ≤ H₂.comap q₁`) the change map at
`q₂ ∘ q₁` factors as the change map at `q₂` followed by the change map at `q₁`
(at coefficient `Res q₂ A`); note `Res (q₂ ∘ q₁) A = Res q₁ (Res q₂ A)` definitionally.
Mirrors `groupCohomology.map_comp`: reduce via `cancel_mono (kernel.ι …)` to the
`groupCohomology.map` composition law on the invariants cohomology. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — composition law for ker(inf) change-of-group
theorem kerInflationFunctorChange_change_comp {G₃ : Type u} [Group G₃]
    (q₂ : G₂ →* G₁) (q₁ : G₃ →* G₂)
    (H₃ : Subgroup G₃) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₃.Normal] [H₂.Normal] [H₁.Normal]
    (h₂₃ : H₂ ≤ H₁.comap q₂) (h₁₂ : H₃ ≤ H₂.comap q₁)
    (h₁₃ : H₃ ≤ H₁.comap (q₂.comp q₁)) (A : Rep k G₁) (n : ℕ) :
    kerInflationFunctorChange (q₂.comp q₁) H₃ H₁ h₁₃ A n
      = kerInflationFunctorChange q₂ H₂ H₁ h₂₃ A n
        ≫ kerInflationFunctorChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A) n := by
  have hmap : groupCohomology.map (quotMap (q₂.comp q₁) H₃ H₁ h₁₃)
        (quotInvariantsChange (q₂.comp q₁) H₃ H₁ h₁₃ A) n
      = groupCohomology.map (quotMap q₂ H₂ H₁ h₂₃) (quotInvariantsChange q₂ H₂ H₁ h₂₃ A) n
        ≫ groupCohomology.map (quotMap q₁ H₃ H₂ h₁₂)
            (quotInvariantsChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)) n := by
    rw [← groupCohomology.map_comp]
    refine map_hom_congr ?_ _ _ ?_ n
    · ext g; rfl
    · ext x; rfl
  refine (cancel_mono (kernel.ι (inf (Rep.res (q₂.comp q₁) A) H₃ n))).1 ?_
  refine (kerInflationFunctorChange_comp_ι (q₂.comp q₁) H₃ H₁ h₁₃ A n).trans ?_
  rw [hmap]
  refine Eq.symm ?_
  calc (kerInflationFunctorChange q₂ H₂ H₁ h₂₃ A n
          ≫ kerInflationFunctorChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A) n)
        ≫ kernel.ι (inf (Rep.res (q₂.comp q₁) A) H₃ n)
      = kerInflationFunctorChange q₂ H₂ H₁ h₂₃ A n
          ≫ (kerInflationFunctorChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A) n
            ≫ kernel.ι (inf (Rep.res (q₂.comp q₁) A) H₃ n)) := Category.assoc _ _ _
    _ = kerInflationFunctorChange q₂ H₂ H₁ h₂₃ A n
          ≫ (kernel.ι (inf (Rep.res q₂ A) H₂ n)
            ≫ groupCohomology.map (quotMap q₁ H₃ H₂ h₁₂)
                (quotInvariantsChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)) n) :=
        congrArg (kerInflationFunctorChange q₂ H₂ H₁ h₂₃ A n ≫ ·)
          (kerInflationFunctorChange_comp_ι q₁ H₃ H₂ h₁₂ (Rep.res q₂ A) n)
    _ = (kerInflationFunctorChange q₂ H₂ H₁ h₂₃ A n
          ≫ kernel.ι (inf (Rep.res q₂ A) H₂ n))
            ≫ groupCohomology.map (quotMap q₁ H₃ H₂ h₁₂)
                (quotInvariantsChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)) n :=
        (Category.assoc _ _ _).symm
    _ = (kernel.ι (inf A H₁ n)
          ≫ groupCohomology.map (quotMap q₂ H₂ H₁ h₂₃) (quotInvariantsChange q₂ H₂ H₁ h₂₃ A) n)
            ≫ groupCohomology.map (quotMap q₁ H₃ H₂ h₁₂)
                (quotInvariantsChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)) n :=
        congrArg (· ≫ groupCohomology.map (quotMap q₁ H₃ H₂ h₁₂)
                (quotInvariantsChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)) n)
          (kerInflationFunctorChange_comp_ι q₂ H₂ H₁ h₂₃ A n)
    _ = kernel.ι (inf A H₁ n)
          ≫ (groupCohomology.map (quotMap q₂ H₂ H₁ h₂₃) (quotInvariantsChange q₂ H₂ H₁ h₂₃ A) n
            ≫ groupCohomology.map (quotMap q₁ H₃ H₂ h₁₂)
                (quotInvariantsChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)) n) := Category.assoc _ _ _

-- `respectTransparency false`: `(kerInflationFunctor H₂ n).obj (Rep.res q B)` is only defeq
-- (not syntactically equal) to `kernel (inf (Rep.res q B) H₂ n)`, so the `cancel_mono (kernel.ι …)`
-- reduction needs the reduced-transparency setting to build a type-correct proof term.
set_option backward.isDefEq.respectTransparency false in
/-- **Coefficient-naturality of the inflation-kernel change map in the module argument.**

For `ψ : A ⟶ B` in `Rep k G₁` the change map `kerInflationFunctorChange q H₂ H₁ h` is
natural in the coefficient: the functoriality maps of `kerInflationFunctor H₁` (over
`G₁`) and `kerInflationFunctor H₂` (over `G₂`, pulled back along `q`) intertwine the
change maps at `A` and `B`.  Reduce via `cancel_mono (kernel.ι …)`,
`kerInflationFunctorChange_comp_ι` and `kerInflationFunctor_map_comp_ι` to the
coefficient-naturality of `groupCohomology.map` (`groupCohomology.map_comp` +
`map_hom_congr`) on the invariants cohomology, mirroring the structure of
`kerInflationFunctorChange_comp_ι`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient-naturality of ker(inf) change map
@[reassoc] lemma kerInflationFunctorChange_naturality (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) {A B : Rep k G₁}
    (ψ : A ⟶ B) (n : ℕ) :
    (kerInflationFunctor (k := k) H₁ n).map ψ ≫ kerInflationFunctorChange q H₂ H₁ h B n
      = kerInflationFunctorChange q H₂ H₁ h A n
        ≫ (kerInflationFunctor (k := k) H₂ n).map ((Rep.resFunctor q).map ψ) := by
  refine (cancel_mono (kernel.ι (inf (Rep.res q B) H₂ n))).1 ?_
  rw [Category.assoc, Category.assoc,
      kerInflationFunctorChange_comp_ι q H₂ H₁ h B n,
      kerInflationFunctor_map_comp_ι H₂ n ((Rep.resFunctor q).map ψ),
      ← Category.assoc, kerInflationFunctor_map_comp_ι H₁ n ψ,
      kerInflationFunctorChange_comp_ι_assoc q H₂ H₁ h A n]
  simp only [Category.assoc]
  -- Both sides are now `kernel.ι (inf A H₁ n) ≫ <middle>`; discharge the middle equality
  -- on the invariants cohomology.
  refine congrArg (kernel.ι (inf A H₁ n) ≫ ·) ?_
  simp only [Functor.comp_map, groupCohomology.functor_map]
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine map_hom_congr (by ext g; rfl) _ _ ?_ n
  ext x
  rfl

end GroupChangeKerInflation

section GroupChangeShiftUp

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]

/-- **Pullback of induced modules along a group homomorphism.**

For `q : G₂ →* G₁` and a `G₁`-module `A`, restricting `Ind_{G₁}(A) = Map(G₁, A)`
to `G₂` along `q` and then pulling functions back along `q` (`x ↦ x ∘ q`) lands
in `Ind_{G₂}(Res q A) = Map(G₂, A)`.  This map is `G₂`-equivariant: on
`Res q (Ind_{G₁} A)` the action of `g` is `(g·x)(τ) = (q g)·x((q g)⁻¹τ)`, and
since `q` is a homomorphism `(q g)⁻¹·(q τ) = q(g⁻¹τ)`, pulling back intertwines
the two `Ind`-actions. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — Ind change-of-group pullback along q
noncomputable def indChange (q : G₂ →* G₁) (A : Rep k G₁) :
    Rep.res q (ind A) ⟶ ind (Rep.res q A) :=
  Rep.ofHom <| (LinearMap.funLeft k A ⇑q).intertwiningMap_of_isIntertwiningMap
    (Rep.res q (ind A)).ρ (indRep (Rep.res q A)) (by
      intro g x
      funext τ
      change A.ρ (q g) (x ((q g)⁻¹ * q τ)) = A.ρ (q g) (x (q (g⁻¹ * τ)))
      rw [map_mul, map_inv])

@[simp] lemma indChange_hom_apply (q : G₂ →* G₁) (A : Rep k G₁) (x : G₁ → A) (τ : G₂) :
    (indChange q A).hom x τ = x (q τ) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Compatibility of the constant-inclusion with the `Ind` pullback along `q`.**

Restricting the `G₁`-constant-inclusion `shiftUpHom_{G₁} A : A ↪ Ind_{G₁}(A)` to
`G₂` and pulling back along `q` recovers the `G₂`-constant-inclusion
`shiftUpHom_{G₂}(Res q A)`, since both send `a` to the constant function `a`
(the pullback of a constant function along `q` is the constant function). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shiftUpHom vs. Ind pullback along q
lemma shiftUpHom_indChange (q : G₂ →* G₁) (A : Rep k G₁) :
    (Rep.resFunctor q).map (shiftUpHom A) ≫ indChange q A
      = shiftUpHom (Rep.res q A) := by
  apply Rep.hom_ext
  ext a
  funext τ
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Group-functorial change-of-group map on the positive dimension shift.**

For `q : G₂ →* G₁`, the `Ind`-pullback `indChange q A` and the
constant-inclusion compatibility `shiftUpHom_indChange` induce a natural map on
the first dimension shifts
`Res q (shiftUp_{G₁} A) ⟶ shiftUp_{G₂}(Res q A)`.

Because `shiftUp A = coker(shiftUpHom A)` and restriction `Rep.resFunctor q` is
exact (`preservesFiniteColimits_resFunctor`), `Res q (shiftUp_{G₁} A)` is the
cokernel of `Res q (shiftUpHom_{G₁} A)` (`PreservesCokernel.iso`); the induced
map is then `cokernel.map` along the identity coefficient leg and `indChange` on
the `Ind` leg, using `shiftUpHom_indChange` for the commuting square.  This is
the comparison the profinite recursion's *right* (shifted, degree-dropped) leg
needs: it composes with `kerInflationFunctorChange` at coefficient
`shiftUp_{G₁} A` to land in `(kerInflationFunctor H₂ …).obj (shiftUp_{G₂}(Res q A))`,
matching the shifted layer inflation-kernel diagram.  A natural *map* (not
necessarily iso) is exactly what the layer transition maps require. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shiftUp change-of-group along q
noncomputable def shiftUpChange (q : G₂ →* G₁) (A : Rep k G₁) :
    Rep.res q (shiftUp A) ⟶ shiftUp (Rep.res q A) :=
  (PreservesCokernel.iso (Rep.resFunctor q) (shiftUpHom A)).hom ≫
    cokernel.map ((Rep.resFunctor q).map (shiftUpHom A)) (shiftUpHom (Rep.res q A))
      (𝟙 _) (indChange q A) (by rw [Category.id_comp]; exact shiftUpHom_indChange q A)

set_option backward.isDefEq.respectTransparency false in
/-- The `shiftUp` change-of-group map is compatible with the cokernel projections
`cokernel.π (shiftUpHom ·)` (`= shiftUpMap`-style ladder): restricting the
`G₁`-projection and following with `shiftUpChange` equals the `Ind`-pullback
followed by the `G₂`-projection.  Proved from `PreservesCokernel.π_iso_hom` and
`cokernel.π_map`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shiftUpChange vs. cokernel.π
@[reassoc] lemma cokernelπ_shiftUpChange (q : G₂ →* G₁) (A : Rep k G₁) :
    (Rep.resFunctor q).map (cokernel.π (shiftUpHom A)) ≫ shiftUpChange q A
      = indChange q A ≫ cokernel.π (shiftUpHom (Rep.res q A)) := by
  rw [shiftUpChange]
  erw [PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc]

set_option backward.isDefEq.respectTransparency false in
/-- **Identity law for the `Ind` change-of-group pullback.**  At `q = 𝟙 G` (so
`Res (𝟙) (Ind A) = Ind A` and `Ind (Res (𝟙) A) = Ind A` definitionally) the pullback
`indChange` is the identity: `x ↦ (τ ↦ x (𝟙 τ)) = x`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — identity law for indChange
theorem indChange_id (A : Rep k G₁) : indChange (MonoidHom.id G₁) A = 𝟙 (ind A) := by
  apply Rep.hom_ext; ext x; funext τ; rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Composition law for the `Ind` change-of-group pullback.**  For `q₂ : G₂ →* G₁`,
`q₁ : G₃ →* G₂` the pullback at `q₂ ∘ q₁` factors as the `Res q₁`-image of the pullback at
`q₂` followed by the pullback at `q₁`; both send `x` to `τ ↦ x (q₂ (q₁ τ))`.  (Contravariant
group-functoriality.) -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — composition law for indChange
theorem indChange_comp {G₃ : Type u} [Group G₃] (q₂ : G₂ →* G₁) (q₁ : G₃ →* G₂) (A : Rep k G₁) :
    indChange (q₂.comp q₁) A
      = (Rep.resFunctor q₁).map (indChange q₂ A) ≫ indChange q₁ (Rep.res q₂ A) := by
  apply Rep.hom_ext; ext x; funext τ; rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Identity law for the dimension-shift change-of-group map.**  At `q = 𝟙 G` the
map `shiftUpChange` is the identity.  Cancel the cokernel epi
`(Res (𝟙)) (cokernel.π (shiftUpHom A))` and use `cokernelπ_shiftUpChange` together with
`indChange_id`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — identity law for shiftUpChange
theorem shiftUpChange_id (A : Rep k G₁) : shiftUpChange (MonoidHom.id G₁) A = 𝟙 (shiftUp A) := by
  have : (Rep.resFunctor (k := k) (MonoidHom.id G₁)).PreservesEpimorphisms :=
    preservesEpimorphisms_of_preservesColimitsOfShape _
  have : Epi ((Rep.resFunctor (MonoidHom.id G₁)).map (cokernel.π (shiftUpHom A))) :=
    (Rep.resFunctor (MonoidHom.id G₁)).map_epi _
  refine (cancel_epi ((Rep.resFunctor (MonoidHom.id G₁)).map (cokernel.π (shiftUpHom A)))).1 ?_
  rw [cokernelπ_shiftUpChange, indChange_id]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Composition law for the dimension-shift change-of-group map.**  For `q₂ : G₂ →* G₁`,
`q₁ : G₃ →* G₂` the map at `q₂ ∘ q₁` factors as the `Res q₁`-image of the map at `q₂`
followed by the map at `q₁` (at coefficient `Res q₂ A`).  Both are the induced maps on the
cokernel `shiftUp = coker(shiftUpHom)`, so this follows from `indChange_comp` and the
cokernel-projection compatibility `cokernelπ_shiftUpChange`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — composition law for shiftUpChange
theorem shiftUpChange_comp {G₃ : Type u} [Group G₃] (q₂ : G₂ →* G₁) (q₁ : G₃ →* G₂) (A : Rep k G₁) :
    shiftUpChange (q₂.comp q₁) A
      = (Rep.resFunctor q₁).map (shiftUpChange q₂ A) ≫ shiftUpChange q₁ (Rep.res q₂ A) := by
  -- Cancel the cokernel epi `(Res (q₂∘q₁)) (cokernel.π (shiftUpHom A))`, as in `shiftUpChange_id`.
  have : (Rep.resFunctor (k := k) (q₂.comp q₁)).PreservesEpimorphisms :=
    preservesEpimorphisms_of_preservesColimitsOfShape _
  have : Epi ((Rep.resFunctor (q₂.comp q₁)).map (cokernel.π (shiftUpHom A))) :=
    (Rep.resFunctor (q₂.comp q₁)).map_epi _
  refine (cancel_epi ((Rep.resFunctor (q₂.comp q₁)).map (cokernel.π (shiftUpHom A)))).1 ?_
  -- LHS: `π ≫ shiftUpChange (q₂∘q₁)` collapses via `cokernelπ_shiftUpChange` + `indChange_comp`.
  rw [cokernelπ_shiftUpChange, indChange_comp]
  -- RHS: view the leading `(Res (q₂∘q₁)) (π)` as `(Res q₁) ((Res q₂) (π))` (defeq: `resFunctor`
  -- composes and `Rep.res (q₂∘q₁) A = Rep.res q₁ (Rep.res q₂ A)`), then peel with
  -- `Functor.map_comp` and `cokernelπ_shiftUpChange` at `q₂` and `q₁`.
  change (Rep.resFunctor q₁).map (indChange q₂ A) ≫ indChange q₁ (Rep.res q₂ A)
        ≫ cokernel.π (shiftUpHom (Rep.res q₁ (Rep.res q₂ A)))
      = (Rep.resFunctor q₁).map ((Rep.resFunctor q₂).map (cokernel.π (shiftUpHom A)))
        ≫ (Rep.resFunctor q₁).map (shiftUpChange q₂ A) ≫ shiftUpChange q₁ (Rep.res q₂ A)
  -- Rebuild the RHS' `(resFunctor q₁)`-image of the `q₂` cokernel-projection compatibility,
  -- staying in `shiftUp`-typed morphisms so no `cokernel`-vs-`shiftUp` object mismatch arises.
  have hInner : (Rep.resFunctor q₁).map ((Rep.resFunctor q₂).map (cokernel.π (shiftUpHom A)))
        ≫ (Rep.resFunctor q₁).map (shiftUpChange q₂ A)
      = (Rep.resFunctor q₁).map (indChange q₂ A)
        ≫ (Rep.resFunctor q₁).map (cokernel.π (shiftUpHom (Rep.res q₂ A))) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (Rep.resFunctor q₁).map (cokernelπ_shiftUpChange q₂ A)
  rw [← Category.assoc
      ((Rep.resFunctor q₁).map ((Rep.resFunctor q₂).map (cokernel.π (shiftUpHom A))))
      ((Rep.resFunctor q₁).map (shiftUpChange q₂ A)),
    hInner]
  -- Finish in term mode: `Category.assoc` + `cokernelπ_shiftUpChange q₁` peel the trailing
  -- `map(cokernel.π) ≫ shiftUpChange q₁` seam, whose `cokernel`/`shiftUp` object join `rw`
  -- cannot bridge under the reduced transparency but term elaboration checks defeq freely.
  exact ((Category.assoc _ _ _).trans (congrArg
    (fun t => (Rep.resFunctor q₁).map (indChange q₂ A) ≫ t)
    (cokernelπ_shiftUpChange q₁ (Rep.res q₂ A)))).symm

/-- **Coefficient-naturality of the `Ind`-pullback change map `indChange`.**  For
`φ : M ⟶ N` over `G₁`, the square relating `indChange q` at `M` and `N` commutes:
both composites send `x : G₁ → M` to `τ ↦ φ (x (q τ))`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality of indChange in the coefficient
lemma indChange_naturality (q : G₂ →* G₁) {M N : Rep k G₁} (φ : M ⟶ N) :
    (Rep.resFunctor q).map (indMap φ) ≫ indChange q N
      = indChange q M ≫ indMap ((Rep.resFunctor q).map φ) := by
  apply Rep.hom_ext
  ext x
  funext τ
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Coefficient-naturality of the dimension-shift change map `shiftUpChange`.**
For `φ : M ⟶ N` over `G₁`, restricting the `shiftUp`-functoriality image of `φ`
along `q` and following with `shiftUpChange q N` equals `shiftUpChange q M`
followed by the `shiftUp`-functoriality image of the restricted morphism.  Reduce
by cancelling the cokernel epi `(Res q)(cokernel.π (shiftUpHom M))` and applying
the cokernel-projection ladders `cokernelπ_shiftUpMap`/`cokernelπ_shiftUpChange`
together with `indChange_naturality`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality of shiftUpChange in the coefficient
theorem shiftUpChange_naturality (q : G₂ →* G₁) {M N : Rep k G₁} (φ : M ⟶ N) :
    (Rep.resFunctor q).map (shiftUpMap φ) ≫ shiftUpChange q N
      = shiftUpChange q M ≫ shiftUpMap ((Rep.resFunctor q).map φ) := by
  have : (Rep.resFunctor (k := k) q).PreservesEpimorphisms :=
    preservesEpimorphisms_of_preservesColimitsOfShape _
  have : Epi ((Rep.resFunctor q).map (cokernel.π (shiftUpHom M))) :=
    (Rep.resFunctor q).map_epi _
  refine (cancel_epi ((Rep.resFunctor q).map (cokernel.π (shiftUpHom M)))).1 ?_
  have hLM := cokernelπ_shiftUpMap (A := M) (B := N) φ
  have hLN := cokernelπ_shiftUpChange q N
  have step1 :
      (Rep.resFunctor q).map (cokernel.π (shiftUpHom M))
          ≫ ((Rep.resFunctor q).map (shiftUpMap φ) ≫ shiftUpChange q N)
        = (Rep.resFunctor q).map (indMap φ)
            ≫ indChange q N ≫ cokernel.π (shiftUpHom (Rep.res q N)) :=
    calc (Rep.resFunctor q).map (cokernel.π (shiftUpHom M))
            ≫ ((Rep.resFunctor q).map (shiftUpMap φ) ≫ shiftUpChange q N)
        = ((Rep.resFunctor q).map (cokernel.π (shiftUpHom M))
            ≫ (Rep.resFunctor q).map (shiftUpMap φ)) ≫ shiftUpChange q N :=
          (Category.assoc _ _ _).symm
      _ = (Rep.resFunctor q).map (cokernel.π (shiftUpHom M) ≫ shiftUpMap φ) ≫ shiftUpChange q N :=
          congrArg (· ≫ shiftUpChange q N) ((Rep.resFunctor q).map_comp _ _).symm
      _ = (Rep.resFunctor q).map (indMap φ ≫ cokernel.π (shiftUpHom N)) ≫ shiftUpChange q N :=
          congrArg (fun t => (Rep.resFunctor q).map t ≫ shiftUpChange q N) hLM
      _ = ((Rep.resFunctor q).map (indMap φ) ≫ (Rep.resFunctor q).map (cokernel.π (shiftUpHom N)))
            ≫ shiftUpChange q N :=
          congrArg (· ≫ shiftUpChange q N) ((Rep.resFunctor q).map_comp _ _)
      _ = (Rep.resFunctor q).map (indMap φ)
            ≫ ((Rep.resFunctor q).map (cokernel.π (shiftUpHom N)) ≫ shiftUpChange q N) :=
          Category.assoc _ _ _
      _ = (Rep.resFunctor q).map (indMap φ)
            ≫ (indChange q N ≫ cokernel.π (shiftUpHom (Rep.res q N))) :=
          congrArg ((Rep.resFunctor q).map (indMap φ) ≫ ·) hLN
  have step2 :
      (Rep.resFunctor q).map (indMap φ) ≫ indChange q N ≫ cokernel.π (shiftUpHom (Rep.res q N))
        = (indChange q M ≫ indMap ((Rep.resFunctor q).map φ))
          ≫ cokernel.π (shiftUpHom (Rep.res q N)) := by
    rw [← Category.assoc, indChange_naturality]
  have hR := cokernelπ_shiftUpChange q M
  have hM := cokernelπ_shiftUpMap ((Rep.resFunctor q).map φ)
  have step3 :
      (indChange q M ≫ indMap ((Rep.resFunctor q).map φ))
          ≫ cokernel.π (shiftUpHom (Rep.res q N))
        = (Rep.resFunctor q).map (cokernel.π (shiftUpHom M))
          ≫ (shiftUpChange q M ≫ shiftUpMap ((Rep.resFunctor q).map φ)) :=
    calc (indChange q M ≫ indMap ((Rep.resFunctor q).map φ))
            ≫ cokernel.π (shiftUpHom (Rep.res q N))
        = indChange q M
            ≫ (indMap ((Rep.resFunctor q).map φ) ≫ cokernel.π (shiftUpHom (Rep.res q N))) :=
          Category.assoc _ _ _
      _ = indChange q M
            ≫ (cokernel.π (shiftUpHom (Rep.res q M)) ≫ shiftUpMap ((Rep.resFunctor q).map φ)) :=
          congrArg (indChange q M ≫ ·) hM.symm
      _ = (indChange q M ≫ cokernel.π (shiftUpHom (Rep.res q M)))
            ≫ shiftUpMap ((Rep.resFunctor q).map φ) :=
          (Category.assoc _ _ _).symm
      _ = ((Rep.resFunctor q).map (cokernel.π (shiftUpHom M)) ≫ shiftUpChange q M)
            ≫ shiftUpMap ((Rep.resFunctor q).map φ) :=
          congrArg (· ≫ shiftUpMap ((Rep.resFunctor q).map φ)) hR.symm
      _ = (Rep.resFunctor q).map (cokernel.π (shiftUpHom M))
            ≫ (shiftUpChange q M ≫ shiftUpMap ((Rep.resFunctor q).map φ)) :=
          Category.assoc _ _ _
  exact step1.trans (step2.trans step3)

end GroupChangeShiftUp

section GroupChangeKerInflationShift

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]

set_option backward.isDefEq.respectTransparency false in
/-- **Group-functorial change-of-group map on the shifted (right-leg) inflation
kernel of the recursion SES.**

The recursion short exact sequence
`kerInflationRecShortComplexFunctor H m` has right term
`shiftUpFunctor ⋙ kerInflationFunctor H (m+1)`, i.e. at `A` the kernel
`ker (inf (shiftUp_G A) H (m+1))`.  Along a quotient surjection `q : G₂ →* G₁`
carrying `H₂` into `H₁` (`h : H₂ ≤ H₁.comap q`) the ambient group of the *shifted*
coefficient varies, so the transition map is the two-step composite:

* first `kerInflationFunctorChange q H₂ H₁ h (shiftUp_{G₁} A) (m+1)`, the
  change-of-group map on the degree-`(m+1)` inflation kernel at the coefficient
  `shiftUp_{G₁} A`, landing in `ker (inf (Res q (shiftUp_{G₁} A)) H₂ (m+1))`;
* then `(kerInflationFunctor H₂ (m+1)).map (shiftUpChange q A)`, the functoriality
  of `kerInflationFunctor H₂ (m+1)` applied to the `shiftUp` change-of-group map
  `shiftUpChange q A : Res q (shiftUp_{G₁} A) ⟶ shiftUp_{G₂}(Res q A)`, which
  transports the kernel to `ker (inf (shiftUp_{G₂}(Res q A)) H₂ (m+1))`.

This is the transition map the profinite layer transport (`…-2-2-2-1`) needs on
the *right* leg of the recursion SES; together with the middle-leg transition
`kerInflationFunctorChange q H₂ H₁ h A (m+2)` (the middle term of the recursion
SES is literally `kerInflationFunctor H (m+2)`) it supplies two of the three SES
terms' transition maps.  The remaining left-leg transition and the commuting
squares of the recursion natural transformations are the final part of
deliverable 3. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group map on the shifted ker(inf) leg
noncomputable def kerInflationShiftFunctorChange (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁)
    (m : ℕ) :
    (shiftUpFunctor ⋙ kerInflationFunctor (k := k) H₁ (m + 1)).obj A ⟶
      (shiftUpFunctor ⋙ kerInflationFunctor (k := k) H₂ (m + 1)).obj (Rep.res q A) :=
  kerInflationFunctorChange q H₂ H₁ h (shiftUp A) (m + 1)
    ≫ (kerInflationFunctor (k := k) H₂ (m + 1)).map (shiftUpChange q A)

-- The `kernel.ι` compatibility lemma for `kerInflationShiftFunctorChange` (the
-- analogue of `kerInflationFunctorChange_comp_ι`) is deferred: stating it forces a
-- whnf of the composite's codomain `(shiftUpFunctor ⋙ kerInflationFunctor H₂ (m+1)).obj
-- (Res q A)` against `kernel (inf (shiftUp (Res q A)) H₂ (m+1))`, which unfolds
-- `shiftUp = cokernel …` and exceeds the heartbeat budget under this file's
-- reduced-transparency setting.  It is not needed for the transition map itself and
-- is left to the commuting-square deliverable (see task notes).

set_option backward.isDefEq.respectTransparency false in
/-- **Identity law for the shifted (right-leg) inflation-kernel change map.**  At `q = 𝟙 G`
the two-step composite `kerInflationShiftFunctorChange` is the identity: the first factor
vanishes to `𝟙` by `kerInflationFunctorChange_change_id` and the `shiftUpChange (𝟙)` factor
vanishes to `𝟙` by `shiftUpChange_id`, whose functor image is `𝟙`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — identity law for the shifted ker(inf) change map
theorem kerInflationShiftFunctorChange_change_id (H : Subgroup G₁) [H.Normal]
    (h : H ≤ H.comap (MonoidHom.id G₁)) (A : Rep k G₁) (m : ℕ) :
    kerInflationShiftFunctorChange (MonoidHom.id G₁) H H h A m = 𝟙 _ := by
  rw [kerInflationShiftFunctorChange, kerInflationFunctorChange_change_id, shiftUpChange_id]
  exact (Category.id_comp _).trans (CategoryTheory.Functor.map_id _ _)

-- `respectTransparency false`: the composite of the two `kerInflationFunctorChange` factors has
-- codomain `(kerInflationFunctor H₃).obj (Rep.res q₁ (Rep.res q₂ (shiftUp A)))`, which is only
-- defeq (not syntactically equal) to the `Rep.res (q₂.comp q₁) (shiftUp A)` slot the trailing
-- functor image expects; the reduced setting lets `rw` build the type-correct proof term.
set_option backward.isDefEq.respectTransparency false in
/-- **Composition law for the shifted (right-leg) inflation-kernel change map.**  For
`q₂ : G₂ →* G₁`, `q₁ : G₃ →* G₂` carrying `H₃ ≤ H₂ ≤ H₁` the change map at `q₂ ∘ q₁`
factors as the change map at `q₂` followed by the change map at `q₁` (at coefficient
`Res q₂ A`).  This combines `kerInflationFunctorChange_change_comp` (at the shifted
coefficient `shiftUp A`), `shiftUpChange_comp`, the coefficient-naturality of
`kerInflationFunctorChange` in the module argument, and the functoriality of
`kerInflationFunctor H₂ (m+1)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — composition law, shifted ker(inf) change map
theorem kerInflationShiftFunctorChange_change_comp {G₃ : Type u} [Group G₃]
    (q₂ : G₂ →* G₁) (q₁ : G₃ →* G₂)
    (H₃ : Subgroup G₃) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₃.Normal] [H₂.Normal] [H₁.Normal]
    (h₂₃ : H₂ ≤ H₁.comap q₂) (h₁₂ : H₃ ≤ H₂.comap q₁)
    (h₁₃ : H₃ ≤ H₁.comap (q₂.comp q₁)) (A : Rep k G₁) (m : ℕ) :
    kerInflationShiftFunctorChange (q₂.comp q₁) H₃ H₁ h₁₃ A m
      = kerInflationShiftFunctorChange q₂ H₂ H₁ h₂₃ A m
        ≫ kerInflationShiftFunctorChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A) m := by
  -- Unfold both shifted change maps into their `kerInflationFunctorChange` /
  -- `kerInflationFunctor.map (shiftUpChange …)` factors.
  simp only [kerInflationShiftFunctorChange]
  -- Split the first factor via the composition law at coefficient `shiftUp A` (degree `m+1`),
  -- and the trailing `shiftUpChange` factor via its composition law + functoriality.
  rw [kerInflationFunctorChange_change_comp q₂ q₁ H₃ H₂ H₁ h₂₃ h₁₂ h₁₃ (shiftUp A) (m + 1),
      shiftUpChange_comp q₂ q₁ A, Functor.map_comp]
  simp only [Category.assoc]
  -- The middle two factors `kerInflationFunctorChange q₁ (Res q₂ (shiftUp A)) ≫
  -- (kerInflationFunctor H₃).map ((Res q₁) (shiftUpChange q₂ A))` are the RHS of the
  -- coefficient-naturality square of `kerInflationFunctorChange q₁` at `ψ = shiftUpChange q₂ A`;
  -- rewrite them back to the LHS `(kerInflationFunctor H₂).map ψ ≫ kerInflationFunctorChange q₁
  -- (shiftUp (Res q₂ A))`, after which both sides coincide.
  rw [← kerInflationFunctorChange_naturality_assoc q₁ H₃ H₂ h₁₂ (shiftUpChange q₂ A) (m + 1)]

end GroupChangeKerInflationShift

section GroupChangeInvSESb

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]

/-- **Middle (`τ₂`) leg of the change-of-group morphism of the non-vanishing
dimension-shift invariants SES `(b)`.**

The middle term of `invSESb A H` is `A₁ᴴ = (shiftUp A)^H`
(`(invSESb A H).X₂ = (shiftUpInvariantsShortComplex A H).X₃ =
(shiftUp A).quotientToInvariants H`).  Along a quotient surjection `q : G₂ →* G₁`
carrying `H₂` into `H₁` (`h : H₂ ≤ H₁.comap q`), the middle change map
`Res q̄ ((shiftUp_{G₁} A)^{H₁}) ⟶ (shiftUp_{G₂}(Res q A))^{H₂}` is the two-step
composite of the in-tree change maps:

* `quotInvariantsChange q H₂ H₁ h (shiftUp A)`, the invariants change map at the
  coefficient `shiftUp_{G₁} A`, landing in `(Res q (shiftUp_{G₁} A))^{H₂}`;
* followed by the `H₂`-invariants image of `shiftUpChange q A` under the functor
  `Rep.quotientToInvariantsFunctor k H₂`, transporting to
  `(shiftUp_{G₂}(Res q A))^{H₂}`.

This is exactly the `τ₂` prescribed by the deliverable; the `τ₁` (image
subobject `B`) and `τ₃` (degree-1 conjugation-invariants `H¹(H,A)`) legs and the
full morphism assembly `invSESbChange` are the remaining children of this task. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — middle leg of the SES (b) change-of-group
noncomputable def invSESbChangeτ₂ (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    Rep.res (quotMap q H₂ H₁ h) ((invSESb A H₁).X₂) ⟶ (invSESb (Rep.res q A) H₂).X₂ :=
  quotInvariantsChange q H₂ H₁ h (shiftUp A)
    ≫ (Rep.quotientToInvariantsFunctor k H₂).map (shiftUpChange q A)

set_option backward.isDefEq.respectTransparency false in
/-- `invSESbChangeτ₂` unfolds to the two-step composite of `quotInvariantsChange`
and the `H₂`-invariants image of `shiftUpChange`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
lemma invSESbChangeτ₂_eq (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    invSESbChangeτ₂ q H₂ H₁ h A
      = quotInvariantsChange q H₂ H₁ h (shiftUp A)
        ≫ (Rep.quotientToInvariantsFunctor k H₂).map (shiftUpChange q A) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Naturality of the invariants change-of-group map `quotInvariantsChange` in
the coefficient module.**  For `ψ : A ⟶ B` in `Rep k G₁` the square
```
Res q̄ (A^{H₁}) --quotInvChange A--> (Res q A)^{H₂}
  | Res q̄ (Q₁ ψ)                       | Q₂ (Res q ψ)
  v                                    v
Res q̄ (B^{H₁}) --quotInvChange B--> (Res q B)^{H₂}
```
commutes, where `Q₁ = quotientToInvariantsFunctor k H₁`,
`Q₂ = quotientToInvariantsFunctor k H₂`.  Both composites are, on underlying
vectors, the invariants inclusion followed by `ψ` (each map is `ψ.hom` corestricted
to the appropriate invariants submodule, and restriction is the identity on
underlying vectors), so the square commutes on underlying `k`-linear maps. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality of quotInvariantsChange in A
lemma quotInvariantsChange_naturality (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) {A B : Rep k G₁}
    (ψ : A ⟶ B) :
    (Rep.resFunctor (quotMap q H₂ H₁ h)).map
          ((Rep.quotientToInvariantsFunctor k H₁).map ψ)
        ≫ quotInvariantsChange q H₂ H₁ h B
      = quotInvariantsChange q H₂ H₁ h A
        ≫ (Rep.quotientToInvariantsFunctor k H₂).map ((Rep.resFunctor q).map ψ) := by
  apply Rep.hom_ext
  ext x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The `g`-map of the `H`-invariants dimension-shift short complex is the
`H`-invariants image of the cokernel projection `Ind_G A ↠ shiftUp A`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
lemma shiftUpInvariantsShortComplex_g (A : Rep k G₁) (H : Subgroup G₁) [H.Normal] :
    (shiftUpInvariantsShortComplex A H).g
      = (Rep.quotientToInvariantsFunctor k H).map (cokernel.π (shiftUpHom A)) := rfl

-- `respectTransparency false`: the arrow's `X₂/X₃` legs need the
-- `shiftUpInvariantsSC.X₂ = (ind A)ᴴ` etc. object identifications, which are only
-- defeq after unfolding the invariants short complex.
set_option backward.isDefEq.respectTransparency false in
/-- **The arrow-category morphism from `Res q̄ g_{A,H₁}` to `g_{Res q A, H₂}`.**

The left leg (on the `Iᴴ = (Ind_G A)ᴴ` source) is
`quotInvariantsChange q H₂ H₁ h (ind A) ≫ Q₂.map (indChange q A)` — the invariants
change map at coefficient `Ind_{G₁} A`, corrected by the `Ind`-pullback along `q`
into `(Ind_{G₂}(Res q A))^{H₂}`.  The right leg (on the `A₁ᴴ` target) is exactly
`invSESbChangeτ₂ q H₂ H₁ h A`.  Commutativity is the naturality of
`quotInvariantsChange` in `ψ = cokernel.π (shiftUpHom A)` composed with the
cokernel-projection compatibility `cokernelπ_shiftUpChange` of `shiftUpChange`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — arrow morphism for the τ₁ image map
noncomputable def invSESbChangeτ₁Arrow (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    Arrow.mk ((Rep.resFunctor (quotMap q H₂ H₁ h)).map
        (shiftUpInvariantsShortComplex A H₁).g) ⟶
      Arrow.mk (shiftUpInvariantsShortComplex (Rep.res q A) H₂).g := by
  refine Arrow.homMk'
    (quotInvariantsChange q H₂ H₁ h (ind A)
      ≫ (Rep.quotientToInvariantsFunctor k H₂).map (indChange q A))
    (invSESbChangeτ₂ q H₂ H₁ h A)
    ?_
  · rw [invSESbChangeτ₂_eq, shiftUpInvariantsShortComplex_g A H₁,
        shiftUpInvariantsShortComplex_g (Rep.res q A) H₂, Category.assoc,
        ← Functor.map_comp, ← cokernelπ_shiftUpChange q A, Functor.map_comp,
        ← Category.assoc,
        ← quotInvariantsChange_naturality q H₂ H₁ h (cokernel.π (shiftUpHom A)),
        Category.assoc]
    -- `shiftUp A` is definitionally `cokernel (shiftUpHom A)`.
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Left (`τ₁`) leg of the change-of-group morphism of the non-vanishing
dimension-shift invariants SES `(b)`.**

The left term of `invSESb A H` is `B = invSESaB A H = image g_{A,H}`, the image of
`g = (shiftUpInvariantsShortComplex A H).g : Iᴴ → A₁ᴴ`.  Along a quotient
surjection `q : G₂ →* G₁` carrying `H₂` into `H₁` (`h : H₂ ≤ H₁.comap q`) the
change-of-group map `Res q̄ (image g_{A,H₁}) ⟶ image g_{Res q A, H₂}` is built from
the exactness of restriction: `Rep.resFunctor q̄` preserves images
(`PreservesImage.iso`), so `Res q̄ (image g_{A,H₁}) ≅ image (Res q̄ g_{A,H₁})`, and
the map is that isomorphism followed by `image.map` of the arrow morphism
`invSESbChangeτ₁Arrow` from `Res q̄ g_{A,H₁}` to `g_{Res q A, H₂}`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
lemma invSESb_f (A : Rep k G₁) (H : Subgroup G₁) [H.Normal] :
    (invSESb A H).f = image.ι (shiftUpInvariantsShortComplex A H).g := rfl

/-- The image-level comparison `image (Res q̄ g_{A,H₁}) ⟶ image g_{Res q A, H₂}`,
i.e. `image.map` of the arrow morphism `invSESbChangeτ₁Arrow`, but with its type
ascribed to the clean `image (…) ⟶ image (…)` form (avoiding the `Arrow.mk _ .hom`
projections that block instance-transparency unification downstream). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
noncomputable def invSESbChangeτ₁ImageMap (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    image ((Rep.resFunctor (quotMap q H₂ H₁ h)).map
        (shiftUpInvariantsShortComplex A H₁).g) ⟶
      image (shiftUpInvariantsShortComplex (Rep.res q A) H₂).g :=
  image.map (invSESbChangeτ₁Arrow q H₂ H₁ h A)

set_option backward.isDefEq.respectTransparency false in
/-- `invSESbChangeτ₁ImageMap` is compatible with the image inclusions:
`image.map`-`ι` functoriality for the `g`-square `invSESbChangeτ₁Arrow`, whose
right leg is `invSESbChangeτ₂`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
lemma invSESbChangeτ₁ImageMap_ι (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    invSESbChangeτ₁ImageMap q H₂ H₁ h A
        ≫ image.ι (shiftUpInvariantsShortComplex (Rep.res q A) H₂).g
      = image.ι ((Rep.resFunctor (quotMap q H₂ H₁ h)).map
          (shiftUpInvariantsShortComplex A H₁).g)
        ≫ invSESbChangeτ₂ q H₂ H₁ h A :=
  image.map_ι (invSESbChangeτ₁Arrow q H₂ H₁ h A)

-- blueprint.tex foundations:inf-res (Prop. 1.29) — left (image B) leg of the SES (b) change map
noncomputable def invSESbChangeτ₁ (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    Rep.res (quotMap q H₂ H₁ h) ((invSESb A H₁).X₁) ⟶ (invSESb (Rep.res q A) H₂).X₁ :=
  (PreservesImage.iso (Rep.resFunctor (quotMap q H₂ H₁ h))
      (shiftUpInvariantsShortComplex A H₁).g).inv
    ≫ invSESbChangeτ₁ImageMap q H₂ H₁ h A

-- blueprint.tex foundations:inf-res (Prop. 1.29) — comm₁₂ of the SES (b) change morphism
-- `respectTransparency false` lets `rw` reduce the `invSESb.X₂ = shiftUpInvariantsSC.X₃`
-- object identifications the image-inclusion rewrites need.
set_option backward.isDefEq.respectTransparency false in
/-- **Left square `comm₁₂` of the SES `(b)` change-of-group morphism.**

The `τ₁` leg is compatible with the image inclusion `invSESb.f = image.ι` and the
middle leg `invSESbChangeτ₂`:
```
invSESbChangeτ₁ q H₂ H₁ h A ≫ (invSESb (Res q A) H₂).f
  = (Rep.resFunctor q̄).map ((invSESb A H₁).f) ≫ invSESbChangeτ₂ q H₂ H₁ h A.
```
This follows from `image.map_ι` (the `g`-square of `invSESbChangeτ₁Arrow`, whose
right leg is `invSESbChangeτ₂`) and `PreservesImage.inv_comp_image_ι_map`
(`Res q̄ (image.ι) = iso.inv ≫ image.ι` after preservation of the image). -/
@[reassoc] lemma invSESbChangeτ₁_comp_f (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    invSESbChangeτ₁ q H₂ H₁ h A ≫ (invSESb (Rep.res q A) H₂).f
      = (Rep.resFunctor (quotMap q H₂ H₁ h)).map ((invSESb A H₁).f)
        ≫ invSESbChangeτ₂ q H₂ H₁ h A := by
  change ((PreservesImage.iso (Rep.resFunctor (quotMap q H₂ H₁ h))
        (shiftUpInvariantsShortComplex A H₁).g).inv
      ≫ invSESbChangeτ₁ImageMap q H₂ H₁ h A)
      ≫ image.ι (shiftUpInvariantsShortComplex (Rep.res q A) H₂).g
    = (Rep.resFunctor (quotMap q H₂ H₁ h)).map ((invSESb A H₁).f)
      ≫ invSESbChangeτ₂ q H₂ H₁ h A
  rw [Category.assoc, invSESbChangeτ₁ImageMap_ι,
    PreservesImage.inv_comp_image_ι_map_assoc, invSESb_f]

/-- The restriction `q|H₂ : H₂ →* H₁` of `q` to the normal subgroups: since
`h : H₂ ≤ H₁.comap q` gives `q(H₂) ⊆ H₁`, `q` carries `H₂` into `H₁`, so `s ↦ q s`
defines a monoid hom `H₂ →* H₁`.  This is the group datum of the degree-1
conjugation-invariants restriction map `τ₃`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — restriction q|H₂ : H₂ → H₁
def qSubgroupRestrict (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    (h : H₂ ≤ H₁.comap q) : H₂ →* H₁ where
  toFun s := ⟨q s, h s.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

@[simp] lemma qSubgroupRestrict_coe (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    (h : H₂ ≤ H₁.comap q) (s : H₂) : (qSubgroupRestrict q H₂ H₁ h s : G₁) = q s := rfl

/-- The coefficient morphism of the degree-1 conjugation-invariants restriction map:
`Res (q|H₂) (A|_{H₁}) ⟶ (Res q A)|_{H₂}`, the identity on the underlying module `A.V`.

Both sides carry the `H₂`-action `s ↦ A.ρ (q s)` on `A.V` (on the left via
`q|H₂` then `H₁.subtype`, on the right via `H₂.subtype` then `q`), so the identity
linear map is `H₂`-equivariant. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient comparison A|_{H₁} → (Res q A)|_{H₂}
noncomputable def conjH1ChangeCoeff (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    Rep.res (qSubgroupRestrict q H₂ H₁ h) (Rep.res H₁.subtype A) ⟶
      Rep.res H₂.subtype (Rep.res q A) :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

/-- The underlying `k`-linear change-of-group map on degree-1 cohomology
`H¹(H₁, A|_{H₁}) ⟶ H¹(H₂, (Res q A)|_{H₂})`, the restriction-type map along
`q|H₂ : H₂ → H₁` induced by the pair `(qSubgroupRestrict, conjH1ChangeCoeff)`.
Thin wrapper over `groupCohomology.map`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — restriction map on H¹ along q|H₂
noncomputable def conjH1Change (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    groupCohomology (Rep.res H₁.subtype A) 1
      ⟶ groupCohomology (Rep.res H₂.subtype (Rep.res q A)) 1 :=
  groupCohomology.map (qSubgroupRestrict q H₂ H₁ h) (conjH1ChangeCoeff q H₂ H₁ h A) 1

/-- **Conjugation-equivariance of the degree-1 restriction map `conjH1Change`.**

The `G₂`-conjugation endomorphism `σ_*` on `H¹(H₂, (Res q A))` and the
`G₁`-conjugation endomorphism `(q σ)_*` on `H¹(H₁, A)` intertwine the
change-of-group map `conjH1Change`: for every `σ : G₂`,
`(q σ)_* ≫ conjH1Change = conjH1Change ≫ σ_*`.  This is exactly what makes the
`k`-linear map `conjH1Change` descend to a morphism of the `G/H`-conjugation-
invariants representations (`invSESbChangeτ₃`).  Both sides are built from
`groupCohomology.map` composed with conjugation-subgroup `eqToHom` transports; the
proof is the cross-group compatibility of restriction with conjugation and is
deferred. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:conj (Prop. 1.18)
@[reassoc] lemma conjEndo_conjH1Change (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (σ : G₂) :
    conjEndo A H₁ (q σ) 1 ≫ conjH1Change q H₂ H₁ h A
      = conjH1Change q H₂ H₁ h A ≫ conjEndo (Rep.res q A) H₂ σ 1 := by
  -- Both sides are composites of `groupCohomology.map`.  Unfold `conjEndo` (=
  -- `conj ≫ eqToHom (conjSubgroup_eq_self …)`), `conj` and `conjH1Change` to
  -- `groupCohomology.map`, turn the two normality `eqToHom` transports into
  -- `map (inclusion …)` via `map_inclusion_eqToHom`, then collapse each side to a
  -- single `groupCohomology.map` over a composed monoid hom `H₂ →* H₁` with
  -- `map_comp`.  Finally match the two composed group homs (both send `s` to
  -- `(q σ)⁻¹ · q s · (q σ)`) and the coefficient morphisms (both act by
  -- `a ↦ A.ρ (q σ) · a`) with `map_hom_congr`.
  rw [conjEndo, conjEndo]
  simp only [conjH1Change]
  rw [conj, conj]
  rw [← map_inclusion_eqToHom (conjSubgroup_eq_self H₁ (q σ)).symm A 1,
    ← map_inclusion_eqToHom (conjSubgroup_eq_self H₂ σ).symm (Rep.res q A) 1]
  simp only [Category.assoc]
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp,
    ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine map_hom_congr ?_ _ _ ?_ 1
  · -- The two composed group homs `H₂ →* H₁` agree: both send `s` to the
    -- conjugate `(q σ)⁻¹ · q s · (q σ)`.
    ext s
    simp only [MonoidHom.coe_comp, Function.comp_apply, coe_conjHom_apply,
      Subgroup.coe_inclusion, qSubgroupRestrict_coe, map_mul, map_inv]
  · -- The two composite coefficient morphisms have the same underlying linear map
    -- `a ↦ A.ρ (q σ) · a`: the conjugation coefficients contribute the factor
    -- `A.ρ (q σ)` (on the right, via `(Rep.res q A).ρ σ = A.ρ (q σ)`), and the
    -- inclusion/restriction `eqToHom`s and `conjH1ChangeCoeff` are the identity on
    -- carriers (`hom_eqToHom_apply`).
    ext x
    simp only [conjCoeff, conjH1ChangeCoeff, LinearMap.intertwiningMap_of_isIntertwiningMap,
      Rep.ofHom, Rep.hom_comp, ConcreteCategory.hom_ofHom,
      IntertwiningMap.coe_toLinearMap, IntertwiningMap.comp_apply, 
      ]
    apply eq_of_heq
    simp []
    rfl

/-- **Right (`τ₃`) leg of the change-of-group morphism of the non-vanishing
dimension-shift invariants SES `(b)`.**

The right term of `invSESb A H` is `H¹(H,A) = Rep.of (conjQuotientRepresentation
A H 1)` (`(invSESb A H).X₃`).  Along a quotient surjection `q : G₂ →* G₁`
carrying `H₂` into `H₁` (`h : H₂ ≤ H₁.comap q`), the right change map
`Res q̄ (Rep.of (conjQuotientRepresentation A H₁ 1)) ⟶
Rep.of (conjQuotientRepresentation (Res q A) H₂ 1)` is the restriction-type
change-of-group map `conjH1Change` on the underlying `H¹`, promoted to a
`G₂ ⧸ H₂`-representation morphism: its equivariance is the conjugation-
compatibility `conjEndo_conjH1Change` (a class `⟦σ⟧` acts on the source through
`q̄ ⟦σ⟧ = ⟦q σ⟧` as `(q σ)_*` and on the target as `σ_*`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — right leg of the SES (b) change-of-group
noncomputable def invSESbChangeτ₃ (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    Rep.res (quotMap q H₂ H₁ h) ((invSESb A H₁).X₃) ⟶ (invSESb (Rep.res q A) H₂).X₃ :=
  Rep.ofHom
    ⟨(conjH1Change q H₂ H₁ h A).hom, fun g => by
      refine QuotientGroup.induction_on g fun σ => ?_
      -- `q̄ ⟦σ⟧ = ⟦q σ⟧`, so the source acts by `(q σ)_*` and the target by `σ_*`.
      change (conjH1Change q H₂ H₁ h A).hom ∘ₗ
          (conjQuotientRepresentation A H₁ 1 (quotMap q H₂ H₁ h (σ : G₂ ⧸ H₂)))
        = (conjQuotientRepresentation (Rep.res q A) H₂ 1 (σ : G₂ ⧸ H₂)) ∘ₗ
            (conjH1Change q H₂ H₁ h A).hom
      rw [show quotMap q H₂ H₁ h (σ : G₂ ⧸ H₂) = ((q σ : G₁) : G₁ ⧸ H₁) from rfl,
        conjQuotientRepresentation_mk, conjQuotientRepresentation_mk,
        ← ModuleCat.hom_comp, ← ModuleCat.hom_comp]
      exact congrArg ModuleCat.Hom.hom (conjEndo_conjH1Change q H₂ H₁ h A σ)⟩

/-- **Degree-0 coefficient comparison for the shifted change-of-group map.**

The underlying map of `shiftUpChange q A : Res q (shiftUp_{G₁} A) ⟶ shiftUp_{G₂}(Res q A)`,
regarded as an `H₂`-representation morphism
`Res (q|H₂) (Res_{H₁} shiftUp_{G₁} A) ⟶ Res_{H₂} shiftUp_{G₂}(Res q A)`.  The source
`H₂`-action `s ↦ (shiftUp A).ρ (q s)` factors through `q|H₂` (`qSubgroupRestrict`)
then `H₁.subtype`, which is definitionally the same as the `H₂`-restriction of the
`Res q`-action; so this is literally `(Rep.resFunctor H₂.subtype).map (shiftUpChange q A)`
retyped along that definitional identification. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — degree-0 shiftUp comparison over q|H₂
noncomputable def shiftUpChangeResH0Coeff (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    Rep.res (qSubgroupRestrict q H₂ H₁ h) (Rep.res H₁.subtype ((shiftUpShortComplex A).X₃)) ⟶
      Rep.res H₂.subtype ((shiftUpShortComplex (Rep.res q A)).X₃) :=
  (Rep.resFunctor H₂.subtype).map (shiftUpChange q A)

set_option backward.isDefEq.respectTransparency false in
/-- **Middle (`H⁰`) change-of-group map of the SES `(b)` `comm₂₃` factorisation.**

The restriction-type change-of-group map on degree-`0` cohomology of the shifted
coefficient along `q|H₂ : H₂ →* H₁`:
`H⁰(H₁, (shiftUp_{G₁} A)|_{H₁}) ⟶ H⁰(H₂, (shiftUp_{G₂}(Res q A))|_{H₂})`,
induced by the pair `(qSubgroupRestrict, shiftUpChangeResH0Coeff)`.  It is the
intermediate object through which the `comm₂₃` square factors: the middle-leg
change map `invSESbChangeτ₂` matches it under the `H⁰ ≅ invariants` identification
`resH0NatIso` (`invSESbChangeH0_resH0NatIso_inv`), and it is `δ⁰`-compatible with
the degree-1 change map `conjH1Change` (`invSESbChangeH0_comp_δ`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — H⁰ change map of comm₂₃ factorisation
noncomputable def invSESbChangeH0 (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    groupCohomology (Rep.res H₁.subtype ((shiftUpShortComplex A).X₃)) 0 ⟶
      groupCohomology (Rep.res H₂.subtype ((shiftUpShortComplex (Rep.res q A)).X₃)) 0 :=
  groupCohomology.map (qSubgroupRestrict q H₂ H₁ h) (shiftUpChangeResH0Coeff q H₂ H₁ h A) 0

-- `respectTransparency false`: the `H0Iso`/`resH0NatIso.inv.app` identification carries the
-- `(Res H.subtype X)ᴴ = forget₂ (X.quotientToInvariants H)` object identity, only defeq after
-- unfolding the invariants layers; the iso-cancellation `rw`s need the looser defeq.
set_option backward.isDefEq.respectTransparency false in
/-- **(a) `M`-leg naturality of the `comm₂₃` factorisation.**

The middle change map `invSESbChangeτ₂` is compatible with the `H⁰ ≅ invariants`
identification `resH0NatIso.inv`: on underlying `k`-modules,
`F(invSESbChangeτ₂) ≫ (resH0NatIso H₂).inv = (resH0NatIso H₁).inv ≫ invSESbChangeH0`.
This is the degree-`0` half of the cross-group naturality of the connecting map;
together with the `δ`-naturality (b) it discharges the full `comm₂₃` square.

Proof: reduce the two `H⁰ ≅ invariants` identifications to `groupCohomology.H0Iso`
(`resH0NatIso.inv = H0Iso.inv` termwise), cancel those isos, then apply the
change-of-group `H⁰`-naturality `groupCohomology.map_H0Iso_hom_f` on the right and
the invariants-inclusion compatibility `hfib` of `τ₂` with the coefficient map
`shiftUpChangeResH0Coeff` (identity on vectors then `shiftUpChange`) on the left. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — M-leg of comm₂₃
@[reassoc] lemma invSESbChangeτ₂_comp_resH0NatIso_inv (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    (forget₂ (Rep k (G₂ ⧸ H₂)) (ModuleCat k)).map (invSESbChangeτ₂ q H₂ H₁ h A)
        ≫ (resH0NatIso H₂).inv.app ((shiftUpShortComplex (Rep.res q A)).X₃)
      = (resH0NatIso H₁).inv.app ((shiftUpShortComplex A).X₃) ≫ invSESbChangeH0 q H₂ H₁ h A := by
  -- The invariants-inclusion (`shortComplexH0.f`) compatibility of `τ₂` with the coefficient
  -- map `φ = shiftUpChangeResH0Coeff`: on underlying vectors both are the inclusion of
  -- `H₁`-invariants of `shiftUp A` into `shiftUp A`, followed by `shiftUpChange` (identity on
  -- vectors then apply the shift-change map), so they agree literally.
  have hfib :
      (forget₂ (Rep k (G₂ ⧸ H₂)) (ModuleCat k)).map (invSESbChangeτ₂ q H₂ H₁ h A)
          ≫ (groupCohomology.shortComplexH0
              (Rep.res H₂.subtype ((shiftUpShortComplex (Rep.res q A)).X₃))).f
        = (groupCohomology.shortComplexH0
              (Rep.res H₁.subtype ((shiftUpShortComplex A).X₃))).f
            ≫ (shiftUpChangeResH0Coeff q H₂ H₁ h A).toModuleCatHom := by
    apply ModuleCat.hom_ext
    ext x
    rfl
  -- Unfold the two `H⁰ ≅ invariants` identifications (`resH0NatIso.inv = H0Iso.inv` termwise)
  -- and the `H⁰` change map `invSESbChangeH0 = groupCohomology.map (q|H₂) φ 0`.
  simp only [resH0NatIso, NatIso.ofComponents_inv_app, invSESbChangeH0]
  -- Cancel the `H0Iso` isomorphisms: reduce to
  --   `(H0Iso A').hom ≫ F(τ₂) = map (q|H₂) φ 0 ≫ (H0Iso B').hom`.
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
    ← cancel_mono (groupCohomology.shortComplexH0
        (Rep.res H₂.subtype ((shiftUpShortComplex (Rep.res q A)).X₃))).f]
  -- Post-compose the invariants inclusion and finish with the change-of-group `H⁰`-naturality
  -- `map_H0Iso_hom_f` on the right and the `hfib` compatibility on the left.
  simp only [Category.assoc]
  rw [hfib, groupCohomology.map_H0Iso_hom_f]

set_option backward.isDefEq.respectTransparency false in
/-- **(b) `δ`-leg (cross-group) naturality of the `comm₂₃` factorisation.**

The `H⁰` change map `invSESbChangeH0` is compatible with the degree-`0`
long-exact-sequence connecting maps `groupCohomology.δ` of the `H`-restricted defining SESs
along `q|H₂`, matching the degree-`1` change map `conjH1Change`:
`invSESbChangeH0 ≫ δ⁰_{H₂} = δ⁰_{H₁} ≫ conjH1Change`.  This is the cross-group
snake-lemma naturality of `δ` (the analogue of `res_comm_δ`/`conj_comm_δ` for the
group-change morphism `q|H₂` of the restricted defining SES `0 → A → Ind A → A₁ → 0`).
Deferred. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — δ-leg of comm₂₃ (cross-group δ-naturality)
lemma invSESbChangeH0_comp_δ (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    invSESbChangeH0 q H₂ H₁ h A
        ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact (Rep.res q A) H₂) 0 1 rfl
      = groupCohomology.δ (shiftUpShortComplex_res_shortExact A H₁) 0 1 rfl
        ≫ conjH1Change q H₂ H₁ h A :=
  -- Cross-group snake-lemma δ-naturality via the general `map_comm_δ` along
  -- `f = q|H₂ : H₂ →* H₁`, applied to the two `H`-restricted defining SESs
  -- `0 → A → Ind A → A₁ → 0`.  The coefficient legs are `conjH1ChangeCoeff` on the
  -- `A` (X₁) term, the `H₂`-restriction of `indChange q A` on the `Ind` (X₂) term,
  -- and `shiftUpChangeResH0Coeff` (= `H₂`-restriction of `shiftUpChange q A`) on the
  -- `A₁` (X₃) term.  The two commuting squares are the `H₂`-restrictions of the
  -- G₂-level compatibilities `shiftUpHom_indChange` and `cokernelπ_shiftUpChange`.
  map_comm_δ (qSubgroupRestrict q H₂ H₁ h)
    (shiftUpShortComplex_res_shortExact A H₁)
    (shiftUpShortComplex_res_shortExact (Rep.res q A) H₂)
    (conjH1ChangeCoeff q H₂ H₁ h A)
    ((Rep.resFunctor H₂.subtype).map (indChange q A))
    (shiftUpChangeResH0Coeff q H₂ H₁ h A)
    (by
      apply Rep.hom_ext
      ext x
      rfl)
    (by
      apply (forget₂ (Rep k H₂) (ModuleCat k)).map_injective
      rw [Functor.map_comp, Functor.map_comp]
      exact congrArg (forget₂ (Rep k G₂) (ModuleCat k)).map (cokernelπ_shiftUpChange q A))
    0 1 rfl

/-- **Right (`comm₂₃`) commuting square of the SES `(b)` change-of-group morphism.**

The middle (`τ₂`) and right (`τ₃`) change-of-group legs are compatible with the
connecting map `invSESb.g = invConnecting`: the right square of the morphism of
short exact sequences `Res q̄ (invSESb A H₁) ⟶ invSESb (Res q A) H₂` commutes.
This is the cross-group analogue of `invConnectingNaturality`
(InflationRestriction.lean) and is the datum the assembly child consumes as
`comm₂₃`.

Proof: reduce to underlying `k`-linear maps via the faithful
`forget₂ (Rep k (G₂ ⧸ H₂)) (ModuleCat k)`.  On underlying maps both connecting
morphisms `invConnecting` factor as `M ≫ D` with `M = resH0NatIso.inv` and
`D = groupCohomology.δ … 0 1`, and `F(τ₃) = conjH1Change`.  The square then factors through the
intermediate `H⁰` change map `invSESbChangeH0` as `(a) M-leg naturality`
(`invSESbChangeτ₂_comp_resH0NatIso_inv`) followed by `(b) δ-leg naturality`
(`invSESbChangeH0_comp_δ`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — right square comm₂₃ of the SES (b) morphism
@[reassoc] lemma invSESbChangeτ₂_comp_g (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    invSESbChangeτ₂ q H₂ H₁ h A ≫ (invSESb (Rep.res q A) H₂).g
      = (Rep.resFunctor (quotMap q H₂ H₁ h)).map ((invSESb A H₁).g)
        ≫ invSESbChangeτ₃ q H₂ H₁ h A := by
  apply (forget₂ (Rep k (G₂ ⧸ H₂)) (ModuleCat k)).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  -- Underlying maps of the two connecting morphisms `.g = invConnecting`, both `M ≫ D`.
  have hcRqA : (forget₂ (Rep k (G₂ ⧸ H₂)) (ModuleCat k)).map ((invSESb (Rep.res q A) H₂).g)
      = (resH0NatIso H₂).inv.app ((shiftUpShortComplex (Rep.res q A)).X₃)
        ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact (Rep.res q A) H₂) 0 1 rfl := by
    simp only [invSESb, invConnecting]; rfl
  have hcResA : (forget₂ (Rep k (G₂ ⧸ H₂)) (ModuleCat k)).map
        ((Rep.resFunctor (quotMap q H₂ H₁ h)).map ((invSESb A H₁).g))
      = (resH0NatIso H₁).inv.app ((shiftUpShortComplex A).X₃)
        ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact A H₁) 0 1 rfl := by
    simp only [Rep.forget₂_moduleCat_map, invSESb, invConnecting]; rfl
  have hcτ₃ : (forget₂ (Rep k (G₂ ⧸ H₂)) (ModuleCat k)).map (invSESbChangeτ₃ q H₂ H₁ h A)
      = conjH1Change q H₂ H₁ h A := by
    simp only [invSESbChangeτ₃]; rfl
  rw [hcRqA, hcResA, hcτ₃]
  -- Abbreviate the two `M`-legs, two `δ`-legs, the `H⁰` change map and `conjH1Change`,
  -- then chain the two factorisation squares (a)/(b) with term-mode associativity
  -- (`rw` on these defeq-fragile composites trips the `instances`-transparency motive check).
  set M₂ := (resH0NatIso H₂).inv.app ((shiftUpShortComplex (Rep.res q A)).X₃) with hM₂
  set D₂ := groupCohomology.δ (shiftUpShortComplex_res_shortExact (Rep.res q A) H₂) 0 1 rfl with hD₂
  set M₁ := (resH0NatIso H₁).inv.app ((shiftUpShortComplex A).X₃) with hM₁
  set D₁ := groupCohomology.δ (shiftUpShortComplex_res_shortExact A H₁) 0 1 rfl with hD₁
  set F₂ := (forget₂ (Rep k (G₂ ⧸ H₂)) (ModuleCat k)).map (invSESbChangeτ₂ q H₂ H₁ h A) with hF₂
  have e1 : F₂ ≫ M₂ = M₁ ≫ invSESbChangeH0 q H₂ H₁ h A :=
    invSESbChangeτ₂_comp_resH0NatIso_inv q H₂ H₁ h A
  have e2 : invSESbChangeH0 q H₂ H₁ h A ≫ D₂ = D₁ ≫ conjH1Change q H₂ H₁ h A :=
    invSESbChangeH0_comp_δ q H₂ H₁ h A
  -- Chain the two factorisation squares with term-mode associativity via `Eq.trans`
  -- (`rw`/`calc` on these defeq-fragile composites trip the transparency motive check).
  exact (Category.assoc F₂ M₂ D₂).symm.trans
    ((congrArg (· ≫ D₂) e1).trans
      ((Category.assoc M₁ (invSESbChangeH0 q H₂ H₁ h A) D₂).trans
        ((congrArg (M₁ ≫ ·) e2).trans
          (Category.assoc M₁ D₁ (conjH1Change q H₂ H₁ h A)).symm)))

/-- **The morphism of `(b)`-short-exact-sequences induced by the change of group
`q : G₂ →* G₁`, `H₂ ≤ H₁.comap q`.**

Packages the three legs `τ₁ = invSESbChangeτ₁` (image term `B = image g`),
`τ₂ = invSESbChangeτ₂` (middle term `A₁ᴴ`) and `τ₃ = invSESbChangeτ₃`
(`H¹(H,A)` term) into the genuine morphism of short (exact) complexes
`Res q̄ (invSESb A H₁) ⟶ invSESb (Res q A) H₂` in
`ShortComplex (Rep k (G₂ ⧸ H₂))`, where `Res q̄ (invSESb A H₁)` is the pushforward
`(invSESb A H₁).map (Rep.resFunctor q̄)`.  Its `comm₁₂` is the left square
`invSESbChangeτ₁_comp_f` and its `comm₂₃` is the right square
`invSESbChangeτ₂_comp_g`.  Mirrors the fixed-group `invSESbHom`
(InflationRestriction.lean).  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — morphism of SES (b) under change of group
noncomputable def invSESbChange (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    (invSESb A H₁).map (Rep.resFunctor (quotMap q H₂ H₁ h)) ⟶ invSESb (Rep.res q A) H₂ where
  τ₁ := invSESbChangeτ₁ q H₂ H₁ h A
  τ₂ := invSESbChangeτ₂ q H₂ H₁ h A
  τ₃ := invSESbChangeτ₃ q H₂ H₁ h A
  comm₁₂ := invSESbChangeτ₁_comp_f q H₂ H₁ h A
  comm₂₃ := invSESbChangeτ₂_comp_g q H₂ H₁ h A

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma invSESbChange_τ₁ (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    (invSESbChange q H₂ H₁ h A).τ₁ = invSESbChangeτ₁ q H₂ H₁ h A := rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma invSESbChange_τ₂ (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    (invSESbChange q H₂ H₁ h A).τ₂ = invSESbChangeτ₂ q H₂ H₁ h A := rfl

@[simp] lemma invSESbChange_τ₃ (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) :
    (invSESbChange q H₂ H₁ h A).τ₃ = invSESbChangeτ₃ q H₂ H₁ h A := rfl

set_option maxHeartbeats 1600000 in
-- heavy `whnf` on the dimension-shift invariants transport; measured >200000
/-- **Identity law (underlying linear map) for the middle (`τ₂`) leg of the SES `(b)`
change morphism.**  At `q = 𝟙 G` the underlying `k`-linear map of the middle change map
is the identity.  Note the source `Res (quotMap 𝟙) (…)` and target reps are only
*propositionally* equal (`quotMap 𝟙 ≠ 𝟙` definitionally), so the morphism itself is
not `𝟙`; we state and prove the equality of underlying linear maps.  `invSESbChangeτ₂`
unfolds to `quotInvariantsChange (𝟙) ≫ Q₂.map (shiftUpChange (𝟙))`; the second factor is
`𝟙` by `shiftUpChange_id` + `Functor.map_id`, and `quotInvariantsChange (𝟙)` is the
invariants inclusion of equal submodules, hence the identity on underlying vectors. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — identity law for the SES (b) middle leg
theorem invSESbChangeτ₂_id_hom (H : Subgroup G₁) [H.Normal]
    (h : H ≤ H.comap (MonoidHom.id G₁)) (A : Rep k G₁) :
    (invSESbChangeτ₂ (MonoidHom.id G₁) H H h A).hom.toLinearMap = LinearMap.id := by
  -- `shiftUpChange (𝟙)` is `𝟙` (same group), so its `Q₂`-image is `𝟙`.  Work in term mode:
  -- `rw`/`𝟙`-introduction would trip the `Rep.res (𝟙) (shiftUp A) = shiftUp A` wall.
  have hmid : (Rep.quotientToInvariantsFunctor k H).map (shiftUpChange (MonoidHom.id G₁) A)
      = 𝟙 ((Rep.quotientToInvariantsFunctor k H).obj (shiftUp A)) :=
    (congrArg (Rep.quotientToInvariantsFunctor k H).map (shiftUpChange_id A)).trans
      ((Rep.quotientToInvariantsFunctor k H).map_id _)
  have e : invSESbChangeτ₂ (MonoidHom.id G₁) H H h A
      = quotInvariantsChange (MonoidHom.id G₁) H H h (shiftUp A) :=
    ((invSESbChangeτ₂_eq (MonoidHom.id G₁) H H h A).trans
      (congrArg (quotInvariantsChange (MonoidHom.id G₁) H H h (shiftUp A) ≫ ·) hmid)).trans
      (Category.comp_id _)
  rw [e]
  ext x
  rfl

/-- **Identity law (underlying linear map) for the left (`τ₁`, image `B`) leg of the
SES `(b)` change morphism.**  At `q = 𝟙 G` the underlying `k`-linear map of the left
change map is the identity.  From the left square `invSESbChangeτ₁_comp_f`
(`τ₁ ≫ image.ι = (Res)(image.ι) ≫ τ₂`), pass to underlying linear maps
(`hom_comp_toLinearMap`, `res_map_hom_toLinearMap`), use the middle-leg identity
`invSESbChangeτ₂_id_hom`, and cancel the injective (mono) `image.ι` on the left. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — identity law for the SES (b) left (image) leg
theorem invSESbChangeτ₁_id_hom (H : Subgroup G₁) [H.Normal]
    (h : H ≤ H.comap (MonoidHom.id G₁)) (A : Rep k G₁) :
    (invSESbChangeτ₁ (MonoidHom.id G₁) H H h A).hom.toLinearMap = LinearMap.id := by
  have hmono : Mono (invSESb (Rep.res (MonoidHom.id G₁) A) H).f :=
    (invSESb_shortExact (Rep.res (MonoidHom.id G₁) A) H).mono_f
  have hinj : Function.Injective
      ⇑((invSESb (Rep.res (MonoidHom.id G₁) A) H).f).hom :=
    (Rep.mono_iff_injective _).1 hmono
  have key := invSESbChangeτ₁_comp_f (MonoidHom.id G₁) H H h A
  apply_fun (fun m => m.hom.toLinearMap) at key
  rw [hom_comp_toLinearMap, hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap,
    invSESbChangeτ₂_id_hom, LinearMap.id_comp] at key
  -- key : image.ι.toLin ∘ₗ τ₁.toLin = image.ι.toLin
  refine LinearMap.ext fun x => hinj ?_
  exact LinearMap.congr_fun key x

/-- **Composition law (underlying linear map) for the middle (`τ₂`) leg of the SES `(b)`
change morphism.**  For a composable pair `q₂ : G₂ →* G₁`, `q₁ : G₃ →* G₂` carrying
`H₃ ≤ H₂ ≤ H₁`, the middle change map at `q₂ ∘ q₁` factors (on underlying `k`-linear maps)
as the `Res (quotMap q₁)`-image of the map at `q₂` followed by the map at `q₁` (at
coefficient `Res q₂ A`).  As with the identity law the source `Res (quotMap …) (…)` reps
are only propositionally identified (`quotMap` is not a strict functor definitionally), so
we state the equality of underlying linear maps.  `invSESbChangeτ₂` unfolds to
`quotInvariantsChange (identity on vectors) ≫ Q.map (shiftUpChange)`, so on underlying
vectors both composites are the invariants inclusion followed by `shiftUpChange`, and the
law reduces to `shiftUpChange_comp` applied vectorwise. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — composition law for the SES (b) middle leg
theorem invSESbChangeτ₂_comp_hom {G₃ : Type u} [Group G₃]
    (q₂ : G₂ →* G₁) (q₁ : G₃ →* G₂)
    (H₃ : Subgroup G₃) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₃.Normal] [H₂.Normal] [H₁.Normal]
    (h₂₃ : H₂ ≤ H₁.comap q₂) (h₁₂ : H₃ ≤ H₂.comap q₁)
    (h₁₃ : H₃ ≤ H₁.comap (q₂.comp q₁)) (A : Rep k G₁) :
    (invSESbChangeτ₂ (q₂.comp q₁) H₃ H₁ h₁₃ A).hom.toLinearMap
      = ((Rep.resFunctor (quotMap q₁ H₃ H₂ h₁₂)).map (invSESbChangeτ₂ q₂ H₂ H₁ h₂₃ A)
          ≫ invSESbChangeτ₂ q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)).hom.toLinearMap := by
  have hsh := shiftUpChange_comp q₂ q₁ A
  apply_fun (fun m => m.hom.toLinearMap) at hsh
  rw [hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap] at hsh
  -- hsh : (shiftUpChange (q₂∘q₁) A).hom.toLin
  --        = (shiftUpChange q₁ (Res q₂ A)).hom.toLin ∘ₗ (shiftUpChange q₂ A).hom.toLin
  refine LinearMap.ext fun x => Subtype.ext ?_
  exact LinearMap.congr_fun hsh x.val

/-- **Composition law (underlying linear map) for the left (`τ₁`, image `B`) leg of the
SES `(b)` change morphism.**  For a composable pair `q₂ : G₂ →* G₁`, `q₁ : G₃ →* G₂`
carrying `H₃ ≤ H₂ ≤ H₁`, the left change map at `q₂ ∘ q₁` factors (on underlying `k`-linear
maps) as the `Res (quotMap q₁)`-image of the map at `q₂` followed by the map at `q₁`.
From the left square `invSESbChangeτ₁_comp_f` (`τ₁ ≫ image.ι = Res(image.ι) ≫ τ₂`) at each
of the three homomorphisms, pass to underlying linear maps, use the middle-leg composition
law `invSESbChangeτ₂_comp_hom`, and cancel the injective (mono) `image.ι` on the target. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — composition law for the SES (b) left (image) leg
theorem invSESbChangeτ₁_comp_hom {G₃ : Type u} [Group G₃]
    (q₂ : G₂ →* G₁) (q₁ : G₃ →* G₂)
    (H₃ : Subgroup G₃) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₃.Normal] [H₂.Normal] [H₁.Normal]
    (h₂₃ : H₂ ≤ H₁.comap q₂) (h₁₂ : H₃ ≤ H₂.comap q₁)
    (h₁₃ : H₃ ≤ H₁.comap (q₂.comp q₁)) (A : Rep k G₁) :
    (invSESbChangeτ₁ (q₂.comp q₁) H₃ H₁ h₁₃ A).hom.toLinearMap
      = ((Rep.resFunctor (quotMap q₁ H₃ H₂ h₁₂)).map (invSESbChangeτ₁ q₂ H₂ H₁ h₂₃ A)
          ≫ invSESbChangeτ₁ q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)).hom.toLinearMap := by
  -- The target image inclusion `ι₃` is a mono (injective on underlying vectors).
  have hinj : Function.Injective
      ⇑((invSESb (Rep.res (q₂.comp q₁) A) H₃).f).hom :=
    (Rep.mono_iff_injective _).1 (invSESb_shortExact (Rep.res (q₂.comp q₁) A) H₃).mono_f
  -- LHS ≫ ι₃, on underlying linear maps.
  have keyL := invSESbChangeτ₁_comp_f (q₂.comp q₁) H₃ H₁ h₁₃ A
  apply_fun (fun m => m.hom.toLinearMap) at keyL
  rw [hom_comp_toLinearMap, hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap] at keyL
  -- RHS ≫ ι₃, on underlying linear maps: peel with the two lower `_comp_f` squares.
  have keyR2 := invSESbChangeτ₁_comp_f q₂ H₂ H₁ h₂₃ A
  apply_fun (fun m => m.hom.toLinearMap) at keyR2
  rw [hom_comp_toLinearMap, hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap] at keyR2
  have keyR1 := invSESbChangeτ₁_comp_f q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)
  apply_fun (fun m => m.hom.toLinearMap) at keyR1
  rw [hom_comp_toLinearMap, hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap] at keyR1
  -- middle-leg composition law
  have hτ₂ := invSESbChangeτ₂_comp_hom q₂ q₁ H₃ H₂ H₁ h₂₃ h₁₂ h₁₃ A
  rw [hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap] at hτ₂
  refine LinearMap.ext fun x => hinj ?_
  -- Chain the four square identities pointwise; `.trans`/`congrArg` match up to defeq so no
  -- `rw` on the goal (whose composites are still folded) is needed.
  refine (LinearMap.congr_fun keyL x).trans ?_
  refine (LinearMap.congr_fun hτ₂ ((invSESb A H₁).f.hom.toLinearMap x)).trans ?_
  refine (congrArg (fun v => (invSESbChangeτ₂ q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)).hom.toLinearMap v)
      (LinearMap.congr_fun keyR2 x).symm).trans ?_
  exact (LinearMap.congr_fun keyR1 ((invSESbChangeτ₁ q₂ H₂ H₁ h₂₃ A).hom.toLinearMap x)).symm

-- `respectTransparency false`: the `(invSESb A H).X₂ = shiftUpInvariantsSC.X₃` object
-- identifications used through `invSESbChangeτ₂_eq`/`invSESbX₂Functor` are only defeq.
set_option backward.isDefEq.respectTransparency false in
/-- **Coefficient-naturality of the middle (`τ₂`) leg of the SES `(b)` change morphism.**
For `φ : M ⟶ N` in `Rep k G₁` the middle change map `invSESbChangeτ₂ q H₂ H₁ h` is
natural in the coefficient: the functoriality maps of `invSESbX₂Functor H₁` (over `G₁`,
pulled back along `q̄`) and `invSESbX₂Functor H₂` (over `G₂`, pulled back along `q`)
intertwine the change maps at `M` and `N`.  Since `invSESbChangeτ₂` unfolds
(`invSESbChangeτ₂_eq`) to `quotInvariantsChange (shiftUp -) ≫ Q₂.map (shiftUpChange -)`
and `invSESbX₂Functor.map φ = Q.map (shiftUpMap φ)`, the square reduces to
`quotInvariantsChange_naturality` (on `shiftUpMap φ`) followed by `shiftUpChange_naturality`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient-naturality of the SES (b) middle leg
theorem invSESbChangeτ₂_naturality (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) {M N : Rep k G₁} (φ : M ⟶ N) :
    (Rep.resFunctor (quotMap q H₂ H₁ h)).map ((invSESbX₂Functor (k := k) H₁).map φ)
        ≫ invSESbChangeτ₂ q H₂ H₁ h N
      = invSESbChangeτ₂ q H₂ H₁ h M
        ≫ (invSESbX₂Functor (k := k) H₂).map ((Rep.resFunctor q).map φ) := by
  have hX2M : (invSESbX₂Functor (k := k) H₁).map φ
      = (Rep.quotientToInvariantsFunctor k H₁).map (shiftUpMap φ) := rfl
  have hX2N : (invSESbX₂Functor (k := k) H₂).map ((Rep.resFunctor q).map φ)
      = (Rep.quotientToInvariantsFunctor k H₂).map (shiftUpMap ((Rep.resFunctor q).map φ)) := rfl
  rw [hX2M, hX2N, invSESbChangeτ₂_eq, invSESbChangeτ₂_eq, ← Category.assoc,
      quotInvariantsChange_naturality q H₂ H₁ h (shiftUpMap φ), Category.assoc,
      ← Functor.map_comp, shiftUpChange_naturality q φ, Functor.map_comp, ← Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- **Coefficient-naturality (underlying linear map) of the left (`τ₁`, image `B`) leg of
the SES `(b)` change morphism.**  For `φ : M ⟶ N` in `Rep k G₁` the left change map
`invSESbChangeτ₁ q H₂ H₁ h` is natural in the coefficient.  Because `invSESbChangeτ₁` is
built from `PreservesImage.iso` + `image.map`, a naive vectorwise `rfl` does not close it,
and the source `Res q̄ (…)` reps only propositionally match the functor objects, so — as
with the composition law `invSESbChangeτ₁_comp_hom` — we state the equality of underlying
linear maps.  Cancel the injective (mono) target inclusion `(invSESb (Res q N) H₂).f` and
chain, via the left square `invSESbChangeτ₁_comp_f` (`τ₁ ≫ f = Res(f) ≫ τ₂`) at `M` and `N`,
the naturality of the inclusion `invSESbFNatTrans` (`B ↪ A₁ᴴ`) over `H₁` and `H₂`, and the
middle-leg naturality `invSESbChangeτ₂_naturality`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient-naturality of the SES (b) left leg
theorem invSESbChangeτ₁_naturality (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) {M N : Rep k G₁} (φ : M ⟶ N) :
    ((Rep.resFunctor (quotMap q H₂ H₁ h)).map ((invSESbX₁Functor (k := k) H₁).map φ)
        ≫ invSESbChangeτ₁ q H₂ H₁ h N).hom.toLinearMap
      = (invSESbChangeτ₁ q H₂ H₁ h M
        ≫ (invSESbX₁Functor (k := k) H₂).map ((Rep.resFunctor q).map φ)).hom.toLinearMap := by
  have hinj : Function.Injective ⇑((invSESb (Rep.res q N) H₂).f).hom :=
    (Rep.mono_iff_injective _).1 (invSESb_shortExact (Rep.res q N) H₂).mono_f
  have keyN := invSESbChangeτ₁_comp_f q H₂ H₁ h N
  apply_fun (fun m => m.hom.toLinearMap) at keyN
  simp only [hom_comp_toLinearMap] at keyN
  have keyM := invSESbChangeτ₁_comp_f q H₂ H₁ h M
  apply_fun (fun m => m.hom.toLinearMap) at keyM
  simp only [hom_comp_toLinearMap] at keyM
  have hf₁ := (invSESbFNatTrans (k := k) H₁).naturality φ
  simp only [invSESbFNatTrans_app] at hf₁
  apply_fun (fun m => m.hom.toLinearMap) at hf₁
  simp only [hom_comp_toLinearMap] at hf₁
  have hf₂ := (invSESbFNatTrans (k := k) H₂).naturality ((Rep.resFunctor q).map φ)
  simp only [invSESbFNatTrans_app] at hf₂
  apply_fun (fun m => m.hom.toLinearMap) at hf₂
  simp only [hom_comp_toLinearMap] at hf₂
  have hτ₂ := invSESbChangeτ₂_naturality q H₂ H₁ h φ
  apply_fun (fun m => m.hom.toLinearMap) at hτ₂
  simp only [hom_comp_toLinearMap] at hτ₂
  simp only [hom_comp_toLinearMap]
  refine LinearMap.ext fun x => hinj ?_
  refine (LinearMap.congr_fun keyN
      (((invSESbX₁Functor (k := k) H₁).map φ).hom.toLinearMap x)).trans ?_
  refine (congrArg (fun v => (invSESbChangeτ₂ q H₂ H₁ h N).hom.toLinearMap v)
      (LinearMap.congr_fun hf₁ x)).trans ?_
  refine (LinearMap.congr_fun hτ₂ ((invSESb M H₁).f.hom.toLinearMap x)).trans ?_
  refine (congrArg (fun v => ((invSESbX₂Functor (k := k) H₂).map
        ((Rep.resFunctor q).map φ)).hom.toLinearMap v)
      (LinearMap.congr_fun keyM x).symm).trans ?_
  exact (LinearMap.congr_fun hf₂ ((invSESbChangeτ₁ q H₂ H₁ h M).hom.toLinearMap x)).symm

end GroupChangeInvSESb

section GroupChangeKerInflationPcat

variable {k : Type u} [CommRing k] {G H : Type u} [Group G] [Group H]

set_option backward.isDefEq.respectTransparency false in
/-- **Cross-group functoriality of `groupCohomology.map`, right factor over the source
group.**  For `f : G →* H`, `φ : Res f A ⟶ B` (with `A` over `H`, `B, C` over `G`) and a
same-(source-)group morphism `ψ : B ⟶ C`, the change-of-group map `map f φ` postcomposed
with the intra-group functoriality `map (𝟙 G) ψ` is the change-of-group map of the
composite `φ ≫ ψ`.  A specialisation of `groupCohomology.map_comp` with `g := 𝟙 G` that
avoids the `resFunctor (𝟙)`/`f.comp 𝟙` unfolding (which is heavy under this file's reduced
transparency); proved directly from `HomologicalComplex.homologyMap_comp` since
`cochainsMap f (φ ≫ ψ) = cochainsMap f φ ≫ cochainsMap (𝟙) ψ` by `rfl`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — map f φ ≫ map id ψ = map f (φ ≫ ψ)
theorem map_comp_id (f : G →* H) {A : Rep k H} {B C : Rep k G}
    (φ : Rep.res f A ⟶ B) (ψ : B ⟶ C) (n : ℕ) :
    groupCohomology.map f φ n ≫ groupCohomology.map (MonoidHom.id G) ψ n
      = groupCohomology.map f (φ ≫ ψ) n :=
  (HomologicalComplex.homologyMap_comp (groupCohomology.cochainsMap f φ)
    (groupCohomology.cochainsMap (MonoidHom.id G) ψ) n).symm

/-- **Cross-group functoriality of `groupCohomology.map`, left factor over the target
group.**  For `g : G →* H`, a same-(target-)group morphism `φ : A ⟶ B` (both over `H`) and
`ψ : Res g B ⟶ C` (`C` over `G`), the intra-group functoriality `map (𝟙 H) φ` precomposed
with the change-of-group map `map g ψ` is the change-of-group map of the composite
`(Res g)(φ) ≫ ψ`.  A specialisation of `groupCohomology.map_comp` with `f := 𝟙 H`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — map id φ ≫ map g ψ = map g (Res g φ ≫ ψ)
theorem map_id_comp' (g : G →* H) {A B : Rep k H} {C : Rep k G}
    (φ : A ⟶ B) (ψ : Rep.res g B ⟶ C) (n : ℕ) :
    groupCohomology.map (MonoidHom.id H) φ n ≫ groupCohomology.map g ψ n
      = groupCohomology.map g ((Rep.resFunctor g).map φ ≫ ψ) n :=
  (HomologicalComplex.homologyMap_comp (groupCohomology.cochainsMap (MonoidHom.id H) φ)
    (groupCohomology.cochainsMap g ψ) n).symm

variable {G₁ G₂ : Type u} [Group G₁] [Group G₂]

set_option backward.isDefEq.respectTransparency false in
/-- **Change-of-group naturality square for the recursion factor `kerInfShiftPcat`.**

Along a quotient surjection `q : G₂ →* G₁` carrying `H₂` into `H₁` (`h : H₂ ≤ H₁.comap q`),
the map `kerInfShiftPcat A H m` — the `.g` of `mapShortComplex₁ (invSESb_shortExact) rfl`,
i.e. the `G/H`-cohomology map `Hᵐ⁺¹(G/H, B) ⟶ Hᵐ⁺¹(G/H, A₁ᴴ)` induced by the `(b)`-SES
inclusion `invSESb.f : B ↪ A₁ᴴ` (`InflationRestriction.lean:3796`) — intertwines the
change-of-group maps `groupCohomology.map q̄` on its source `B`-term (via `invSESbChange.τ₁`)
and its target `A₁ᴴ`-term (via `invSESbChange.τ₂`):
```
Hᵐ⁺¹(G₁/H₁, B₁) --kerInfShiftPcat A H₁ m--> Hᵐ⁺¹(G₁/H₁, A₁ᴴ)
     | map q̄ τ₁                             | map q̄ τ₂
     v                                    v
Hᵐ⁺¹(G₂/H₂, B₂) --kerInfShiftPcat (Res q A) H₂ m--> Hᵐ⁺¹(G₂/H₂, A₂ᴴ)
```
Since `kerInfShiftPcat A H m` is definitionally `groupCohomology.map (𝟙 (G/H)) (invSESb A H).f
(m+1)`, both composites unfold via `map_comp_id`/`map_id_comp'` to `map q̄ (·) (m+1)` and the
commuting square is exactly `comm₁₂` of the `(b)`-SES change morphism `invSESbChange`
(`GroupChangeInvSESb`).  This is the naturality input to the left-term transition map
`kerInfShiftKerPcatFunctorChange`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group square for kerInfShiftPcat
theorem kerInfShiftPcat_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1)
        ≫ kerInfShiftPcat (Rep.res q A) H₂ m
      = kerInfShiftPcat A H₁ m
        ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₂) (m + 1) := by
  have e1 := map_comp_id (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁)
    (invSESb (Rep.res q A) H₂).f (m + 1)
  have e2 := map_id_comp' (quotMap q H₂ H₁ h) (invSESb A H₁).f
    ((invSESbChange q H₂ H₁ h A).τ₂) (m + 1)
  exact e1.trans ((congrArg (fun φ => groupCohomology.map (quotMap q H₂ H₁ h) φ (m + 1))
    (invSESbChange q H₂ H₁ h A).comm₁₂).trans e2.symm)

set_option backward.isDefEq.respectTransparency false in
/-- **Left-term (`kerInfShiftKerPcatFunctor`) transition map of the recursion SES under
change of group.**

The left term of the recursion short exact sequence is
`(kerInfShiftKerPcatFunctor H m).obj A = kernel (kerInfShiftPcat A H m)`
(`kerInfShiftKerPcatFunctor_obj`, `InflationRestriction.lean:4906`).  Along a quotient
surjection `q : G₂ →* G₁` carrying `H₂` into `H₁` (`h : H₂ ≤ H₁.comap q`) the transition map
is induced by `kernel.map` from the change-of-group naturality square
`kerInfShiftPcat_change_square`, whose horizontal legs are the change-of-group maps
`groupCohomology.map q̄` on the source `B`-term (`invSESbChange.τ₁`) and target `A₁ᴴ`-term
(`invSESbChange.τ₂`) of the `(b)`-SES.

This is the third and final recursion-SES-term transition map along a quotient surjection,
completing the two already in this module: the MIDDLE term
(`kerInflationFunctorChange q H₂ H₁ h A (m+2)`) and the RIGHT term
(`kerInflationShiftFunctorChange q H₂ H₁ h A m`).  Mirrors `kerInflationFunctorChange`.
No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — left-leg transition map of the recursion SES
noncomputable def kerInfShiftKerPcatFunctorChange (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    (kerInfShiftKerPcatFunctor (k := k) H₁ m).obj A ⟶
      (kerInfShiftKerPcatFunctor (k := k) H₂ m).obj (Rep.res q A) :=
  kernel.map (kerInfShiftPcat A H₁ m) (kerInfShiftPcat (Rep.res q A) H₂ m)
    (groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1))
    (groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₂) (m + 1))
    (kerInfShiftPcat_change_square q H₂ H₁ h A m).symm

set_option backward.isDefEq.respectTransparency false in
/-- The left-term transition map is compatible with the kernel inclusions `kernel.ι`
(which land in the source cohomology `Hᵐ⁺¹(G/H, B)`): composing with the codomain inclusion
`kernel.ι (kerInfShiftPcat (Res q A) H₂ m)` recovers the domain inclusion
`kernel.ι (kerInfShiftPcat A H₁ m)` followed by the change-of-group map
`groupCohomology.map q̄ (invSESbChange.τ₁)` on the source `B`-term.  This is `kernel.lift_ι`
for the `kernel.map` defining `kerInfShiftKerPcatFunctorChange` (analogue of
`kerInflationFunctorChange_comp_ι`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — left-leg transition map vs. kernel.ι
@[reassoc] lemma kerInfShiftKerPcatFunctorChange_comp_ι (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInfShiftKerPcatFunctorChange q H₂ H₁ h A m ≫ kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m)
      = kernel.ι (kerInfShiftPcat A H₁ m)
        ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1) := by
  rw [kerInfShiftKerPcatFunctorChange]
  exact kernel.lift_ι _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- **Change-of-group square of the LEFT δ-epimorphism `kerInfShiftLeftEpi`.**

Along a quotient surjection `q : G₂ →* G₁` carrying `H₂` into `H₁`
(`h : H₂ ≤ H₁.comap q`), the δ-epimorphism `kerInfShiftLeftEpi`
(`δ ↠ kernel (kerInfShiftPcat)`) intertwines the change-of-group map on its source
`Hᵐ(G/H, H¹(H,A))`-term (`groupCohomology.map q̄` along the `(b)`-SES `H¹`-leg
`invSESbChange.τ₃`) and the change-of-group map on its target `kernel (kerInfShiftPcat)`
(the LEFT-term transition map `kerInfShiftKerPcatFunctorChange`):
```
  Hᵐ(G₁/H₁, H¹(H₁,A)) --kerInfShiftLeftEpi A H₁ m--> ker (kerInfShiftPcat A H₁ m)
   | map q̄ (invSESbChange.τ₃)                        | kerInfShiftKerPcatFunctorChange
   v                                                v
  Hᵐ(G₂/H₂, H¹(H₂,Res q A)) --kerInfShiftLeftEpi (Res q A) H₂ m-->
      ker (kerInfShiftPcat (Res q A) H₂ m)
```
This is the LEFT/`(b)`-δ analogue of `kerInflationRecMono_change_square` (the MIDDLE-leg
recursion-mono change square).  It is proved by `cancel_mono (kernel.ι …)`: both δ-epis
collapse to the LES connecting map `δ = (mapShortComplex₁ (invSESb_shortExact …) rfl).f`
(`kerInfShiftLeftEpi_comp_ι`) and the LEFT transition map collapses to the source-`B`-term
change map (`kerInfShiftKerPcatFunctorChange_comp_ι`), so the square becomes the
cross-group connecting-map naturality `map_comm_δ` on the `(b)`-SES change morphism
`invSESbChange` (whose three coefficient legs `τ₁/τ₂/τ₃` and two commuting squares are its
fields).  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group square, LEFT δ-epi
theorem kerInfShiftLeftEpi_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    groupCohomology.map (quotMap q H₂ H₁ h) (invSESbChangeτ₃ q H₂ H₁ h A) m
        ≫ kerInfShiftLeftEpi (Rep.res q A) H₂ m
      = kerInfShiftLeftEpi A H₁ m
        ≫ kerInfShiftKerPcatFunctorChange q H₂ H₁ h A m := by
  refine (cancel_mono (kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m))).1 ?_
  rw [Category.assoc, kerInfShiftLeftEpi_comp_ι, Category.assoc,
    kerInfShiftKerPcatFunctorChange_comp_ι, kerInfShiftLeftEpi_comp_ι_assoc]
  -- The square is now the cross-group connecting-map naturality on the `(b)`-SES morphism.
  exact map_comm_δ (quotMap q H₂ H₁ h) (invSESb_shortExact A H₁)
    (invSESb_shortExact (Rep.res q A) H₂)
    ((invSESbChange q H₂ H₁ h A).τ₁) ((invSESbChange q H₂ H₁ h A).τ₂)
    ((invSESbChange q H₂ H₁ h A).τ₃)
    (invSESbChange q H₂ H₁ h A).comm₁₂.symm (invSESbChange q H₂ H₁ h A).comm₂₃.symm m (m + 1) rfl

/-- **Identity law for the left-leg (`kerInfShiftKerPcat`) inflation-kernel change map.**
At `q = 𝟙 G` the change map is the identity.  Reduce via `cancel_mono (kernel.ι …)` and
`kerInfShiftKerPcatFunctorChange_comp_ι` to the `groupCohomology.map` identity law on the
source `B`-term, which needs the identity law for the `(b)`-SES change-morphism leg
`invSESbChange.τ₁` at `q = 𝟙`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — identity law for the ker-Pcat change map
theorem kerInfShiftKerPcatFunctorChange_change_id (H : Subgroup G₁) [H.Normal]
    (h : H ≤ H.comap (MonoidHom.id G₁)) (A : Rep k G₁) (m : ℕ) :
    kerInfShiftKerPcatFunctorChange (MonoidHom.id G₁) H H h A m = 𝟙 _ := by
  have hmap : groupCohomology.map (quotMap (MonoidHom.id G₁) H H h)
      ((invSESbChange (MonoidHom.id G₁) H H h A).τ₁) (m + 1)
      = groupCohomology.map (MonoidHom.id (G₁ ⧸ H))
          (𝟙 ((invSESb (Rep.res (MonoidHom.id G₁) A) H).X₁)) (m + 1) := by
    refine map_hom_congr ?_ _ _ ?_ (m + 1)
    · ext g; rfl
    · rw [invSESbChange_τ₁, invSESbChangeτ₁_id_hom]; rfl
  -- Compose in term mode so the intermediate `map (𝟙) (𝟙 image)` (whose type is only
  -- defeq up to `Rep.res (𝟙)` on an image object) never re-elaborates in a `rw` goal.
  have hid : groupCohomology.map (quotMap (MonoidHom.id G₁) H H h)
      ((invSESbChange (MonoidHom.id G₁) H H h A).τ₁) (m + 1)
      = 𝟙 (groupCohomology ((invSESb (Rep.res (MonoidHom.id G₁) A) H).X₁) (m + 1)) :=
    hmap.trans (groupCohomology.map_id (m + 1))
  refine (cancel_mono (kernel.ι (kerInfShiftPcat (Rep.res (MonoidHom.id G₁) A) H m))).1 ?_
  refine (kerInfShiftKerPcatFunctorChange_comp_ι (MonoidHom.id G₁) H H h A m).trans ?_
  -- Finish in term mode: rewriting the change map to `𝟙` via `rw` would re-elaborate
  -- `kernel.ι ≫ 𝟙` and hit the `groupCohomology (invSESb …).X₁ = (mapShortComplex₁ …).X₂`
  -- transparency wall; `congrArg` + `Category.(comp|id)_comp` avoid it.
  refine (congrArg (kernel.ι (kerInfShiftPcat A H m) ≫ ·) hid).trans ?_
  exact (Category.comp_id _).trans (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Composition law for the left-leg (`kerInfShiftKerPcat`) inflation-kernel change map.**
For `q₂ : G₂ →* G₁`, `q₁ : G₃ →* G₂` carrying `H₃ ≤ H₂ ≤ H₁` the change map at `q₂ ∘ q₁`
factors as the change map at `q₂` followed by the change map at `q₁` (at coefficient
`Res q₂ A`).  Reduce via `cancel_mono (kernel.ι …)` and
`kerInfShiftKerPcatFunctorChange_comp_ι` to the `groupCohomology.map` composition law on the
source `B`-term, which needs the composition law for the `(b)`-SES change-morphism leg
`invSESbChange.τ₁`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — composition law for the ker-Pcat change map
theorem kerInfShiftKerPcatFunctorChange_change_comp {G₃ : Type u} [Group G₃]
    (q₂ : G₂ →* G₁) (q₁ : G₃ →* G₂)
    (H₃ : Subgroup G₃) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₃.Normal] [H₂.Normal] [H₁.Normal]
    (h₂₃ : H₂ ≤ H₁.comap q₂) (h₁₂ : H₃ ≤ H₂.comap q₁)
    (h₁₃ : H₃ ≤ H₁.comap (q₂.comp q₁)) (A : Rep k G₁) (m : ℕ) :
    kerInfShiftKerPcatFunctorChange (q₂.comp q₁) H₃ H₁ h₁₃ A m
      = kerInfShiftKerPcatFunctorChange q₂ H₂ H₁ h₂₃ A m
        ≫ kerInfShiftKerPcatFunctorChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A) m := by
  -- Mirror `kerInflationFunctorChange_change_comp`: reduce via `cancel_mono (kernel.ι …)` and
  -- `kerInfShiftKerPcatFunctorChange_comp_ι` to the `groupCohomology.map` composition law on
  -- the source `B`-term, whose coefficient composition law is `invSESbChangeτ₁_comp_hom`.
  have hmap : groupCohomology.map (quotMap (q₂.comp q₁) H₃ H₁ h₁₃)
        ((invSESbChange (q₂.comp q₁) H₃ H₁ h₁₃ A).τ₁) (m + 1)
      = groupCohomology.map (quotMap q₂ H₂ H₁ h₂₃) ((invSESbChange q₂ H₂ H₁ h₂₃ A).τ₁) (m + 1)
        ≫ groupCohomology.map (quotMap q₁ H₃ H₂ h₁₂)
            ((invSESbChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)).τ₁) (m + 1) := by
    rw [← groupCohomology.map_comp]
    refine map_hom_congr ?_ _ _ ?_ (m + 1)
    · ext g; rfl
    · exact invSESbChangeτ₁_comp_hom q₂ q₁ H₃ H₂ H₁ h₂₃ h₁₂ h₁₃ A
  -- Everything below is TERM MODE (calc with `congrArg`/`Category.assoc` terms): a tactic
  -- `rw [hmap]`/`rw [Category.assoc]` would re-typecheck the `map … τ₁` composite under
  -- `instances` transparency, where the `τ₁` domain `((invSESb A H₁).map (resFunctor …)).X₁`
  -- is not visibly defeq to `Rep.res (quotMap …) (invSESb A H₁).X₁` and rewriting fails.
  refine (cancel_mono (kernel.ι (kerInfShiftPcat (Rep.res (q₂.comp q₁) A) H₃ m))).1 ?_
  have hcomb :
      kerInfShiftKerPcatFunctorChange (q₂.comp q₁) H₃ H₁ h₁₃ A m
          ≫ kernel.ι (kerInfShiftPcat (Rep.res (q₂.comp q₁) A) H₃ m)
      = kernel.ι (kerInfShiftPcat A H₁ m)
          ≫ (groupCohomology.map (quotMap q₂ H₂ H₁ h₂₃) ((invSESbChange q₂ H₂ H₁ h₂₃ A).τ₁) (m + 1)
            ≫ groupCohomology.map (quotMap q₁ H₃ H₂ h₁₂)
                ((invSESbChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)).τ₁) (m + 1)) :=
        (kerInfShiftKerPcatFunctorChange_comp_ι (q₂.comp q₁) H₃ H₁ h₁₃ A m).trans
          (congrArg (kernel.ι (kerInfShiftPcat A H₁ m) ≫ ·) hmap)
  refine hcomb.trans ?_
  refine Eq.symm ?_
  -- Reassociate in TACTIC mode via `refine … .trans ?_`: expected-type propagation solves the
  -- `Category.assoc _ _ _` object underscores that a bare term-mode `calc` leaves as metavars
  -- (the `τ₁` coefficient's non-syntactic domain otherwise defeats calc's `Trans` synthesis).
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (kerInfShiftKerPcatFunctorChange q₂ H₂ H₁ h₂₃ A m ≫ ·)
      (kerInfShiftKerPcatFunctorChange_comp_ι q₁ H₃ H₂ h₁₂ (Rep.res q₂ A) m)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ groupCohomology.map (quotMap q₁ H₃ H₂ h₁₂)
        ((invSESbChange q₁ H₃ H₂ h₁₂ (Rep.res q₂ A)).τ₁) (m + 1))
      (kerInfShiftKerPcatFunctorChange_comp_ι q₂ H₂ H₁ h₂₃ A m)).trans ?_
  exact Category.assoc _ _ _

end GroupChangeKerInflationPcat

section GroupChangeRecSquares

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]

/-- **Abstract pasting of the four constituent squares of `inf_shiftUp_change_square`.**

Pure category algebra: given the four commuting cells (`e1` the `map_comp_id` split, `e2`
the `inf_naturality` square, `e3` the `inf_change_of_group` square, `e4` the final
`map_comp_id`/`id_comp` collapse), the outer square commutes.  Isolating this as a lemma over
*abstract* objects/arrows is what makes `inf_shiftUp_change_square` elaborate: every
composition here is formed over metavariable objects, so no composite is ever built *fresh* at
the `shiftUp A` coefficient (whose cokernel `whnf` diverges past 1M heartbeats).  The concrete
instantiation only *reads* arrows off already-elaborated hypotheses (ELABORATION.md technique
11 + 4). -/
private lemma inf_shiftUp_change_square_paste {C : Type*} [Category C]
    {P Q R S U W : C}
    {Mφ : P ⟶ Q} {Mψ : Q ⟶ R} {M : P ⟶ R} {Inf₂ : R ⟶ S}
    {Infm : Q ⟶ U} {Msh : U ⟶ S} {Inf₁ : P ⟶ W} {Mq1 : W ⟶ U} {MqSh : W ⟶ S}
    (e1 : Mφ ≫ Mψ = M) (e2 : Mψ ≫ Inf₂ = Infm ≫ Msh)
    (e3 : Mφ ≫ Infm = Inf₁ ≫ Mq1) (e4 : Mq1 ≫ Msh = MqSh) :
    M ≫ Inf₂ = Inf₁ ≫ MqSh := by
  rw [← e1, Category.assoc, e2, ← Category.assoc, e3, Category.assoc, e4]

/-- **RIGHT factor `Q = inf (shiftUp ·) H (m+1)` of the composite change square.**

The change-of-group square for the shifted-coefficient inflation `inf (shiftUp ·) H (m+1)`:
the middle change map `invSESbChange.τ₂` on the `A₁ᴴ`-term intertwines the shifted-
coefficient inflations over `G₁` and `G₂` with the shifted-coefficient change map
`groupCohomology.map q (shiftUpChange q A) (m+1)`.

Proof (mirrors `inf_change_of_group`): unfold both `inf`s to `groupCohomology.map (mk' H)
(coefficient inclusion)`, fold each side into a single `groupCohomology.map` via
`groupCohomology.map_comp` (which owns the cross-group seam), then reduce to the equality of
group homs `q̄ ∘ mk'_{H₂} = mk'_{H₁} ∘ q` (`quotMap_comp_mk'`) and the coefficient-hom equality
`map_hom_congr`.  On underlying vectors both coefficient composites are
`shiftUpChange q A` restricted to the `H₁`-invariants of `shiftUp A`: the `τ₂` side inflates
via `quotInvariantsChange` (identity on vectors) then the `H₂`-invariants image of
`shiftUpChange`, while the `shiftUpChange` side includes the invariants (identity on vectors)
then applies `shiftUpChange`.  Both are `shiftUpChange.hom ∘ inclusion`, so the check is `rfl`
at the element level (ELABORATION.md technique 7).  Extracted from
`kerInfShiftKerComp_change_square` for its own elaboration budget. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change square for Q = inf (shiftUp ·)
theorem inf_shiftUp_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₂) (m + 1)
        ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1)
      = inf (shiftUp.{u, u} A) H₁ (m + 1)
        ≫ groupCohomology.map q (shiftUpChange q A) (m + 1) := by
  -- The mathematical route is the paste of two squares: `map_comp_id` splits
  -- `map q̄ τ₂ = map q̄ (quotInvariantsChange (shiftUp A)) ≫ map id (Q₂.map (shiftUpChange q A))`
  -- (using `invSESbChangeτ₂_eq`), `inf_naturality` (coefficient hom `s = shiftUpChange q A`)
  -- and `inf_change_of_group` (coefficient `shiftUp A`) supply the two constituent squares, and
  -- `map_comp_id` + `Category.id_comp` collapse `map q 𝟙 ≫ map id s` to `map q s`.
  -- ELABORATION WALL & FIX.  Realising this route *inline* forces Lean to build a fresh
  -- composition at the coefficient `shiftUp A` (a cokernel/colimit); that `whnf`s
  -- `getColimitCocone` and diverges past 1M heartbeats (MEASURED: the `congrArg`/`rw` route
  -- times out at `whnf`).  The fix (ELABORATION.md technique 11 + 4) is to never form a
  -- composite fresh at `shiftUp A`: assemble the four constituent squares as already-elaborated
  -- `have`s (each merely *instantiates* an already-proved lemma — pure substitution, cheap),
  -- then paste them with the abstract `inf_shiftUp_change_square_paste`, whose compositions are
  -- over metavariable objects.  All residual defeqs are ones already discharged in the
  -- statement / in `invSESbChangeτ₂_eq`, so nothing re-`whnf`s the diverging cokernel.
  -- Assemble the four constituent squares as already-elaborated hypotheses, then paste them
  -- with the abstract `inf_shiftUp_change_square_paste`.  Building each `have` only
  -- *instantiates* an already-proved lemma (pure substitution, no fresh composite at the
  -- `shiftUp A` coefficient), so none of them `whnf`s the diverging cokernel; the abstract
  -- paste then combines them over metavariable objects.
  -- e1: `map_comp_id` splits `map q̄ τ₂`; retarget its RHS to the `τ₂` coefficient so the
  --     outer object stays the cheap `(invSESb ·).X₂` form (matching the goal/statement).
  have e1 := (map_comp_id (quotMap q H₂ H₁ h)
      (quotInvariantsChange q H₂ H₁ h (shiftUp.{u, u} A))
      ((Rep.quotientToInvariantsFunctor k H₂).map (shiftUpChange q A)) (m + 1)).trans
    (congrArg (fun t => groupCohomology.map (quotMap q H₂ H₁ h) t (m + 1))
      (invSESbChangeτ₂_eq q H₂ H₁ h A).symm)
  -- e2: naturality of inflation in the coefficient hom `shiftUpChange q A`.
  have e2 := inf_naturality (shiftUpChange q A) H₂ (m + 1)
  -- e3: the already-proved change-of-group square at coefficient `shiftUp A`.
  have e3 := inf_change_of_group q H₂ H₁ h (shiftUp.{u, u} A) (m + 1)
  -- e4: `map_comp_id` + `id_comp` collapse `map q 𝟙 ≫ map id (shiftUpChange)` to
  --     `map q (shiftUpChange q A)`.
  have e4 := (map_comp_id q (𝟙 (Rep.res q (shiftUp.{u, u} A))) (shiftUpChange q A) (m + 1)).trans
    (congrArg (fun t => groupCohomology.map q t (m + 1)) (Category.id_comp (shiftUpChange q A)))
  exact inf_shiftUp_change_square_paste e1 e2 e3 e4

/-- **Change-of-group square for the composite `Pcat ≫ Q` of the dimension-shift reduction.**

Along a quotient surjection `q : G₂ →* G₁` carrying `H₂` into `H₁`
(`h : H₂ ≤ H₁.comap q`), the composite `kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m+1)`
(whose kernel is the middle term `kerInfShiftKerCompFunctor.obj A` of the
kernel-of-composite short complex) intertwines the change-of-group map
`groupCohomology.map q̄ (invSESbChange.τ₁) (m+1)` on its source `B`-term with the map
`groupCohomology.map q (shiftUpChange q A) (m+1)` on its target `Hᵐ⁺¹(G, shiftUp A)`.

This square is the paste of the already-proved `kerInfShiftPcat_change_square` (LEFT factor
`Pcat`) with the change square for `Q = inf (shiftUp ·) H (m+1)` (`inf_shiftUp_change_square`).
It is the naturality input to the intermediate change-of-group map
`kerInfShiftKerCompFunctorChange` on the kernel-of-composite term.  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group square for Pcat ≫ Q
theorem kerInfShiftKerComp_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1)
        ≫ (kerInfShiftPcat (Rep.res q A) H₂ m
            ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1))
      = (kerInfShiftPcat A H₁ m ≫ inf (shiftUp.{u, u} A) H₁ (m + 1))
        ≫ groupCohomology.map q (shiftUpChange q A) (m + 1) := by
  -- LEFT factor `Pcat`: the already-proved change square for `kerInfShiftPcat`.
  have sq1 := kerInfShiftPcat_change_square q H₂ H₁ h A m
  -- RIGHT factor `Q = inf (shiftUp ·) H (m+1)`: the extracted change square.
  have sq2 := inf_shiftUp_change_square q H₂ H₁ h A m
  -- Paste the two squares.  Term-mode associativity chaining (`rw`/`calc` on these
  -- defeq-fragile composites trip the transparency motive check).
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1)) sq1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (kerInfShiftPcat A H₁ m ≫ ·) sq2).trans ?_
  exact (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Intermediate change-of-group map on the kernel-of-composite term `kernel (Pcat ≫ Q)`.**

Along a quotient surjection `q : G₂ →* G₁` carrying `H₂` into `H₁`
(`h : H₂ ≤ H₁.comap q`), the map on the middle term `kerInfShiftKerCompFunctor.obj A =
kernel (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m+1))` induced via `kernel.map` from the
composite change-of-group square `kerInfShiftKerComp_change_square`.  Its source leg is the
change map on the `B`-term (`invSESbChange.τ₁`, shared with the LEFT-term transition map
`kerInfShiftKerPcatFunctorChange`), its target leg the shifted-coefficient change map
`groupCohomology.map q (shiftUpChange q A) (m+1)`.

This is the shared change-of-group map through which both squares of the recursion SES
factor: the LEFT↪MIDDLE square (`kerInflationRecMono_change_square`) via
`kerInfShiftKerCompMono_change_square` and `kerInflationRecMiddleIso_change_square`; the
profinite layer transport consumer reuses it.  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group map on kernel (Pcat ≫ Q)
noncomputable def kerInfShiftKerCompFunctorChange (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kernel (kerInfShiftPcat A H₁ m ≫ inf (shiftUp.{u, u} A) H₁ (m + 1)) ⟶
      kernel (kerInfShiftPcat (Rep.res q A) H₂ m
        ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1)) :=
  kernel.map (kerInfShiftPcat A H₁ m ≫ inf (shiftUp.{u, u} A) H₁ (m + 1))
    (kerInfShiftPcat (Rep.res q A) H₂ m ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1))
    (groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1))
    (groupCohomology.map q (shiftUpChange q A) (m + 1))
    (kerInfShiftKerComp_change_square q H₂ H₁ h A m).symm

set_option backward.isDefEq.respectTransparency false in
/-- The intermediate kernel-of-composite change map `kerInfShiftKerCompFunctorChange` is
compatible with the kernel inclusions `kernel.ι (Pcat ≫ Q)`: composing with the codomain
inclusion recovers the domain inclusion followed by the source leg
`groupCohomology.map q̄ (invSESbChange.τ₁) (m+1)`.  This is `kernel.lift_ι` for the
`kernel.map` defining `kerInfShiftKerCompFunctorChange`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — kernel-of-composite change vs. kernel.ι
@[reassoc] lemma kerInfShiftKerCompFunctorChange_comp_ι (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInfShiftKerCompFunctorChange q H₂ H₁ h A m
        ≫ kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
            ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1))
      = kernel.ι (kerInfShiftPcat A H₁ m ≫ inf (shiftUp.{u, u} A) H₁ (m + 1))
        ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1) := by
  rw [kerInfShiftKerCompFunctorChange]
  exact kernel.lift_ι _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- **(i) Compatibility of `kerInfShiftKerCompMono` with the LEFT transition map and the
intermediate change-of-group map.**

The canonical mono `kerInfShiftKerCompMono` (`ker Pcat ↪ ker (Pcat ≫ Q)`) intertwines the
LEFT-term transition map `kerInfShiftKerPcatFunctorChange` and the intermediate
kernel-of-composite change map `kerInfShiftKerCompFunctorChange`:
```
  ker Pcat_A       --Mono A H₁ m-->      ker (Pcat_A ≫ Q_A)
   | LEFT change (kerInfShiftKerPcatFunctorChange)   | intermediate change (…CompFunctorChange)
   v                                                v
  ker Pcat_R       --Mono (Res q A) H₂ m--> ker (Pcat_R ≫ Q_R)
```
Both `kernel.map`s, so provable by `cancel_mono (kernel.ι …)` from
`kerInfShiftKerPcatFunctorChange_comp_ι` and `kernel.lift_ι`.  Deferred to the child
task. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — LEFT vs. kernel-of-composite change square
theorem kerInfShiftKerCompMono_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInfShiftKerPcatFunctorChange q H₂ H₁ h A m ≫ kerInfShiftKerCompMono (Rep.res q A) H₂ m
      = kerInfShiftKerCompMono A H₁ m ≫ kerInfShiftKerCompFunctorChange q H₂ H₁ h A m := by
  -- Both composites are morphisms into the kernel of `Pcat_R ≫ Q_R`; cancel `kernel.ι` and peel
  -- each leg with its `kernel.lift`/`kernel.map` factorisation.
  -- Codomain kernel-inclusion factorisations of the two `kerInfShiftKerCompMono`s (source leg
  -- `𝟙`) and of the intermediate change map (source leg `map q̄ τ₁`).  `erw` is used to bridge the
  -- `HasKernel` instance diamond on the composite kernel `Pcat ≫ Q`.
  have hMono_R : kerInfShiftKerCompMono (Rep.res q A) H₂ m
      ≫ kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
          ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1))
      = kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m) := by
    simp [kerInfShiftKerCompMono]
  have hMono_A : kerInfShiftKerCompMono A H₁ m
      ≫ kernel.ι (kerInfShiftPcat A H₁ m ≫ inf (shiftUp.{u, u} A) H₁ (m + 1))
      = kernel.ι (kerInfShiftPcat A H₁ m) := by
    simp [kerInfShiftKerCompMono]
  have hComp : kerInfShiftKerCompFunctorChange q H₂ H₁ h A m
      ≫ kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
          ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1))
      = kernel.ι (kerInfShiftPcat A H₁ m ≫ inf (shiftUp.{u, u} A) H₁ (m + 1))
          ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1) := by
    rw [kerInfShiftKerCompFunctorChange]
    exact kernel.lift_ι _ _ _
  -- Reduce each side (post-composed with the codomain `kernel.ι`) to the common value
  -- `κ (Pcat_A) ≫ map q̄ τ₁`, then finish by transitivity up to defeq (`exact`).
  have hLHS : (kerInfShiftKerPcatFunctorChange q H₂ H₁ h A m
          ≫ kerInfShiftKerCompMono (Rep.res q A) H₂ m)
        ≫ kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
            ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1))
      = kernel.ι (kerInfShiftPcat A H₁ m)
          ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1) := by
    rw [Category.assoc]
    erw [hMono_R]
    exact kerInfShiftKerPcatFunctorChange_comp_ι q H₂ H₁ h A m
  have hRHS : (kerInfShiftKerCompMono A H₁ m ≫ kerInfShiftKerCompFunctorChange q H₂ H₁ h A m)
        ≫ kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
            ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1))
      = kernel.ι (kerInfShiftPcat A H₁ m)
          ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1) := by
    rw [Category.assoc]
    erw [hComp]
    erw [reassoc_of% hMono_A]
  -- Both composites are morphisms into `kernel (Pcat_R ≫ Q_R)`; cancel `kernel.ι`.
  refine (cancel_mono (kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
      ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1)))).1 ?_
  exact hLHS.trans hRHS.symm

-- `respectTransparency false`: the `(invSESa ·).f/.g/.Xᵢ = shiftUpInvariantsSC/image` object
-- and morphism identifications the `rw`/`show` steps below need are only defeq after unfolding
-- the invariants short complex and image factorisation layers.
set_option backward.isDefEq.respectTransparency false in
/-- **Change-of-group naturality of the `(a)`-SES connecting map `invSESa_δ` along `q̄`.**

Along a quotient surjection `q : G₂ →* G₁` carrying `H₂` into `H₁` (`h : H₂ ≤ H₁.comap q`),
the connecting map `invSESa_δ` of the non-vanishing SES `(a)` intertwines the change-of-group
map on the `B`-term (`groupCohomology.map q̄ (invSESbChange.τ₁) (m+1)`, on the source
`(invSESa ·).X₃ = B = image g`) and the change-of-group map on the `Aᴴ`-term
(`groupCohomology.map q̄ (quotInvariantsChange) (m+2)`, on the target `(invSESa ·).X₁ = Aᴴ`):
```
  Hᵐ⁺¹(G₁/H₁, B_A)         --δa A H₁-->        Hᵐ⁺²(G₁/H₁, A^{H₁})
   | map q̄ (invSESbChange.τ₁)                | map q̄ (quotInvariantsChange)
   v                                        v
  Hᵐ⁺¹(G₂/H₂, B_{Res q A}) --δa (Res q A) H₂--> Hᵐ⁺²(G₂/H₂, (Res q A)^{H₂})
```
This is the change-of-group analogue of `invSESaδNatTrans.naturality` (the naturality of
`invSESa_δ` in the coefficient `A`).  It is a cross-group snake-lemma `δ`-naturality
(`map_comm_δ`) for a morphism of the SES `(a)` from over `G₁` to over `G₂` along `q̄`, whose
three coefficient legs are `quotInvariantsChange` (on `Aᴴ`), the `Ind`-invariants change map
(on `Iᴴ`) and `invSESbChange.τ₁` (on `B`).  Deferred to the child task. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group naturality of δa along q̄
@[reassoc] theorem invSESαδ_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₁) (m + 1)
        ≫ invSESa_δ (Rep.res q A) H₂ (m + 1)
      = invSESa_δ A H₁ (m + 1)
        ≫ groupCohomology.map (quotMap q H₂ H₁ h) (quotInvariantsChange q H₂ H₁ h A) (m + 2) := by
  -- Cross-group snake-lemma δ-naturality via the general `map_comm_δ` along
  -- `f = q̄ : G₂ ⧸ H₂ →* G₁ ⧸ H₁`, applied to the two `(a)`-SESs `invSESa`.  The three
  -- coefficient legs are `quotInvariantsChange` (X₁ = Aᴴ), the `Ind`-invariants change
  -- map `quotInvariantsChange (ind A) ≫ Q₂.map (indChange q A)` (X₂ = Iᴴ; the left leg of
  -- `invSESbChangeτ₁Arrow`), and `invSESbChange.τ₁ = invSESbChangeτ₁` (X₃ = B = image g).
  refine map_comm_δ (quotMap q H₂ H₁ h)
      (invSESa_shortExact A H₁)
      (invSESa_shortExact (Rep.res q A) H₂)
      (quotInvariantsChange q H₂ H₁ h A)
      (quotInvariantsChange q H₂ H₁ h (ind A)
        ≫ (Rep.quotientToInvariantsFunctor k H₂).map (indChange q A))
      ((invSESbChange q H₂ H₁ h A).τ₁)
      ?_ ?_ (m + 1) (m + 2) rfl
  · -- comm₁₂ (X₁ = Aᴴ ↤ X₂ = Iᴴ): naturality of `quotInvariantsChange` in the
    -- constant-inclusion `shiftUpHom A`, corrected by `shiftUpHom_indChange`.
    have hf : (invSESa A H₁).f
        = (Rep.quotientToInvariantsFunctor k H₁).map (shiftUpHom A) := rfl
    have hf' : (invSESa (Rep.res q A) H₂).f
        = (Rep.quotientToInvariantsFunctor k H₂).map (shiftUpHom (Rep.res q A)) := rfl
    rw [hf, hf']
    have hsi : (Rep.quotientToInvariantsFunctor k H₂).map (shiftUpHom (Rep.res q A))
        = (Rep.quotientToInvariantsFunctor k H₂).map ((Rep.resFunctor q).map (shiftUpHom A))
          ≫ (Rep.quotientToInvariantsFunctor k H₂).map (indChange q A) := by
      rw [← Functor.map_comp, shiftUpHom_indChange]
    rw [hsi, ← Category.assoc,
      quotInvariantsChange_naturality q H₂ H₁ h (shiftUpHom A), Category.assoc]
  · -- comm₂₃ (X₂ = Iᴴ ↦ X₃ = B): the image factorisation `factorThruImage` transported
    -- through `Rep.resFunctor q̄` (which preserves images) matches `invSESbChangeτ₁`, the
    -- `image.map` of `invSESbChangeτ₁Arrow` whose left leg is exactly the X₂ = Iᴴ change map.
    rw [invSESbChange_τ₁]
    change (Rep.resFunctor (quotMap q H₂ H₁ h)).map
          (CategoryTheory.Limits.factorThruImage (shiftUpInvariantsShortComplex A H₁).g)
        ≫ invSESbChangeτ₁ q H₂ H₁ h A
      = (quotInvariantsChange q H₂ H₁ h (ind A)
          ≫ (Rep.quotientToInvariantsFunctor k H₂).map (indChange q A))
        ≫ CategoryTheory.Limits.factorThruImage
            (shiftUpInvariantsShortComplex (Rep.res q A) H₂).g
    -- Unfold `invSESbChangeτ₁` via rfl-`rw`s (not `simp`, which would β-reduce the
    -- `resFunctor q̄`-`map` on the left factor into an `ofHom` normal form that blocks the
    -- `PreservesImage` pattern), then peel the preserved-image iso and use `image.factor_map`.
    rw [← PreservesImage.factorThruImage_comp_hom_assoc,
      show invSESbChangeτ₁ q H₂ H₁ h A
          = (PreservesImage.iso (Rep.resFunctor (quotMap q H₂ H₁ h))
              (shiftUpInvariantsShortComplex A H₁).g).inv
            ≫ invSESbChangeτ₁ImageMap q H₂ H₁ h A from rfl,
      show invSESbChangeτ₁ImageMap q H₂ H₁ h A
          = CategoryTheory.Limits.image.map (invSESbChangeτ₁Arrow q H₂ H₁ h A) from rfl,
      Iso.hom_inv_id_assoc]
    -- `factorThruImage (L.map g₁) ≫ image.map arrow = arrow.left ≫ factorThruImage g₂`,
    -- with `arrow.left` the X₂ = Iᴴ leg `φ₂` (defeq via `Arrow.homMk'`).
    exact CategoryTheory.Limits.image.factor_map (invSESbChangeτ₁Arrow q H₂ H₁ h A)

set_option backward.isDefEq.respectTransparency false in
/-- **The `.hom`-oriented change-of-group square of the dimension-shift kernel iso
`kerInflationShiftIso`.**

Along `q : G₂ →* G₁` carrying `H₂` into `H₁`, the MIDDLE transition map
`kerInflationFunctorChange … (m+2)` and the intermediate kernel-of-composite change map
`kerInfShiftKerCompFunctorChange` are intertwined by the (pointwise) dimension-shift kernel
isos `kerInflationShiftIso`:
```
  ker (inf A H₁ (m+2))     --iso A H₁-->   ker (Pcat_A ≫ Q_A)
   | MIDDLE change (…FunctorChange (m+2))    | intermediate change (…CompFunctorChange)
   v                                        v
  ker (inf (Res q A) H₂ (m+2)) --iso R-->  ker (Pcat_R ≫ Q_R)
```
The change-of-group analogue of `kerInflationShiftNatIso_naturality`.  Proved by
`cancel_mono` against the mono seam `kernel.ι (Pcat_R ≫ Q_R) ≫ invSESa_δ (Res q A) H₂ (m+1)`,
peeling both sides via `kerInflationShiftIso_hom_comp_ι_δ`, `kerInflationFunctorChange_comp_ι`,
`kerInfShiftKerCompFunctorChange_comp_ι` and the connecting-map change square
`invSESαδ_change_square`.  Mirroring the term-mode technique (ELABORATION.md technique 11) of
`kerInflationShiftNatIso_naturality`, the seam is kept grouped throughout and never re-formed
by reassociating across the `kerInfShiftPcat`/`inf(shiftUp)` defeq boundary. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — dim-shift kernel iso change square (.hom form)
theorem kerInflationShiftIso_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInflationFunctorChange q H₂ H₁ h A (m + 2) ≫ (kerInflationShiftIso (Rep.res q A) H₂ m).hom
      = (kerInflationShiftIso A H₁ m).hom ≫ kerInfShiftKerCompFunctorChange q H₂ H₁ h A m := by
  have hE' : CategoryTheory.IsIso (invSESa_δ (Rep.res q A) H₂ (m + 1)) :=
    isIso_invSESa_δ (Rep.res q A) H₂ (m + 1) (Nat.succ_pos m)
  have hm1 : Mono (kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
      ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1))) := inferInstance
  have hm2 : Mono (invSESa_δ (Rep.res q A) H₂ (m + 1)) := inferInstance
  have : Mono (kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
      ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1)) ≫ invSESa_δ (Rep.res q A) H₂ (m + 1)) :=
    CategoryTheory.mono_comp' hm1 hm2
  refine (cancel_mono (kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
      ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1)) ≫ invSESa_δ (Rep.res q A) H₂ (m + 1))).1 ?_
  -- LEFT: fch ≫ iso_R ≫ (ι P_R ≫ δa_R) peels to ι(inf A (m+2)) ≫ map q̄ (quotInvariantsChange).
  have factL :
      (kerInflationFunctorChange q H₂ H₁ h A (m + 2)
            ≫ (kerInflationShiftIso (Rep.res q A) H₂ m).hom)
          ≫ (kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
              ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1))
            ≫ invSESa_δ (Rep.res q A) H₂ (m + 1))
        = kernel.ι (inf A H₁ (m + 2))
          ≫ groupCohomology.map (quotMap q H₂ H₁ h) (quotInvariantsChange q H₂ H₁ h A) (m + 2) :=
    (Category.assoc _ _ _).trans <|
      (congrArg (fun t => kerInflationFunctorChange q H₂ H₁ h A (m + 2) ≫ t)
          (kerInflationShiftIso_hom_comp_ι_δ (Rep.res q A) H₂ m)).trans
        (kerInflationFunctorChange_comp_ι q H₂ H₁ h A (m + 2))
  -- RIGHT: iso_A ≫ cch ≫ (ι P_R ≫ δa_R) peels to the same via cch_comp_ι, invSESαδ_change_square.
  have factR :
      ((kerInflationShiftIso A H₁ m).hom ≫ kerInfShiftKerCompFunctorChange q H₂ H₁ h A m)
          ≫ (kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
              ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1))
            ≫ invSESa_δ (Rep.res q A) H₂ (m + 1))
        = kernel.ι (inf A H₁ (m + 2))
          ≫ groupCohomology.map (quotMap q H₂ H₁ h) (quotInvariantsChange q H₂ H₁ h A) (m + 2) :=
    (Category.assoc _ _ _).trans <|
      (congrArg (fun t => (kerInflationShiftIso A H₁ m).hom ≫ t)
          (kerInfShiftKerCompFunctorChange_comp_ι_assoc q H₂ H₁ h A m
            (invSESa_δ (Rep.res q A) H₂ (m + 1)))).trans <|
        (congrArg (fun t => (kerInflationShiftIso A H₁ m).hom
              ≫ kernel.ι (kerInfShiftPcat A H₁ m ≫ inf (shiftUp.{u, u} A) H₁ (m + 1)) ≫ t)
            (invSESαδ_change_square q H₂ H₁ h A m)).trans
          (kerInflationShiftIso_hom_comp_ι_δ_assoc A H₁ m _)
  exact factL.trans factR.symm

set_option backward.isDefEq.respectTransparency false in
/-- `(kerInflationRecMiddleIso H m).inv.app A` is the inverse of the pointwise dimension-shift
kernel iso `kerInflationShiftIso A H m` (the `eqToIso rfl` bridge is the identity). -/
lemma kerInflationRecMiddleIso_inv_app {G : Type u} [Group G] (H : Subgroup G) [H.Normal]
    (m : ℕ) (A : Rep k G) :
    (kerInflationRecMiddleIso (k := k) H m).inv.app A = (kerInflationShiftIso A H m).inv := by
  simp [kerInflationRecMiddleIso, kerInflationShiftNatIso, NatIso.ofComponents_inv_app]

set_option backward.isDefEq.respectTransparency false in
/-- **(ii) Change-of-group compatibility of the recursion middle iso
`kerInflationRecMiddleIso` (`= kerInflationShiftNatIso`).**

The inverse of the dimension-shift natural iso `kerInflationRecMiddleIso` (retargeting
`ker (Pcat ≫ Q) ≅ ker (inf ·, m+2)`) intertwines the intermediate kernel-of-composite
change map `kerInfShiftKerCompFunctorChange` and the MIDDLE transition map
`kerInflationFunctorChange … (m+2)`:
```
  ker (Pcat_A ≫ Q_A)  --Inv A-->   ker (inf A H₁ (m+2))
   | intermediate change (…CompFunctorChange)   | MIDDLE change (…FunctorChange (m+2))
   v                                            v
  ker (Pcat_R ≫ Q_R)  --Inv (Res q A)--> ker (inf (Res q A) H₂ (m+2))
```
Since `kerInflationRecMiddleIso = kerInflationShiftNatIso ≪≫ eqToIso rfl`, this is the
change-of-group compatibility of `kerInflationShiftNatIso` (the dimension-shift natural
iso, whose objectwise value is `kerInflationShiftIso` and whose naturality in `A` is
`kerInflationShiftNatIso_naturality`).  Deferred to the child task. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — recursion middle iso change square
theorem kerInflationRecMiddleIso_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInfShiftKerCompFunctorChange q H₂ H₁ h A m
        ≫ (kerInflationRecMiddleIso (k := k) H₂ m).inv.app (Rep.res q A)
      = (kerInflationRecMiddleIso (k := k) H₁ m).inv.app A
        ≫ kerInflationFunctorChange q H₂ H₁ h A (m + 2) := by
  -- Rewrite both `MiddleIso.inv.app` to the pointwise `kerInflationShiftIso.inv`
  -- (the `eqToIso rfl` bridge is the identity), then convert the `.inv`-oriented goal
  -- to the `.hom`-oriented change square `kerInflationShiftIso_change_square`.
  rw [kerInflationRecMiddleIso_inv_app, kerInflationRecMiddleIso_inv_app,
    Iso.comp_inv_eq, Category.assoc, kerInflationShiftIso_change_square,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- **Change-of-group naturality of the recursion mono `kerInflationRecMonoNatTrans`.**

Along a quotient surjection `q : G₂ →* G₁` carrying `H₂` into `H₁`
(`h : H₂ ≤ H₁.comap q`) the natural mono
`kerInflationRecMonoNatTrans H m : kerInfShiftKerPcatFunctor H m ⟶ kerInflationFunctor H (m+2)`
(the LEFT ↪ MIDDLE map of the recursion SES) commutes with the LEFT-term transition map
`kerInfShiftKerPcatFunctorChange` and the MIDDLE-term transition map
`kerInflationFunctorChange … (m+2)`:
```
  LEFT.obj A          --RecMono H₁ m .app A-->        MIDDLE.obj A
   | LEFT change (kerInfShiftKerPcatFunctorChange)     | MIDDLE change (…FunctorChange (m+2))
   v                                                   v
  LEFT.obj (Res q A)  --RecMono H₂ m .app (Res q A)--> MIDDLE.obj (Res q A)
```
(LEFT = `kerInfShiftKerPcatFunctor H m`, MIDDLE = `kerInflationFunctor H (m+2)`.)
Since `kerInflationRecMonoNatTrans H m = kerInfShiftKerCompMonoNatTrans H m ≫
(kerInflationRecMiddleIso H m).inv`, this square factors through the change-of-group
compatibilities of `kerInfShiftKerCompMono` (LEFT vs. the kernel-of-composite term) and of
`kerInflationRecMiddleIso` (= `kerInflationShiftNatIso`, the dimension-shift iso).  Those
compatibilities and the intermediate change-of-group map on `kernel (Pcat ≫ Q)` are the
remaining theory; the proof is deferred to the child task. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — group-change square, recursion mono
theorem kerInflationRecMono_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInfShiftKerPcatFunctorChange q H₂ H₁ h A m
        ≫ (kerInflationRecMonoNatTrans (k := k) H₂ m).app (Rep.res q A)
      = (kerInflationRecMonoNatTrans (k := k) H₁ m).app A
        ≫ kerInflationFunctorChange q H₂ H₁ h A (m + 2) := by
  -- `kerInflationRecMonoNatTrans H m = kerInfShiftKerCompMonoNatTrans H m ≫ (MiddleIso).inv`,
  -- so both `.app`s split into the mono `kerInfShiftKerCompMono` followed by `(MiddleIso).inv`.
  simp only [kerInflationRecMonoNatTrans, NatTrans.comp_app, kerInfShiftKerCompMonoNatTrans_app]
  -- LHS = LEFTchange ≫ (Mono₂ ≫ Inv₂); RHS = (Mono₁ ≫ Inv₁) ≫ MIDDLEchange.
  -- Reassociate and feed the two factored squares (i)/(ii) through the intermediate map.
  rw [← Category.assoc, kerInfShiftKerCompMono_change_square,
    Category.assoc, kerInflationRecMiddleIso_change_square, ← Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- **(i′) `.hom` counterpart of the recursion middle-iso change square.**

The `.hom` of the dimension-shift natural iso `kerInflationRecMiddleIso`
(`= kerInflationShiftNatIso`) intertwines the MIDDLE transition map
`kerInflationFunctorChange … (m+2)` and the intermediate kernel-of-composite change
map `kerInfShiftKerCompFunctorChange`:
```
  ker (inf A H₁ (m+2))    --Hom A-->   ker (Pcat_A ≫ Q_A)
   | MIDDLE change (…FunctorChange (m+2))   | intermediate change (…CompFunctorChange)
   v                                        v
  ker (inf (Res q A) H₂ (m+2)) --Hom (Res q A)--> ker (Pcat_R ≫ Q_R)
```
This is the `.hom` counterpart of the `.inv` square `kerInflationRecMiddleIso_change_square`
(the input for the MIDDLE↠RIGHT recursion square, as `…_change_square`'s `.inv` was for
LEFT↪MIDDLE); it is derived from that `.inv` square by iso cancellation
(`Iso.hom_inv_id_app_assoc` / `Iso.inv_hom_id_app`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — recursion middle iso change square (.hom)
theorem kerInflationRecMiddleIso_hom_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInflationFunctorChange q H₂ H₁ h A (m + 2)
        ≫ (kerInflationRecMiddleIso (k := k) H₂ m).hom.app (Rep.res q A)
      = (kerInflationRecMiddleIso (k := k) H₁ m).hom.app A
        ≫ kerInfShiftKerCompFunctorChange q H₂ H₁ h A m := by
  have key := kerInflationRecMiddleIso_change_square (k := k) q H₂ H₁ h A m
  -- key : CompFunctorChange ≫ Inv₂ = Inv₁ ≫ MIDDLEchange.  Cancel the mono `Inv₂` on the
  -- right: `Hom₂ ≫ Inv₂ = 𝟙` collapses the LHS to `MIDDLEchange`, and on the RHS `key`
  -- exposes `Hom₁ ≫ Inv₁ = 𝟙`.  Both cancellations land on the (non-composite) inflation
  -- kernel `ker (inf · (m+2))`, avoiding a whnf of the `Pcat ≫ Q` composite kernel object.
  rw [← cancel_mono ((kerInflationRecMiddleIso (k := k) H₂ m).inv.app (Rep.res q A)),
    Category.assoc, Iso.hom_inv_id_app, Category.comp_id, Category.assoc, key,
    ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- **`kernel.ι` compatibility of the RIGHT-term transition map
`kerInflationShiftFunctorChange`.**

Composing `kerInflationShiftFunctorChange` with the codomain kernel inclusion
`kernel.ι (inf (shiftUp (Res q A)) H₂ (m+1))` recovers the domain inclusion
`kernel.ι (inf (shiftUp A) H₁ (m+1))` followed by the change-of-group map
`groupCohomology.map q̄ ((invSESbChange …).τ₂)` on the middle `A₁ᴴ = (shiftUp A)^H`
term of the `(b)`-SES.  This is the analogue of `kerInflationFunctorChange_comp_ι`
for the two-step composite `kerInflationShiftFunctorChange`
(`= kerInflationFunctorChange (shiftUp A) (m+1) ≫ (kerInflationFunctor H₂ (m+1)).map
(shiftUpChange q A)`).  Both factors are peeled by their own `kernel.ι` compatibilities
(`kerInflationFunctor_map_comp_ι` on the functor-map factor,
`kerInflationFunctorChange_comp_ι` on the change factor); the two resulting
`groupCohomology.map`s recombine (`map_comp_id` + `groupCohomology.functor_map`) into the
single map on `(invSESbChange …).τ₂ = quotInvariantsChange (shiftUp A) ≫
Q₂.map (shiftUpChange q A)` (`invSESbChangeτ₂_eq`).  Because both sides of the seam are
phrased with `shiftUp (Res q A)` syntactically, the codomain identification never has to
unfold `shiftUp = cokernel`, keeping the whnf flagged in
`kerInflationShiftFunctorChange`'s trailing comment cheap. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RIGHT-term transition map vs. kernel.ι
@[reassoc] lemma kerInflationShiftFunctorChange_comp_ι (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInflationShiftFunctorChange q H₂ H₁ h A m
        ≫ kernel.ι (inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1))
      = kernel.ι (inf (shiftUp.{u, u} A) H₁ (m + 1))
        ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₂) (m + 1) := by
  -- Expose the two-step composite, keeping the codomain in the `shiftUpFunctor ⋙ …` form so
  -- the seam never has to whnf `shiftUp = cokernel`.
  have hdef : kerInflationShiftFunctorChange q H₂ H₁ h A m
      = kerInflationFunctorChange q H₂ H₁ h (shiftUp.{u, u} A) (m + 1)
        ≫ (kerInflationFunctor (k := k) H₂ (m + 1)).map (shiftUpChange q A) := rfl
  rw [hdef, Category.assoc, kerInflationFunctor_map_comp_ι,
    ← Category.assoc, kerInflationFunctorChange_comp_ι, Category.assoc]
  congr 1
  rw [invSESbChange_τ₂, invSESbChangeτ₂_eq, Functor.comp_map, groupCohomology.functor_map,
    map_comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- **(ii′) Change-of-group compatibility of the kernel-of-composite projection
`kerInfShiftKerCompπ`.**

The canonical projection `kerInfShiftKerCompπ` (`ker (Pcat ≫ Q) ↠ ker Q`) intertwines
the intermediate kernel-of-composite change map `kerInfShiftKerCompFunctorChange` and the
RIGHT-term transition map `kerInflationShiftFunctorChange`:
```
  ker (Pcat_A ≫ Q_A)    --Compπ A-->   ker (inf (shiftUp A) H₁ (m+1))
   | intermediate change (…CompFunctorChange)   | RIGHT change (…ShiftFunctorChange)
   v                                            v
  ker (Pcat_R ≫ Q_R) --Compπ (Res q A)--> ker (inf (shiftUp (Res q A)) H₂ (m+1))
```
This is the comp-π analogue of the comp-mono compatibility. (Set_option precedes the
docstring.)  `kerInfShiftKerCompπ` is a `kernel.map`, so the
square should follow by `cancel_mono (kernel.ι …)` from the `kernel.ι` compatibilities of
the two `kernel.map`s — but the RIGHT map `kerInflationShiftFunctorChange` carries a
functor-map factor on `shiftUpChange` whose `kernel.ι` compatibility is the heartbeat-heavy
facet flagged in `kerInflationShiftFunctorChange`'s trailing comment, so the proof is its
own theory.  Deferred to the child task. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — kerInfShiftKerCompπ vs. RIGHT change square
theorem kerInfShiftKerCompπ_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInfShiftKerCompFunctorChange q H₂ H₁ h A m ≫ kerInfShiftKerCompπ (Rep.res q A) H₂ m
      = kerInfShiftKerCompπ A H₁ m ≫ kerInflationShiftFunctorChange q H₂ H₁ h A m := by
  -- `kerInfShiftKerCompπ` is a `kernel.map` into `ker Q`, so cancel the mono
  -- `kernel.ι (inf (shiftUp (Res q A)) H₂ (m+1))` and peel both sides to a statement about
  -- the underlying `groupCohomology.map`s on the `(b)`-SES middle term.
  refine (cancel_mono (kernel.ι (inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1)))).1 ?_
  -- `kerInfShiftKerCompπ ≫ ι Q = ι (Pcat ≫ Q) ≫ Pcat` (the `kernel.map` `.ι` compatibility).
  have hπR : kerInfShiftKerCompπ (Rep.res q A) H₂ m
        ≫ kernel.ι (inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1))
      = kernel.ι (kerInfShiftPcat (Rep.res q A) H₂ m
            ≫ inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1))
        ≫ kerInfShiftPcat (Rep.res q A) H₂ m := by
    rw [kerInfShiftKerCompπ]; exact kernel.lift_ι _ _ _
  have hπA : kerInfShiftKerCompπ A H₁ m ≫ kernel.ι (inf (shiftUp.{u, u} A) H₁ (m + 1))
      = kernel.ι (kerInfShiftPcat A H₁ m ≫ inf (shiftUp.{u, u} A) H₁ (m + 1))
        ≫ kerInfShiftPcat A H₁ m := by
    rw [kerInfShiftKerCompπ]; exact kernel.lift_ι _ _ _
  -- LEFT: peel `kerInfShiftKerCompπ (Res q A)`, then the composite-kernel change map's
  -- `.ι` compatibility, then the `kerInfShiftPcat` change square.
  have factL : (kerInfShiftKerCompFunctorChange q H₂ H₁ h A m
          ≫ kerInfShiftKerCompπ (Rep.res q A) H₂ m)
        ≫ kernel.ι (inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1))
      = kernel.ι (kerInfShiftPcat A H₁ m ≫ inf (shiftUp.{u, u} A) H₁ (m + 1))
        ≫ kerInfShiftPcat A H₁ m
          ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₂) (m + 1) := by
    rw [Category.assoc, hπR, ← Category.assoc, kerInfShiftKerCompFunctorChange_comp_ι,
      Category.assoc, kerInfShiftPcat_change_square]
  -- RIGHT: peel the RIGHT-term transition map's `.ι` compatibility, then
  -- `kerInfShiftKerCompπ A`.
  have factR : (kerInfShiftKerCompπ A H₁ m ≫ kerInflationShiftFunctorChange q H₂ H₁ h A m)
        ≫ kernel.ι (inf (shiftUp.{u, u} (Rep.res q A)) H₂ (m + 1))
      = kernel.ι (kerInfShiftPcat A H₁ m ≫ inf (shiftUp.{u, u} A) H₁ (m + 1))
        ≫ kerInfShiftPcat A H₁ m
          ≫ groupCohomology.map (quotMap q H₂ H₁ h) ((invSESbChange q H₂ H₁ h A).τ₂) (m + 1) := by
    rw [Category.assoc, kerInflationShiftFunctorChange_comp_ι, ← Category.assoc, hπA,
      Category.assoc]
  rw [factL, factR]

set_option backward.isDefEq.respectTransparency false in
/-- **Change-of-group naturality of the recursion projection `kerInflationRecπNatTrans`.**

Along a quotient surjection `q : G₂ →* G₁` carrying `H₂` into `H₁`
(`h : H₂ ≤ H₁.comap q`) the natural projection
`kerInflationRecπNatTrans H m : kerInflationFunctor H (m+2) ⟶ kerInfShiftKerQFunctor H m`
(the MIDDLE ↠ RIGHT map of the recursion SES; its codomain is definitionally
`shiftUpFunctor ⋙ kerInflationFunctor H (m+1)` by `kerInfShiftKerQFunctor_eq`) commutes with
the MIDDLE-term transition map `kerInflationFunctorChange … (m+2)` and the RIGHT-term
transition map `kerInflationShiftFunctorChange`:
```
  MIDDLE.obj A          --Recπ H₁ m .app A-->        RIGHT.obj A
   | MIDDLE change (…FunctorChange (m+2))              | RIGHT change (…ShiftFunctorChange)
   v                                                  v
  MIDDLE.obj (Res q A)  --Recπ H₂ m .app (Res q A)--> RIGHT.obj (Res q A)
```
(MIDDLE = `kerInflationFunctor H (m+2)`, RIGHT = `shiftUp ⋙ kerInflationFunctor H (m+1)`.)
Since `kerInflationRecπNatTrans H m = (kerInflationRecMiddleIso H m).hom ≫
kerInfShiftKerCompπNatTrans H m`, this square factors through the change-of-group
compatibilities of `kerInflationRecMiddleIso` (= `kerInflationShiftNatIso`) and of
`kerInfShiftKerCompπ` (the kernel-of-composite term vs. RIGHT).  Deferred to the child
task. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — group-change square, recursion projection
theorem kerInflationRecπ_change_square (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    kerInflationFunctorChange q H₂ H₁ h A (m + 2)
        ≫ (kerInflationRecπNatTrans (k := k) H₂ m).app (Rep.res q A)
      = (kerInflationRecπNatTrans (k := k) H₁ m).app A
        ≫ kerInflationShiftFunctorChange q H₂ H₁ h A m := by
  -- `kerInflationRecπNatTrans H m = (kerInflationRecMiddleIso H m).hom ≫
  -- kerInfShiftKerCompπNatTrans H m`, so both `.app`s split into `(MiddleIso).hom.app`
  -- followed by `kerInfShiftKerCompπ`.
  simp only [kerInflationRecπNatTrans, NatTrans.comp_app, kerInfShiftKerCompπNatTrans_app]
  -- LHS = MIDDLEchange ≫ (Hom₂ ≫ Compπ₂); RHS = (Hom₁ ≫ Compπ₁) ≫ RIGHTchange.
  -- Reassociate and feed the two factored squares (i′)/(ii′) through the intermediate map.
  rw [← Category.assoc, kerInflationRecMiddleIso_hom_change_square,
    Category.assoc, kerInfShiftKerCompπ_change_square, ← Category.assoc]

/-- **Consumer packaging: the recursion SES is natural along quotient surjections.**

A morphism of `ShortComplex`s in `ModuleCat k` from the coefficientwise recursion short
exact sequence `kerInflationRecShortComplexFunctor H₁ m` evaluated at `A` (over `G₁`) to
`kerInflationRecShortComplexFunctor H₂ m` evaluated at `Res q A` (over `G₂`).  The three
vertical legs are exactly the three recursion-SES-term transition maps along `q̄`:
`kerInfShiftKerPcatFunctorChange` (LEFT), `kerInflationFunctorChange … (m+2)` (MIDDLE) and
`kerInflationShiftFunctorChange` (RIGHT), and the two commuting squares are
`kerInflationRecMono_change_square` / `kerInflationRecπ_change_square`.

The profinite layer transport consumer (`triviality-…-2-2-2-1`) instantiates this at
`q = G⧸V₁ ↠ G⧸V₂` for `V₁ ≤ V₂` in `LayerInfResIndexCat U`, obtaining the transition
morphisms of the recursion SES over the layer diagram.  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — recursion SES natural along quotient surjections
noncomputable def kerInflationRecShortComplexChange (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (A : Rep k G₁) (m : ℕ) :
    (kerInflationRecShortComplexFunctor (k := k) H₁ m).map
        ((CategoryTheory.evaluation (Rep k G₁) (ModuleCat k)).obj A) ⟶
      (kerInflationRecShortComplexFunctor (k := k) H₂ m).map
        ((CategoryTheory.evaluation (Rep k G₂) (ModuleCat k)).obj (Rep.res q A)) where
  τ₁ := kerInfShiftKerPcatFunctorChange q H₂ H₁ h A m
  τ₂ := kerInflationFunctorChange q H₂ H₁ h A (m + 2)
  τ₃ := kerInflationShiftFunctorChange q H₂ H₁ h A m
  comm₁₂ := kerInflationRecMono_change_square q H₂ H₁ h A m
  comm₂₃ := kerInflationRecπ_change_square q H₂ H₁ h A m

end GroupChangeRecSquares

end CFT.Foundations
