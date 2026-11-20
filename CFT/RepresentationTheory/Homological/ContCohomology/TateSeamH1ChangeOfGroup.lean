/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerShortExact


/-!
# Part 7a·i — the degree-0/1 change-of-group morphism of layer SES's over `G ⧸ V`

This module provides the *construction* leg (definitions/statements only) for the
degree-0/1 Tate `δ` change-of-group square across the quotient `G ⧸ V ↠ G ⧸ U₀`
(`V ≤ U₀`, both open normal, and `A', A'', A` all fixed by `U₀`), feeding the
assembly child `profinite-cohom-16-6-4-2-1-3-1-1-1-1-1-2` which applies
`TateCohomology.tateδ_naturality`.

Two ingredients are built here:

* `layerInflSES S U₀ h : ShortComplex (Rep k (G ⧸ V))` — the **inflation to
  `G ⧸ V`** of the `U₀`-layer SES `S.map (Rep.quotientToInvariantsFunctor U₀)`.
  Concretely `(S.map (Rep.quotientToInvariantsFunctor U₀)).map (Rep.resFunctor q)`
  along the quotient map `q = layerQuot h : G ⧸ V →* G ⧸ U₀`.

* `layerCogSESHom …` — the explicit morphism of `ShortComplex (Rep k (G ⧸ V))`
      Φ : S.map (Rep.quotientToInvariantsFunctor V) ⟶ layerInflSES S U₀ h
  induced by the group quotient `q`, whose component on each module sends the
  `V`-invariant class `x ∈ A^V` to the same underlying element viewed as a
  `U₀`-invariant class (well-defined because `A` is fixed by `U₀ ⊇ V`).

* `layerInflSESIso …` — the **fixed-point identification**: because `A', A'', A`
  are all fixed by `U₀` and `V ≤ U₀`, the inflation-to-`G ⧸ V` of the `U₀`-layer
  SES has the *same* underlying modules and maps as the `V`-layer SES, exhibited
  as an isomorphism of short complexes (with `Φ` as its `hom`).

All squares are proved directly (`rfl`/`Subtype.ext`) since below `U₀` the
residual action is trivial and every component is the identity on underlying
elements.

Cites `-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)`
and `-- blueprint.tex foundations:tate-les`.
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- **The quotient map** `G ⧸ V ↠ G ⧸ U₀` for `V ≤ U₀` (both normal). It is
`QuotientGroup.map` along the identity of `G`; on classes `layerQuot h ⟦a⟧ = ⟦a⟧`
(`QuotientGroup.map_mk'`). This is the group-level glue of the degree-0/1
change-of-group `δ`-square. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
-- `@[implicit_reducible]`: a transparent wrapper — a relabel of `QuotientGroup.map V U₀
-- (MonoidHom.id G) h`.
@[implicit_reducible]
def layerQuot {V U₀ : Subgroup G} [V.Normal] [U₀.Normal] (h : V ≤ U₀) :
    G ⧸ V →* G ⧸ U₀ :=
  QuotientGroup.map V U₀ (MonoidHom.id G) h

@[simp]
theorem layerQuot_mk {V U₀ : Subgroup G} [V.Normal] [U₀.Normal] (h : V ≤ U₀) (a : G) :
    layerQuot h (QuotientGroup.mk a) = QuotientGroup.mk a :=
  QuotientGroup.map_mk' _ _ _ _ _

/-- **Restriction along an arbitrary group homomorphism preserves short exactness.**
Generalization of `TateCohomology.shortExact_map_resFunctor` (which is stated only
for the subgroup inclusion `H.subtype`) to an arbitrary `f : G' →* H`. `Rep.resFunctor f`
is exact because it is simultaneously a right adjoint (of `ind`) and a left adjoint
(of `coind`) for *every* group hom `f` (`Rep.indResAdjunction`, `Rep.resCoindAdjunction`),
so it preserves short exact sequences. -/
-- blueprint.tex foundations:tate-les
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
theorem shortExact_map_resFunctor_hom {G' H : Type u} [Group G'] [Group H]
    {X : ShortComplex (Rep k H)} (hX : X.ShortExact) (f : G' →* H) :
    (X.map (Rep.resFunctor f)).ShortExact :=
  (Rep.shortExact_res f).2 hX

section Component

variable (A : Rep k G) {V U₀ : Subgroup G} [V.Normal] [U₀.Normal]

/-- The underlying inclusion `A^V ⟶ A^{U₀}` (as `G ⧸ V`-modules, target inflated
along `q = layerQuot h`) sending a `V`-invariant class to the same underlying
element as a `U₀`-invariant class. This uses that `A` is fixed by `U₀`, so *every*
element is `U₀`-invariant; the identity-on-elements map is `G ⧸ V`-equivariant
because below `U₀` the residual action of `G ⧸ V` on `A^V` factors through
`G ⧸ U₀` via `q`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
noncomputable def fixedInflHom (h : V ≤ U₀) (hA : IsFixedBy A U₀) :
    A.quotientToInvariants V ⟶ Rep.res (layerQuot h) (A.quotientToInvariants U₀) :=
  Rep.ofHom
    ⟨(Submodule.subtype _).codRestrict (invariants (A.ρ.comp U₀.subtype))
        (fun x ⟨g, hg⟩ => hA x.val g hg),
      fun g => QuotientGroup.induction_on g fun a => by
        ext x
        rfl⟩

@[simp]
theorem fixedInflHom_hom_apply (h : V ≤ U₀) (hA : IsFixedBy A U₀)
    (x : invariants (A.ρ.comp V.subtype)) :
    ((fixedInflHom A h hA).hom x : A.V) = (x : A.V) := rfl

/-- The **fixed-point identification isomorphism** at a single module: `A^V ≅ A^{U₀}`
(target inflated along `q = layerQuot h`), for `A` fixed by `U₀ ⊇ V`. The forward
direction is `fixedInflHom`; the inverse sends a `U₀`-invariant class to the same
underlying element as a `V`-invariant class (every `U₀`-invariant is `V`-invariant
since `V ≤ U₀`). -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
noncomputable def fixedInflIso (h : V ≤ U₀) (hA : IsFixedBy A U₀) :
    A.quotientToInvariants V ≅ Rep.res (layerQuot h) (A.quotientToInvariants U₀) where
  hom := fixedInflHom A h hA
  inv := Rep.ofHom
    ⟨(Submodule.subtype _).codRestrict (invariants (A.ρ.comp V.subtype))
        (fun x ⟨g, hg⟩ => x.property ⟨g, h hg⟩),
      fun g => QuotientGroup.induction_on g fun a => by
        ext x
        rfl⟩
  hom_inv_id := by apply Rep.hom_ext; ext x; rfl
  inv_hom_id := by apply Rep.hom_ext; ext x; rfl

/-- Morphism-level API for `fixedInflIso`: its inverse is the coefficient inclusion
`fixedIncl h : A^{U₀} ↪ A^V`. Consumers rewrite with this instead of unfolding the
structure-built iso (a vector-level comparison hits the `Rep.hV2` vs `toIntModule`
instance mismatch at `k = ℤ`). -/
theorem fixedInflIso_inv_eq_fixedIncl (h : V ≤ U₀) (hA : IsFixedBy A U₀) :
    (fixedInflIso A h hA).inv = fixedIncl (A := A) h :=
  rfl

end Component

section SES

variable [TopologicalSpace G]
variable (S : ShortComplex (Rep k G)) (U₀ : OpenNormalSubgroup G)

/-- **The inflation to `G ⧸ V` of the `U₀`-layer SES.** Whiskering the `U₀`-layer
short complex `S.map (Rep.quotientToInvariantsFunctor U₀)` by the inflation
functor `Rep.resFunctor (layerQuot h) : Rep k (G ⧸ U₀) ⥤ Rep k (G ⧸ V)`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
noncomputable def layerInflSES {V : Subgroup G} [V.Normal]
    (h : V ≤ (U₀ : Subgroup G)) :
    ShortComplex (Rep k (G ⧸ V)) :=
  (S.map (Rep.quotientToInvariantsFunctor (k := k) (U₀ : Subgroup G))).map
    (Rep.resFunctor (layerQuot h))

variable (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
  (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))

/-- **The inflation-to-`G ⧸ V` of the `U₀`-layer SES is short exact.** The `U₀`-layer
fixed-point sequence `S.map (quotientToInvariantsFunctor U₀)` is short exact
(`layerShortExact` at `V = U₀`), and `Rep.resFunctor (layerQuot h)` is exact
(`shortExact_map_resFunctor_hom`), so its image `layerInflSES S U₀ h` is short exact. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
-- blueprint.tex foundations:tate-les
theorem layerInflSES_shortExact (hS : S.ShortExact)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    {V : Subgroup G} [V.Normal] (h : V ≤ (U₀ : Subgroup G)) :
    (layerInflSES S U₀ h).ShortExact :=
  shortExact_map_resFunctor_hom
    (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) (layerQuot h)

/-- **The change-of-group morphism of layer SES's over `Rep k (G ⧸ V)`.**
    Φ : S.map (Rep.quotientToInvariantsFunctor V) ⟶ layerInflSES S U₀ h
induced by the quotient `q = layerQuot h : G ⧸ V ↠ G ⧸ U₀`. Each component is
`fixedInflHom` (identity on underlying elements); the two squares commute on
underlying elements by `Subtype.ext rfl`. Given explicitly (no existential
wrapper). -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
-- blueprint.tex foundations:tate-les
noncomputable def layerCogSESHom {V : Subgroup G} [V.Normal]
    (h : V ≤ (U₀ : Subgroup G)) :
    (S.map (Rep.quotientToInvariantsFunctor (k := k) V)) ⟶ layerInflSES S U₀ h where
  τ₁ := fixedInflHom S.X₁ h h₁
  τ₂ := fixedInflHom S.X₂ h h₂
  τ₃ := fixedInflHom S.X₃ h h₃
  comm₁₂ := by apply Rep.hom_ext; ext x; exact Subtype.ext rfl
  comm₂₃ := by apply Rep.hom_ext; ext x; exact Subtype.ext rfl

/-- **The fixed-point identification.** Because `A', A'', A` are all fixed by
`U₀` and `V ≤ U₀`, the inflation-to-`G ⧸ V` of the `U₀`-layer SES has the same
underlying modules and maps as the `V`-layer SES: the change-of-group morphism
`layerCogSESHom` is an isomorphism of short complexes over `Rep k (G ⧸ V)`. Its
inverse is `fixedInflHom` run the other way (again identity on elements, using
`V ≤ U₀`, so every element is also `V`-invariant). -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
-- blueprint.tex foundations:tate-les
noncomputable def layerInflSESIso {V : Subgroup G} [V.Normal]
    (h : V ≤ (U₀ : Subgroup G)) :
    (S.map (Rep.quotientToInvariantsFunctor (k := k) V)) ≅ layerInflSES S U₀ h :=
  ShortComplex.isoMk
    (fixedInflIso S.X₁ h h₁)
    (fixedInflIso S.X₂ h h₂)
    (fixedInflIso S.X₃ h h₃)
    (by apply Rep.hom_ext; ext x; exact Subtype.ext rfl)
    (by apply Rep.hom_ext; ext x; exact Subtype.ext rfl)

/-- `layerInflSESIso.hom = layerCogSESHom`: the fixed-point identification iso has
`Φ` as its forward direction: both have the components `fixedInflHom`, so this is the
defining equation of `layerInflSESIso` (`rfl`). -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
theorem layerInflSESIso_hom_eq {V : Subgroup G} [V.Normal]
    (h : V ≤ (U₀ : Subgroup G)) :
    (layerInflSESIso S U₀ h₁ h₂ h₃ h).hom = layerCogSESHom S U₀ h₁ h₂ h₃ h :=
  rfl

end SES

end ContinuousCohomology
