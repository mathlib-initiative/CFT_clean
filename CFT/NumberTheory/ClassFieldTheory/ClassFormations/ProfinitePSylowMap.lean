/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylow


/-!
# The profinite `p`-Sylow functor on `ModuleCat` morphisms

This tiny module houses the restriction of a `ModuleCat k` morphism to profinite
`p`-Sylow subgroups, `pPrimaryMap`, together with `map_mem_pSylow`.

Both were originally stated in `CFT/ClassFormations/TateLESStatementPPart.lean`
(the *statement* of `cf:tate-les-lc`(iii)).  They are relocated here — one import
layer below both `TateLESStatementPPart` and the boundary-`p`-map assembly
`CFT/ClassFormations/TateDeltaZeroBoundaryPMap.lean` — so that the latter can use
`pPrimaryMap` in its exactness conclusions *without* importing
`TateLESStatementPPart` (which would create a build cycle once the
`tateLES_pPart` assembly, task `class-formations-6-5-5-4`, imports the boundary
`p`-map file).  The definition is topology-free (`abelianProfinitePSylow` is the
purely algebraic `⋂_{p∤m} m • X`), so it fits at this upstream layer.
-/

@[expose] public section

open CategoryTheory

namespace ClassFieldTheory

universe u

variable {k : Type u} [CommRing k]

/-- An additive-group homomorphism (here the underlying map of a `ModuleCat k`
morphism `f`) sends the profinite `p`-Sylow subgroup into the `p`-Sylow subgroup.
Specialisation of `map_mem_abelianProfinitePSylow` to `f.hom.toAddMonoidHom`. -/
-- blueprint.tex cf:tate-les-lc(iii): the profinite p-Sylow functor on morphisms
theorem map_mem_pSylow {M N : ModuleCat.{u} k} (f : M ⟶ N) (p : ℕ)
    {x : ↥M} (hx : x ∈ abelianProfinitePSylow p (↥M)) :
    f.hom x ∈ abelianProfinitePSylow p (↥N) :=
  map_mem_abelianProfinitePSylow f.hom.toAddMonoidHom p hx

/-- **The restriction of a `ModuleCat k` morphism to `p`-Sylow parts.** Given
`f : M ⟶ N`, the underlying additive homomorphism restricts to a homomorphism
`M(p) →+ N(p)` between the profinite `p`-Sylow subgroups (well defined by
`map_mem_pSylow`). This is the map appearing in the `p`-part sequence of
`cf:tate-les-lc`(iii). -/
-- blueprint.tex cf:tate-les-lc(iii): the profinite p-Sylow functor on morphisms
-- PORT (PORT_STANDARD.md rule 2): `@[implicit_reducible]` — a transparent wrapper, the
-- codRestriction of the known composite `f ∘ (p-Sylow).subtype` (the shape of `pSylowMap`).
@[implicit_reducible]
noncomputable def pPrimaryMap {M N : ModuleCat.{u} k} (f : M ⟶ N) (p : ℕ) :
    abelianProfinitePSylow p (↥M) →+ abelianProfinitePSylow p (↥N) :=
  (f.hom.toAddMonoidHom.comp (abelianProfinitePSylow p (↥M)).subtype).codRestrict
    _ (fun x => map_mem_pSylow f p x.property)

@[simp]
theorem pPrimaryMap_coe {M N : ModuleCat.{u} k} (f : M ⟶ N) (p : ℕ)
    (x : abelianProfinitePSylow p (↥M)) :
    (pPrimaryMap f p x : ↥N) = f.hom (x : ↥M) := rfl

end ClassFieldTheory
