/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.ShortExact

/-!
# `G`-equivariant torsion/free short exact sequence for a f.g. `A : Rep ℤ G`

For a `ℤ`-linear `G`-representation `A : Rep ℤ G` whose underlying abelian group is
finitely generated (`Module.Finite ℤ A`), the torsion submodule `T = torsion ℤ A`
is a *characteristic* `ℤ`-submodule: every `G`-action map `A.ρ g` is a `ℤ`-linear
automorphism and hence maps torsion to torsion.  Therefore `T` is a
`G`-subrepresentation, and we obtain a short exact sequence in `Rep ℤ G`
$$ 0 \to T \to A \to A/T \to 0 $$
with:

* `T = SFT.X₁` a finite torsion `ℤ`-module (`Module.Finite`, `Module.IsTorsion`);
* `A/T = SFT.X₃` a finite **free** `ℤ`-module (the finitely generated torsion-free
  quotient over the PID `ℤ` is free, by the structure theorem).

This is the first prerequisite for the parent assembly
`cofinalH1Zero_dualHom_ofFormation`, providing the finitely-generated structure of
`A'' = SA.X₃` in `blueprint.tex cf:tate-les-lc-surj`.

## Instance discipline (the `ℤ`-module diamond)

For `A : Rep ℤ G` the carrier `↑A` has two propositionally-equal but *not defeq*
`Module ℤ` instances: the representation-native `Rep.hV2` (used by
`Rep.subtype`/`Rep.mkQ`/`Rep.subrepresentation`/`Rep.quotient`/`A.ρ g`) and the
generic `AddCommGroup.toIntModule`.  The same diamond recurs on the subobject
carrier `↥(torsion ℤ A)` (native `Submodule.module`) and the quotient carrier
`↑A ⧸ torsion ℤ A` (native `Submodule.Quotient.module`).

The *construction* (`torsion_le_comap`, `SFT`, and the four `…_native` structure
lemmas) fixes the representation-native instances, so that `Submodule.torsion ℤ A`,
`Submodule.mkQ`, and the `Rep` subobject/quotient API all agree on one module
structure: `Rep.hV2` is Mathlib's `instance 1100` on `Rep`, and the quotient-native
`Submodule.Quotient.module` is pinned by a declaration-local `let` in the two
`…_quot_native` proofs (the port standard forbids a file-level `attribute
[local instance]`).  The *exported* `instance`s (`instFiniteTorsionRep`,
`instFiniteFreeQuotRep`, `instFreeFreeQuotRep`) and `isTorsion_torsionRep` are
stated with **no** such pin, so their heads use the carriers' default `Module ℤ` —
exactly what a downstream `inferInstance` synthesises — and are discharged by
transporting the `…_native` lemmas across the `Subsingleton (Module ℤ ·)` equality.
The native lemmas remain available for callers that prefer the `hV2`-native module.
-/

@[expose] public section

open CategoryTheory

namespace ClassFieldTheory

variable {G : Type} [Group G]

section Construction

/-- **The torsion submodule of a `ℤ`-representation is `G`-stable.**  For `g : G`
the action `A.ρ g` is `ℤ`-linear, so it sends a torsion vector to a torsion vector
(same annihilating scalar).  Hence `torsion ℤ A ≤ (torsion ℤ A).comap (A.ρ g)`,
which is exactly the `le_comap` datum making `torsion ℤ A` a subrepresentation. -/
-- blueprint.tex cf:tate-les-lc-surj (torsion submodule is a characteristic ℤ-submodule)
theorem torsion_le_comap (A : Rep ℤ G) (g : G) :
    Submodule.torsion ℤ A ≤ (Submodule.torsion ℤ A).comap (A.ρ g) := by
  intro x hx
  rw [Submodule.mem_comap, Submodule.mem_torsion_iff] at *
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, ?_⟩
  -- The `ℤ⁰`-submonoid action `a • y` is (defeq) the `hV2`-module action of `↑a : ℤ`.
  -- Bridge that action to the canonical additive-group `zsmul` (`int_smul_eq_zsmul`),
  -- where `A.ρ g` — being an additive map — commutes with the scalar (`map_zsmul`).
  have hz : (a : ℤ) • x = (0 : A) := by
    rw [← int_smul_eq_zsmul A.hV2 (a : ℤ) x]; exact ha
  have goalz : (a : ℤ) • (A.ρ g) x = (0 : A) := by
    rw [← map_zsmul (A.ρ g) (a : ℤ) x, hz, map_zero]
  rw [← int_smul_eq_zsmul A.hV2 (a : ℤ) ((A.ρ g) x)] at goalz
  exact goalz

/-- The `G`-subrepresentation on the torsion submodule `torsion ℤ A ≤ A`. -/
-- blueprint.tex cf:tate-les-lc-surj
abbrev torsionRep (A : Rep ℤ G) : Rep ℤ G :=
  A.subrepresentation (Submodule.torsion ℤ A) (torsion_le_comap A)

/-- The torsion-free quotient representation `A / torsion ℤ A` in `Rep ℤ G`. -/
-- blueprint.tex cf:tate-les-lc-surj
abbrev freeQuotRep (A : Rep ℤ G) : Rep ℤ G :=
  A.quotient (Submodule.torsion ℤ A) (torsion_le_comap A)

/-- **The equivariant torsion/free short complex** `0 → T → A → A/T → 0` in
`Rep ℤ G`, with `f` the inclusion of the torsion subrepresentation and `g` the
quotient projection. -/
-- blueprint.tex cf:tate-les-lc-surj
noncomputable def SFT (A : Rep ℤ G) : ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (A.subtype (Submodule.torsion ℤ A) (torsion_le_comap A))
    (A.mkQ (Submodule.torsion ℤ A) (torsion_le_comap A))
    (by
      apply (forget₂ (Rep ℤ G) (ModuleCat ℤ)).map_injective
      rw [Functor.map_comp, Functor.map_zero]
      ext x
      simp [(Submodule.Quotient.mk_eq_zero _).2 x.property])

-- Transparent wrapper (`ShortComplex.mk` of `Rep.subtype`/`Rep.mkQ`):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] SFT

@[simp] lemma SFT_X₁ (A : Rep ℤ G) : (SFT A).X₁ = torsionRep A := rfl
@[simp] lemma SFT_X₂ (A : Rep ℤ G) : (SFT A).X₂ = A := rfl
@[simp] lemma SFT_X₃ (A : Rep ℤ G) : (SFT A).X₃ = freeQuotRep A := rfl

/-- **The equivariant torsion/free sequence is short exact.**  Exactness is
reflected from the underlying `ℤ`-module short exact sequence
`0 → T → A → A/T → 0` (`LinearMap.exact_subtype_mkQ`) through the faithful exact
forgetful functor `Rep ℤ G ⥤ ModuleCat ℤ`; the injectivity of the inclusion and
surjectivity of the projection give the mono/epi conditions. -/
-- blueprint.tex cf:tate-les-lc-surj
theorem SFT_shortExact (A : Rep ℤ G) : (SFT A).ShortExact where
  exact := by
    refine (forget₂ (Rep ℤ G) (ModuleCat ℤ)).reflects_exact_of_faithful _ ?_
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact LinearMap.exact_subtype_mkQ _
  mono_f := (Rep.mono_iff_injective (SFT A).f).mpr (Submodule.injective_subtype _)
  epi_g := (Rep.epi_iff_surjective (SFT A).g).mpr (Submodule.mkQ_surjective _)

/-! ### Structure of the two ends (representation-native `ℤ`-module)

Stated over the *explicit* representation-native module instance of each raw carrier
(`Submodule.module` for `↥(torsion ℤ A)`, `Submodule.Quotient.module` for
`↑A ⧸ torsion ℤ A`), so the head is deterministic; the boost is still needed so that
`Submodule.torsion ℤ A` is the `hV2`-torsion submodule underlying `torsionRep`/
`freeQuotRep`. -/

/-- Finiteness of `T = torsion ℤ A` for the `hV2`-native submodule module: a submodule
of the finitely generated (hence Noetherian) module `A`. -/
theorem finite_torsion_native (A : Rep ℤ G) [Module.Finite ℤ A] :
    @Module.Finite ℤ (↥(Submodule.torsion ℤ (A : Rep ℤ G))) _ _
      (Submodule.torsion ℤ A).module := by
  have : IsNoetherian ℤ A := isNoetherian_of_isNoetherianRing_of_finite ℤ A
  exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)

/-- `T = torsion ℤ A` is a torsion `ℤ`-module (`hV2`-native submodule module). -/
theorem isTorsion_torsion_native (A : Rep ℤ G) :
    @Module.IsTorsion ℤ (↥(Submodule.torsion ℤ (A : Rep ℤ G))) _ _
      (Submodule.torsion ℤ A).module :=
  Submodule.torsion_isTorsion (R := ℤ) (M := A)

section QuotientNative

/-- Finiteness of `F = A/T` for the quotient-native `ℤ`-module (a quotient of the
finitely generated `A`). -/
theorem finite_quot_native (A : Rep ℤ G) [Module.Finite ℤ A] :
    @Module.Finite ℤ (↑A ⧸ Submodule.torsion ℤ (A : Rep ℤ G)) _ _
      (Submodule.Quotient.module _) := by
  -- The quotient-native `Module ℤ` structure is pinned declaration-locally (the port
  -- standard forbids the file-level `attribute [local instance] Submodule.Quotient.module`).
  let : Module ℤ (↑A ⧸ Submodule.torsion ℤ (A : Rep ℤ G)) := Submodule.Quotient.module _
  exact Module.Finite.of_surjective (Submodule.mkQ (Submodule.torsion ℤ A))
    (Submodule.mkQ_surjective _)

/-- Freeness of `F = A/T` for the quotient-native `ℤ`-module: torsion-free
(`Submodule.QuotientTorsion.instIsTorsionFree`) + finitely generated over the PID
`ℤ` ⇒ free (`Module.free_of_finite_type_torsion_free'`). -/
theorem free_quot_native (A : Rep ℤ G) [Module.Finite ℤ A] :
    @Module.Free ℤ (↑A ⧸ Submodule.torsion ℤ (A : Rep ℤ G)) _ _
      (Submodule.Quotient.module _) := by
  -- Same declaration-local pin of the quotient-native `Module ℤ` structure.
  let : Module ℤ (↑A ⧸ Submodule.torsion ℤ (A : Rep ℤ G)) := Submodule.Quotient.module _
  have := finite_quot_native A
  have : Module.IsTorsionFree ℤ (freeQuotRep A) :=
    Submodule.QuotientTorsion.instIsTorsionFree (R := ℤ) (M := A)
  exact Module.free_of_finite_type_torsion_free'

end QuotientNative

end Construction

/-! ### Exported instances over the carriers' default `Module ℤ`

Elaborated outside the `Rep.hV2`/`Submodule.Quotient.module` boosts, so the heads
match default downstream synthesis; each is the `…_native` lemma transported across
the `Subsingleton (Module ℤ ·)` equality. -/

/-- Transport `Module.Finite ℤ` across the (`Subsingleton`) choice of `Module ℤ`
instance on a fixed carrier. -/
private theorem transfer_finite {M : Type*} [AddCommGroup M] {i j : Module ℤ M}
    (h : @Module.Finite ℤ M _ _ i) : @Module.Finite ℤ M _ _ j :=
  (Subsingleton.elim i j) ▸ h

/-- Transport `Module.Free ℤ` across the (`Subsingleton`) choice of `Module ℤ`
instance on a fixed carrier. -/
private theorem transfer_free {M : Type*} [AddCommGroup M] {i j : Module ℤ M}
    (h : @Module.Free ℤ M _ _ i) : @Module.Free ℤ M _ _ j :=
  (Subsingleton.elim i j) ▸ h

/-- Transport `Module.IsTorsion ℤ` across the (`Subsingleton`) choice of `Module ℤ`
instance on a fixed carrier. -/
private theorem transfer_isTorsion {M : Type*} [AddCommGroup M] {i j : Module ℤ M}
    (h : @Module.IsTorsion ℤ M _ _ i) : @Module.IsTorsion ℤ M _ _ j :=
  (Subsingleton.elim i j) ▸ h

/-- The torsion end `SFT.X₁ = T` is a finitely generated `ℤ`-module. -/
-- blueprint.tex cf:tate-les-lc-surj (`T` finitely generated)
instance instFiniteTorsionRep (A : Rep ℤ G) [Module.Finite ℤ A] :
    Module.Finite ℤ (torsionRep A) := by
  have : @Module.Finite ℤ _ _ _ A.hV2 := transfer_finite (‹Module.Finite ℤ A›)
  exact transfer_finite (finite_torsion_native A)

/-- The torsion end `SFT.X₁ = T` is a torsion `ℤ`-module (`Module.IsTorsion` is a
`def`, not a class, so this is a theorem). -/
-- blueprint.tex cf:tate-les-lc-surj (`T` torsion)
theorem isTorsion_torsionRep (A : Rep ℤ G) : Module.IsTorsion ℤ (torsionRep A) :=
  transfer_isTorsion (isTorsion_torsion_native A)

/-- The quotient end `SFT.X₃ = F = A/T` is finitely generated over `ℤ`. -/
-- blueprint.tex cf:tate-les-lc-surj (`F = A/T` finitely generated)
instance instFiniteFreeQuotRep (A : Rep ℤ G) [Module.Finite ℤ A] :
    Module.Finite ℤ (freeQuotRep A) := by
  have : @Module.Finite ℤ _ _ _ A.hV2 := transfer_finite (‹Module.Finite ℤ A›)
  exact transfer_finite (finite_quot_native A)

/-- The quotient end `SFT.X₃ = F = A/T` is `ℤ`-free (finitely generated torsion-free
over the PID `ℤ`). -/
-- blueprint.tex cf:tate-les-lc-surj (`F = A/T` free)
instance instFreeFreeQuotRep (A : Rep ℤ G) [Module.Finite ℤ A] :
    Module.Free ℤ (freeQuotRep A) := by
  have : @Module.Finite ℤ _ _ _ A.hV2 := transfer_finite (‹Module.Finite ℤ A›)
  exact transfer_free (free_quot_native A)

end ClassFieldTheory
