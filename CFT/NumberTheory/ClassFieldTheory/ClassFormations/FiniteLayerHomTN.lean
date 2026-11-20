/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.InvMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityLayerData

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate


/-!
# Cofinal-layer finiteness of `Θⁱ(G/U, Hom(A,C)^U)` via finite Tate–Nakayama

For a profinite group `G`, a finitely-generated ℤ-free discrete `G`-module `A`,
and a formation module `C` (`FormationModule`), the finite layer
`Θⁱ(G/U, Hom(A,C)^U)` is a **finite** group for every open normal `U` that acts
*trivially* on `A` (equivalently `A^U = A`, i.e. `U ≤ homRepFix A`).

This is the substantive finite Tate–Nakayama step behind
`cf:nakayama-tate-profinite` at the cofinal (trivial-action) layers.  The route
(blueprint `tn:nakayama-tate`, finite/Hom form, applied to the finite group
`H = G/U`) is:

1. **Coefficient identification** (`homFixedRepIso`): when `U` acts trivially on
   `A`, `Hom_ℤ(A,C)^U = Hom_{ℤ[U]}(A,C)`; with `U` acting trivially on `A`,
   `U`-equivariance forces the image into `C^U`, giving the `Rep ℤ (G ⧸ U)`-iso
   `Hom(A,C)^U ≅ Hom(A^U, C^U)`.  This identification is **false** for general
   `U`; it is exactly why this file is restricted to the cofinal trivial-action
   `U` (the extension to all `U` is the sibling `class-formations-4-2-1-1-2`).
2. **Class-module / fundamental-class inputs** for `G/U`:
   `FormationModule.isClassModule_fixed` and `fundamentalClassLayer_isFundamental`
   supply `IsClassModule (C^U)` and a fundamental class; every `Ĥ²` class is
   represented by a `2`-cocycle (`groupCohomology.H2π` is surjective), which
   matches the `tateClassOfCocycle`-phrased hypothesis of
   `tn_nakayama_tate_finite`.
3. `A^U = Rep.quotientToInvariants A U` is f.g. and ℤ-free (with `A^U = A` it is `A` itself).
4. Apply `TateCohomology.tn_nakayama_tate_finite` to the finite group `G ⧸ U`,
   module `A^U`, class module `C^U`; its first conjunct gives finiteness of
   `Ĥⁱ(G/U, Hom(A^U, C^U))`, transported across the iso of step 1 to the layer
   object.

This module lives in the `ClassFormations` part and imports only
`ClassFieldTheory.InvMap` (which itself avoids `CFT/Duality/`), so it is
importable without any dependency on the downstream `Duality` part — avoiding the
import cycle that reusing `CFT/Duality/TopologicalPairing.lean` would create. We
therefore do **not** reuse `homRep`/`homRepFix` from `Duality`; the trivial
`U`-action hypothesis is stated pointwise and the coefficients are written
directly as `(Rep.ihom A).obj C`.
-/

@[expose] public section

open CategoryTheory Rep TateCohomology TateCohomology

namespace ClassFieldTheory

open ContinuousCohomology (IsDiscrete)

open Representation (invariants linHom)

universe u

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

set_option backward.isDefEq.respectTransparency false in
/-- **Hom / fixed-points interchange at a trivially acting normal subgroup.**  For any group
`H` and a normal subgroup `U ⊴ H` acting trivially on `A` (`htriv`), the `U`-fixed internal
hom identifies, as a `Rep k (H ⧸ U)`, with the internal hom of the fixed layers:
`Hom_k(A,C)^U ≅ Hom_k(A^U, C^U)`.  The common construction behind `homFixedRepIso` (open
normal `U` of a profinite group) and `genuineHomFixedRepIso` (a plain normal subgroup of a
finite residual quotient). -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form; coefficient identification at a
-- trivial-action layer).
--
-- Implementation note: the underlying linear equivalence is constructed *inside* tactic mode
-- against the expected type coming from `Rep.mkIso`, so that all `Module` instances on the
-- fixed/internal-hom carriers are the ones the `Rep` objects carry (`Submodule.module`, `hV2`),
-- avoiding the `AddCommGroup.toIntModule` vs. `Submodule.module` diamond that a standalone
-- `≃ₗ`-typed definition triggers.
noncomputable def homFixedRepIsoOfSubgroup {k : Type} [CommRing k] {H : Type} [Group H]
    (A C : Rep k H) (U : Subgroup H) [U.Normal]
    (htriv : ∀ (u : U) (a : A), A.ρ (u : H) a = a) :
    Rep.quotientToInvariants ((Rep.ihom A).obj C) U ≅
      (Rep.ihom (Rep.quotientToInvariants A U)).obj (Rep.quotientToInvariants C U) := by
  -- Length (~45 lines): necessary — `Rep.mkIso` needs the full `LinearEquiv` (two maps with
  -- their `U`-fixedness proofs, linearity, two inverse laws) plus the `H ⧸ U`-equivariance.
  -- No general lemma to extract: Mathlib has no `Hom(A,C)^U ≅ Hom(A^U, C^U)` for trivially
  -- acting `U`, and the construction is built in place for the instance reason given above.
  -- This *is* the extraction: `port-source` built it twice (`homFixedRepIso` for an open
  -- normal subgroup, `genuineHomFixedRepIso` for a plain one); both are now this definition.
  -- Strategy is direct (no circularity).
  refine Rep.mkIso (Representation.Equiv.mk ?_ ?_)
  · -- underlying `k`-linear equivalence `Hom(A,C)^U ≃ₗ Hom(A^U, C^U)`
    exact
      { toFun := fun x =>
          LinearMap.codRestrict (invariants (C.ρ.comp U.subtype))
            (x.val ∘ₗ (invariants (A.ρ.comp U.subtype)).subtype)
            (fun a s => by
              -- forward: `f` maps `A^U` into `C^U` (holds for every `U`)
              have ha : A.ρ ((s : H))⁻¹ a.val = a.val :=
                a.property ⟨(s : H)⁻¹, U.inv_mem s.property⟩
              have hxlin :
                  C.ρ (s : H) ∘ₗ (x.val : ↑A.V →ₗ[k] ↑C.V) ∘ₗ A.ρ ((s : H))⁻¹ =
                    (x.val : ↑A.V →ₗ[k] ↑C.V) := x.property s
              have hxa := LinearMap.congr_fun hxlin a.val
              rw [LinearMap.comp_apply, LinearMap.comp_apply, ha] at hxa
              exact hxa)
        map_add' := fun x y => by ext a; rfl
        map_smul' := fun c x => by ext a; rfl
        invFun := fun φ =>
          ⟨(invariants (C.ρ.comp U.subtype)).subtype ∘ₗ φ ∘ₗ
              LinearMap.id.codRestrict (invariants (A.ρ.comp U.subtype))
                (fun a s => htriv s a),
            fun s => by
              -- backward: the extension of `φ` is `U`-fixed (uses `htriv`)
              set F := (invariants (C.ρ.comp U.subtype)).subtype ∘ₗ φ ∘ₗ
                LinearMap.id.codRestrict (invariants (A.ρ.comp U.subtype))
                  (fun a s => htriv s a) with hF
              refine LinearMap.ext fun a => ?_
              have ha : A.ρ ((s : H))⁻¹ a = a :=
                htriv ⟨(s : H)⁻¹, U.inv_mem s.property⟩ a
              change C.ρ (s : H) (F (A.ρ ((s : H))⁻¹ a)) = F a
              rw [ha]
              exact (φ (LinearMap.id.codRestrict
                (invariants (A.ρ.comp U.subtype))
                (fun a s => htriv s a) a)).property s⟩
        left_inv := fun x => Subtype.ext (LinearMap.ext fun a => rfl)
        right_inv := fun φ => LinearMap.ext fun a => rfl }
  · -- `H ⧸ U`-equivariance of the identification
    intro g
    refine QuotientGroup.induction_on g fun a => ?_
    refine LinearMap.ext fun x => LinearMap.ext fun b => ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Representation.linHom_apply, Representation.ofQuotient_coe_apply,
      Representation.subrepresentation_apply, LinearMap.coe_restrict_apply,
      ← QuotientGroup.mk_inv]
    rfl

/-- **Coefficient identification at a trivial-action layer** (`tn:nakayama-tate`,
finite/Hom form, coefficient step).  When the open normal `U` acts trivially on
`A` (`htriv`, equivalently `A^U = A`), the internal-hom fixed points identify
with the internal hom of the fixed points as `Rep ℤ (G ⧸ U)`:
`Hom_ℤ(A,C)^U ≅ Hom_ℤ(A^U, C^U)`.

Reason: `Hom_ℤ(A,C)^U = Hom_{ℤ[U]}(A,C)`; with `U` acting trivially on `A`,
`U`-equivariance forces the image of any `U`-fixed homomorphism into `C^U`, so
this is `Hom_ℤ(A^U, C^U)`.  **This identification is FALSE for general `U`** — it
is precisely the trivial-`U`-action hypothesis that makes it hold. -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form; coefficient identification at a
-- trivial-action layer). See also profinite-cohom:colim (the modules `A^U` over `G/U`).
-- `@[implicit_reducible]`: a transparent wrapper (`homFixedRepIsoOfSubgroup` at `↑U`).
@[implicit_reducible]
noncomputable def homFixedRepIso {k : Type} [CommRing k] (A C : Rep k G)
    (U : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U : Subgroup G)) (a : A), A.ρ (u : G) a = a) :
    Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G) ≅
      (Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
        (Rep.quotientToInvariants C (U : Subgroup G)) :=
  homFixedRepIsoOfSubgroup A C (U : Subgroup G) htriv

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Underlying-vector action of `homFixedRepIso` (forward).**  On the underlying
`C^U` output, `homFixedRepIso` sends `x` (a `U`-fixed `Hom(A,C)`) applied at
`a : A^U` to `x.1 a.1` (identity on vectors, corestricted). -/
lemma homFixedRepIso_hom_hom_apply_coe {k : Type} [CommRing k] (A C : Rep k G)
    (U : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U : Subgroup G)) (a : A), A.ρ (u : G) a = a)
    (x : (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)).V)
    (a : (Rep.quotientToInvariants A (U : Subgroup G)).V) :
    ((show (Rep.quotientToInvariants A (U : Subgroup G)).V →ₗ[k]
          (Rep.quotientToInvariants C (U : Subgroup G)).V from
        (homFixedRepIso A C U htriv).hom.hom x) a).val
      = (show A.V →ₗ[k] C.V from x.val) a.val := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Underlying-vector action of `homFixedRepIso` (inverse).**  On the underlying
`Hom(A,C)` output, `homFixedRepIso.inv` sends `φ` (a `Hom(A^U,C^U)`) to the map
`b ↦ (φ ⟨b, _⟩).1` (extend by the trivial `U`-fixing witness). -/
lemma homFixedRepIso_inv_hom_apply_coe {k : Type} [CommRing k] (A C : Rep k G)
    (U : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U : Subgroup G)) (a : A), A.ρ (u : G) a = a)
    (φ : ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
      (Rep.quotientToInvariants C (U : Subgroup G))).V)
    (b : A.V) :
    (show A.V →ₗ[k] C.V from ((homFixedRepIso A C U htriv).inv.hom φ).val) b
      = ((show (Rep.quotientToInvariants A (U : Subgroup G)).V →ₗ[k]
            (Rep.quotientToInvariants C (U : Subgroup G)).V from φ)
          (⟨b, fun s => htriv s b⟩ : (Rep.quotientToInvariants A (U : Subgroup G)).V)).val := rfl

/-- **The invariants of a finitely generated `Rep ℤ` are finitely generated.**  `A^U` is a
submodule of the f.g. `ℤ`-module `A`, hence f.g. over the Noetherian ring `ℤ`.  The `Module ℤ`
on `A^U` is `Rep`'s (`A.hV2`), so the argument crosses the `A.hV2` vs
`AddCommGroup.toIntModule` diamond (TechDebt Part I §8; `tasks/sources/BUMP.md` §A.1).
Shared by `finite_homFixedLayer` and `finiteLayerDegOneTNCharacterModule`. -/
theorem finite_quotientToInvariants {H : Type} [Group H] (A : Rep ℤ H) [Module.Finite ℤ A]
    (U : Subgroup H) [U.Normal] : Module.Finite ℤ (Rep.quotientToInvariants A U) := by
  have hAnoeth : @IsNoetherian ℤ ↑A _ _ A.hV2 := by
    convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2
  have hFG := hAnoeth.noetherian
    (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2 (A.ρ.comp U.subtype))
  convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
    (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2 (A.ρ.comp U.subtype))).mpr hFG using 2
  first | exact Subsingleton.elim _ _

/-- **The invariants of a finitely generated free `Rep ℤ` are free.**  `A^U` is f.g.
(`finite_quotientToInvariants`) and torsion-free (its scalar action is computed in the free,
hence torsion-free, `A`), hence free over the PID `ℤ`
(`Module.free_of_finite_type_torsion_free'`). -/
theorem free_quotientToInvariants {H : Type} [Group H] (A : Rep ℤ H) [Module.Finite ℤ A]
    [Module.Free ℤ A] (U : Subgroup H) [U.Normal] :
    Module.Free ℤ (Rep.quotientToInvariants A U) := by
  have := finite_quotientToInvariants A U
  -- `HasUniqueDiv A` (an additive-group property, diamond-free): from the
  -- given `[Module.Free ℤ A]` via `Free → IsTorsionFree → HasUniqueDiv`.
  have hATF : HasUniqueDiv ↑A :=
    Module.isTorsionFree_int_iff_hasUniqueDiv.mp
      (by convert (inferInstance : Module.IsTorsionFree ℤ A) using 2; exact Subsingleton.elim _ _)
  -- Mathlib's `HasUniqueDiv → IsTorsionFree ℤ` instance is over `AddCommGroup.toIntModule`;
  -- we need it over `A.hV2` (the default since Mathlib #44219), so state it directly from `hATF`.
  have hTFA : Module.IsTorsionFree ℤ ↑A :=
    ⟨fun r hr x y h => zsmul_right_injective (by simpa [isRegular_iff_ne_zero] using hr)
      (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h)⟩
  -- `A^U` is the invariants submodule of `A`, hence torsion-free: scalar action is computed in `A`.
  have hTF : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A U) :=
    ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      -- `simp` lands on the raw `ZSMul` action; `isSMulRegular` speaks the `Module ℤ` action
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  exact Module.free_of_finite_type_torsion_free'

omit [TotallyDisconnectedSpace G] in
/-- **Cofinal-layer finiteness of `Θⁱ(G/U, Hom(A,C)^U)`** (`tn:nakayama-tate`,
finite/Hom form, applied to `H = G/U`).  For a finitely-generated ℤ-free discrete
`A`, a formation module `C`, and an open normal `U` acting trivially on `A`
(`htriv`, equivalently `A^U = A`), the finite layer `Θⁱ(G/U, Hom(A,C)^U)` is a
**finite** group.

Proof route: identify the layer coefficients via `homFixedRepIso`
(`Hom(A,C)^U ≅ Hom(A^U, C^U)`), then apply `tn_nakayama_tate_finite` to the
finite group `G ⧸ U` with `A' = A^U` (f.g. ℤ-free, since `A^U = A`) and class
module `C' = C^U` (`FormationModule.isClassModule_fixed`,
`fundamentalClassLayer_isFundamental`, with the fundamental class represented by a
`2`-cocycle via surjectivity of `groupCohomology.H2π`). -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form) applied at the cofinal
-- trivial-action layers of cf:nakayama-tate-profinite.
theorem finite_homFixedLayer (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (hA : IsDiscrete A) {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ)
    (U : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U : Subgroup G)) (a : A), A.ρ (u : G) a = a) :
    Finite ((_root_.tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G))) := by
  have _ := hA
  classical
  have : (U : Subgroup G).Normal := U.isNormal'
  -- `A^U` is f.g. `ℤ`-free (`finite_quotientToInvariants`, `free_quotientToInvariants`).
  have := finite_quotientToInvariants A (U : Subgroup G)
  have := free_quotientToInvariants A (U : Subgroup G)
  -- Class-module / fundamental-class inputs for `G/U`.
  have hC : TateCohomology.IsClassModule (Rep.quotientToInvariants C (U : Subgroup G)) :=
    fm.isClassModule_fixed U.toOpenSubgroup
  have hγ := fundamentalCocycleLayer_isFundamental fm U.toOpenSubgroup
  -- Finite Tate–Nakayama on `H = G/U`: first conjunct gives finiteness of
  -- `Ĥⁱ(G/U, Hom(A^U, C^U))`.
  have hfin :=
    (TateCohomology.tn_nakayama_tate_finite (Rep.quotientToInvariants C (U : Subgroup G))
      (fundamentalCocycleLayer fm U.toOpenSubgroup) hC hγ
      (Rep.quotientToInvariants A (U : Subgroup G)) i).1
  -- Transport across the coefficient identification `Hom(A,C)^U ≅ Hom(A^U, C^U)`.
  have : Finite ((_root_.tateCohomologyFunctor i).obj
      ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
        (Rep.quotientToInvariants C (U : Subgroup G)))) := hfin
  exact Finite.of_equiv _
    ((( _root_.tateCohomologyFunctor i).mapIso
      (homFixedRepIso A C U htriv)).symm.toLinearEquiv.toEquiv)

end ClassFieldTheory
