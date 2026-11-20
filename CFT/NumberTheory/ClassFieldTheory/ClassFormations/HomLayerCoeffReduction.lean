/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerHomTN

public import CFT.RepresentationTheory.Homological.ContCohomology.QuotientRelabel

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerShortExact


/-!
# Coefficient reduction for the internal-hom fixed layer at a general `U`

For a profinite group `G`, a discrete `G`-module `A`, coefficients `C : Rep k G`,
an open normal subgroup `U`, and an open normal `W ≤ U` acting *trivially* on `A`
(`IsFixedBy A W`, i.e. `A^W = A`), the `U`-fixed points of the internal hom
`Hom_k(A,C)` reduce to the internal hom of the `W`-fixed points, taken over the
**finite** relative group `Γ = G ⧸ W`:

  `Hom_k(A,C)^U = Hom_{k[U]}(A,C) = Hom_{k[U/W]}(A, C^W)`  as `G/U`-modules.

`U`-equivariance together with `W` acting trivially on `A` (`A^W = A`) forces
every `U`-fixed homomorphism to land in `C^W`.  This is the same *kind* of
identification as `homFixedRepIso` (in `CFT/ClassFormations/FiniteLayerHomTN.lean`)
but does **not** require `U` to act trivially on `A` — only the smaller `W` does.

## Main definition

* `ClassFieldTheory.homLayerCoeffReductionIso` — the `Rep k (G ⧸ U)`
  isomorphism

    `Rep.quotientToInvariants ((Rep.ihom A).obj C) U`
      `≅ Rep.res ē.toMonoidHom`
          `(Rep.quotientToInvariants`
            `((Rep.ihom (Rep.quotientToInvariants A W)).obj (Rep.quotientToInvariants C W)) Ū)`

  where `Ū := (U : Subgroup G).map (QuotientGroup.mk' W)` is the image of `U` in
  `Γ = G ⧸ W`, and `ē : G ⧸ U ≃* (G ⧸ W) ⧸ Ū` is the inverse of Noether's third
  isomorphism `QuotientGroup.quotientQuotientEquivQuotient`.  The right-hand side
  is transported back to `Rep k (G ⧸ U)` along `ē`, so the two sides live in the
  same category.

This module lives in the `ClassFormations` part and imports no `CFT/Duality/`
module (avoiding the import cycle); the `homRep`/`homRepFix` Duality wrappers are
deliberately not reused — coefficients are written directly as `(Rep.ihom A).obj C`.
-/

@[expose] public section

open CategoryTheory Rep

namespace ClassFieldTheory

open ContinuousCohomology (IsDiscrete IsFixedBy)

open Representation (invariants)

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

set_option backward.isDefEq.respectTransparency false in
/-- **Coefficient reduction of the internal-hom fixed layer at a general `U`**
(`tn:nakayama-tate`, finite/Hom form; profinite general-`U` coefficient step).

For an open normal `W ≤ U` acting trivially on `A` (`hW : IsFixedBy A W`, i.e.
`A^W = A`), the `U`-fixed internal hom identifies with the internal hom of the
`W`-fixed points over the finite relative group `Γ = G ⧸ W`, transported to
`Rep k (G ⧸ U)` along Noether's third isomorphism `ē : G ⧸ U ≃* (G ⧸ W) ⧸ Ū`.

Reason: `Hom_k(A,C)^U = Hom_{k[U]}(A,C)`; since `W` acts trivially on `A`,
`W`-equivariance of any `U`-fixed hom forces its image into `C^W`, so it is a
`k[U/W]`-hom `A → C^W`.  Unlike `homFixedRepIso`, this does **not** require `U`
itself to act trivially on `A` — only the smaller `W` does. -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form; general-U coefficient reduction).
-- The group-relabel is Noether's third isomorphism (foundations:conj analogue).
noncomputable def homLayerCoeffReductionIso {k : Type} [CommRing k] (A C : Rep k G)
    (U W : OpenNormalSubgroup G)
    (hW : IsFixedBy A (W : Subgroup G)) (hWU : (W : Subgroup G) ≤ (U : Subgroup G)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G) ≅
      Rep.res
        (QuotientGroup.quotientQuotientEquivQuotient
          (W : Subgroup G) (U : Subgroup G) hWU).symm.toMonoidHom
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
          (Rep.quotientToInvariants C (W : Subgroup G)))
          ((U : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := by
  -- Length (~60 lines): necessary for this route — `Rep.mkIso` needs the full linear
  -- equivalence (two maps with their fixedness proofs, linearity, inverse laws) plus the
  -- equivariance across the Noether-III relabel. The structural alternative is a composite:
  -- `Hom(A,C)^U ≅ (Hom(A,C)^W)^Ū` (iterated invariants along Noether III), then
  -- `homFixedRepIsoOfSubgroup` at `W` under the `Ū`-invariants functor; Mathlib
  -- has no iterated-invariants iso to build it from, and the in-place construction is the same
  -- size as that missing lemma, so it is kept. Not circular.
  letI : (U : Subgroup G).Normal := U.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  set W' : Subgroup G := (W : Subgroup G) with hW'
  set U' : Subgroup G := (U : Subgroup G) with hU'
  set Ū : Subgroup (G ⧸ W') := U'.map (QuotientGroup.mk' W') with hŪ
  refine Rep.mkIso (Representation.Equiv.mk ?_ ?_)
  · -- underlying `k`-linear equivalence `Hom(A,C)^U ≃ₗ Hom(A^W, C^W)^Ū`
    refine
      { toFun := fun x =>
          ⟨LinearMap.codRestrict (invariants (C.ρ.comp W'.subtype))
              (x.val ∘ₗ (invariants (A.ρ.comp W'.subtype)).subtype)
              (fun a s => by
                -- forward corestriction: `x.1 a ∈ C^W` (uses `x` fixed by `s ∈ W ≤ U`)
                have ha : A.ρ ((s : G))⁻¹ a.val = a.val :=
                  a.property ⟨(s : G)⁻¹, W'.inv_mem s.property⟩
                have hxlin :
                    C.ρ (s : G) ∘ₗ (x.val : ↑A.V →ₗ[k] ↑C.V) ∘ₗ A.ρ ((s : G))⁻¹ =
                      (x.val : ↑A.V →ₗ[k] ↑C.V) := x.property ⟨(s : G), hWU s.property⟩
                have hxa := LinearMap.congr_fun hxlin a.val
                rw [LinearMap.comp_apply, LinearMap.comp_apply, ha] at hxa
                exact hxa),
            fun t => by
              -- `Ū`-invariance of the corestricted hom (uses `x` fixed by `u ∈ U`)
              obtain ⟨u, huU, hut⟩ := t.property
              refine LinearMap.ext fun a => Subtype.ext ?_
              have hxlin :
                  C.ρ (u : G) ∘ₗ (x.val : ↑A.V →ₗ[k] ↑C.V) ∘ₗ A.ρ ((u : G))⁻¹ =
                    (x.val : ↑A.V →ₗ[k] ↑C.V) := x.property ⟨u, huU⟩
              have hxa := LinearMap.congr_fun hxlin a.val
              rw [LinearMap.comp_apply, LinearMap.comp_apply] at hxa
              simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, ← hut,
                QuotientGroup.mk'_apply]
              exact hxa⟩,
        map_add' := fun x y => by ext; rfl,
        map_smul' := fun c x => by ext; rfl,
        invFun := fun φ =>
            ⟨(invariants (C.ρ.comp W'.subtype)).subtype ∘ₗ φ.val ∘ₗ
                LinearMap.id.codRestrict (invariants (A.ρ.comp W'.subtype))
                  (fun a s => hW a (s : G) s.property),
              fun s => by
                -- `U`-invariance of the extended hom (uses `Ū`-invariance of `φ`)
                refine LinearMap.ext fun a => ?_
                have hmem : (QuotientGroup.mk (s : G) : G ⧸ W') ∈ Ū :=
                  Subgroup.mem_map.2 ⟨(s : G), s.property, rfl⟩
                have hφ := LinearMap.congr_fun (φ.property ⟨QuotientGroup.mk (s : G), hmem⟩)
                  (⟨a, fun w => hW a (w : G) w.property⟩ :
                    invariants (A.ρ.comp W'.subtype))
                have hφ' := congrArg Subtype.val hφ
                simp only [LinearMap.comp_apply, Submodule.coe_subtype]
                exact hφ'⟩,
        left_inv := fun x => Subtype.ext (LinearMap.ext fun a => rfl),
        right_inv := fun φ => Subtype.ext (LinearMap.ext fun a => rfl) }
  · -- `G ⧸ U`-equivariance across the third-isomorphism relabel
    intro g
    refine QuotientGroup.induction_on g fun a => ?_
    refine LinearMap.ext fun x => Subtype.ext (LinearMap.ext fun b => Subtype.ext ?_)
    simp only [MonoidHom.comp_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
      LinearMap.coe_restrict_apply]
    rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Underlying-vector action of `homLayerCoeffReductionIso.symm` (inverse).**  The
inverse extends a `Ū`-fixed hom `φ : A^W → C^W` back to the `U`-fixed hom `A → C`
given by `b ↦ (φ ⟨b, _⟩).1` (using `W` acts trivially on `A`, `hW`, so every `b : A`
lands in `A^W`).  Definitional (the underlying linear equiv's `invFun`). -/
-- blueprint.tex tn:nakayama-tate (Hom form; general-U coefficient reduction inverse action)
lemma homLayerCoeffReductionIso_symm_hom_apply_coe {k : Type} [CommRing k] (A C : Rep k G)
    (U W : OpenNormalSubgroup G)
    (hW : IsFixedBy A (W : Subgroup G)) (hWU : (W : Subgroup G) ≤ (U : Subgroup G))
    (φ : (Rep.res
        (QuotientGroup.quotientQuotientEquivQuotient
          (W : Subgroup G) (U : Subgroup G) hWU).symm.toMonoidHom
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
          (Rep.quotientToInvariants C (W : Subgroup G)))
          ((U : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))).V)
    (b : A.V) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    (show A.V →ₗ[k] C.V from
        ((homLayerCoeffReductionIso A C U W hW hWU).symm.hom.hom φ).val) b
      = (((show (Rep.quotientToInvariants A (W : Subgroup G)).V →ₗ[k]
            (Rep.quotientToInvariants C (W : Subgroup G)).V
          from (φ.val : _)) ⟨b, fun s => hW b (s : G) s.property⟩).val : C.V) := rfl

open TateCohomology in
/-- **Coefficient-reduction cohomology iso at a general `U`** (`tn:nakayama-tate`,
profinite general-`U` layer; iso analogue of `homLayerCoeffReductionFinite`).

For an open normal `W ≤ U` acting trivially on `A` (`hW : IsFixedBy A W`) and any
degree `i : ℤ`, the profinite general-`U` Tate layer
`Ĥⁱ(G/U, Hom(A,C)^U)` is *isomorphic* (not merely equifinite) to the finite
relative Tate layer `Ĥⁱ(Γ/N, Hom(A^W, C^W)^N)` over the finite quotient
`Γ = G ⧸ W`, `N = Ū = (U : Subgroup G).map (mk' W)`.

Route: it is the cohomology image of the reduction iso of representations
`homLayerCoeffReductionIso A C U W hW hWU` under
`tateCohomologyIsoOfCompatiblePair` for the inverse Noether-III relabelling
`ē : G ⧸ U ≃* (G ⧸ W) ⧸ Ū` — exactly the iso that `homLayerCoeffReductionFinite`
threads to transfer `Finite`, exposed here directly.  The degree `i` is
unrestricted; positive degree is only needed downstream for the `Ĥⁱ ↔ Hⁱ`
comparison in the assembly. -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form; general-U coefficient-reduction iso).
-- `@[implicit_reducible]`: a transparent wrapper (the `.symm` of one
-- `tateCohomologyIsoOfCompatiblePair` application), so consumers see through it.
@[implicit_reducible]
noncomputable def homLayerCoeffReductionCohomologyIso (A C : Rep ℤ G)
    (U W : OpenNormalSubgroup G)
    (hW : IsFixedBy A (W : Subgroup G)) (hWU : (W : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    (_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) ≅
      (_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
          (Rep.quotientToInvariants C (W : Subgroup G)))
          ((U : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) :=
  letI : (U : Subgroup G).Normal := U.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  -- `ē : G ⧸ U ≃* (G ⧸ W) ⧸ Ū`, the inverse of Noether's third isomorphism.
  (tateCohomologyIsoOfCompatiblePair
    (QuotientGroup.quotientQuotientEquivQuotient
      (W : Subgroup G) (U : Subgroup G) hWU).symm
    (homLayerCoeffReductionIso A C U W hW hWU).symm i).symm

omit [TotallyDisconnectedSpace G] in
open TateCohomology in
/-- **Finiteness transfer across the coefficient-reduction iso** (`tn:nakayama-tate`,
profinite general-`U` layer).  Given the finiteness of the *finite* relative Tate
layer over `Γ = G ⧸ W`,
  `Θⁱ(Γ/N, Hom(A, C^W)^N)` with `N = Ū = (U:Subgroup G).map (mk' W)`,
the profinite general-`U` layer `Θⁱ(G/U, Hom(A,C)^U)` is finite.

Route: `homLayerCoeffReductionIso` gives a `Rep ℤ (G ⧸ U)`-iso
`Rep.quotientToInvariants ((Rep.ihom A).obj C) U ≅`
`Rep.res ē.toMonoidHom (Rep.quotientToInvariants (…) Ū)` for
`ē : G ⧸ U ≃* (G ⧸ W) ⧸ Ū` (Noether's third iso, inverted); its `symm` is a
compatible coefficient iso
`Rep.res ē (Rep.quotientToInvariants (…) Ū) ≅ Rep.quotientToInvariants ((Rep.ihom A).obj C) U`,
so `tateCohomologyIsoOfCompatiblePair ē _ i` yields a `ModuleCat ℤ`-iso of the two
Tate layers, and `Finite` transports across its underlying bijection. -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form; general-U finiteness transfer).
theorem homLayerCoeffReductionFinite (A C : Rep ℤ G)
    (U W : OpenNormalSubgroup G)
    (hW : IsFixedBy A (W : Subgroup G)) (hWU : (W : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    Finite ((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
          (Rep.quotientToInvariants C (W : Subgroup G)))
          ((U : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))) →
      Finite ((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G))) := by
  classical
  let : (U : Subgroup G).Normal := U.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  have : Finite (G ⧸ (W : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (W : Subgroup G) W.isOpen
  let : Fintype ((G ⧸ (W : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) :=
    Fintype.ofFinite _
  intro hfin
  -- `ē : G ⧸ U ≃* (G ⧸ W) ⧸ Ū`, the inverse of Noether's third isomorphism.
  set e := (QuotientGroup.quotientQuotientEquivQuotient
    (W : Subgroup G) (U : Subgroup G) hWU).symm with he
  -- compatible coefficient iso
  -- `Rep.res ē (Rep.quotientToInvariants (…) Ū) ≅ Rep.quotientToInvariants ((ihom A).obj C) U`
  have φ := (homLayerCoeffReductionIso A C U W hW hWU)
  exact Finite.of_equiv _
    (tateCohomologyIsoOfCompatiblePair e φ.symm i).toLinearEquiv.toEquiv

end ClassFieldTheory
