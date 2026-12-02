/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyTransport

public import CFT.RepresentationTheory.Homological.ContCohomology.TopologicalModels


/-!
# Naturality of continuous group-transport with `continuousInf`

This module supplies the piece of infrastructure connecting the *group-transport*
isomorphism `continuousCohomologyTransport` / `continuousCohomologyResNatIso`
(`ContinuousCohomologyTransport.lean`) with the canonical continuous inflation
`continuousInf` (`Inflation.lean`) along a quotient by an open normal subgroup.

Let `P` be a topological group, `φ : P ≃ₜ* P` a topological group automorphism, and
`W : OpenNormalSubgroup P` an open normal subgroup preserved by `φ`, so that `φ`
descends to a topological group automorphism `φ̄ : (P ⧸ W) ≃ₜ* (P ⧸ W)` with
`mk_W ∘ φ = φ̄ ∘ mk_W`. For a coefficient `A : Rep k P` with a compatible
coefficient iso `e : discreteModel A ≅ res φ (discreteModel A)` and a
compatible iso `ē : A^W ≅ res φ̄ A^W` on the `W`-fixed points, the square

    Hⁿ_cont(P ⧸ W, A^W)  --continuousInf-->  Hⁿ_cont(P, A)
          |  transport φ̄ ē                       |  transport φ e
          v                                       v
    Hⁿ_cont(P ⧸ W, A^W)  --continuousInf-->  Hⁿ_cont(P, A)

commutes.

The one nontrivial input is the *coefficient compatibility* `hcoeff` (the square
of coefficient morphisms in `TopRep k P` relating `coeffInf`, `e`, and `ē`).  On
Mathlib's API (#41144; statements reshaped along `tasks/sources/CONTCOHOM_TOPREP.md` §2)
every map in the square is a `ContinuousCohomology.map` — `continuousInf` along
`QuotientTopGroup.mk W`, each transport along `φ.symm` resp. `φ̄.symm` — so the proof merges
each side into a single `map` (`ContinuousCohomology.map_comp`) and compares the two composite
group homs (the descent identity, inverted) and the two coefficient maps (`hcoeff`, pointwise)
with the congruence `ContinuousCohomology.map_congr`.  `port-source` needed a cochain-level
assembly of four naturality squares under relaxed transparency and a raised heartbeat budget;
neither is needed here.

## Main result

* `ContinuousCohomology.continuousInf_comp_continuousCohomologyTransport` — the
  commuting square above, at the level of `Iso.hom`.

## Scope

This lemma is about `continuousInf` and the transport ONLY; it deliberately does
NOT fold in any layer identifications (`continuousLayerTransportMap`,
`finiteGroupCohomologyIso`, `layerHom` range, `conjEndo`). Those belong to the
callers that combine this lemma with the finite bridge
`forget_continuousCohomologyResNatIso_eq` at the finite quotient.
-/

@[expose] public section

open CategoryTheory TopRep

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

-- blueprint.tex profinite-cohom:colim / sec:profinite-cohom
-- (transport commutes with inflation along a quotient)
/-- **Naturality of continuous group-transport with `continuousInf`.**

Given a topological group automorphism `φ : P ≃ₜ* P`, an open normal subgroup
`W : OpenNormalSubgroup P`, a descended automorphism `φ̄ : (P ⧸ W) ≃ₜ* (P ⧸ W)`
with the descent identity `hdesc : φ̄ ∘ mk_W = mk_W ∘ φ`, a coefficient
`A : Rep k P`, and compatible coefficient isos

* `e : discreteModel A ≅ res φ (discreteModel A)` on `A`, and
* `ē : A^W ≅ res φ̄ A^W` on the `W`-fixed points,

satisfying the coefficient compatibility `hcoeff`
(`coeffInf ≫ e = (res mk_W) ē ≫ resSquareCoeff ≫ (res φ) coeffInf` in `TopRep k P`), the
inflation square

  `continuousInf A n W ≫ (continuousCohomologyTransport φ n e).hom`
    `= (continuousCohomologyTransport φ̄ n ē).hom ≫ continuousInf A n W`

commutes.

(Reshaped along `tasks/sources/CONTCOHOM_TOPREP.md` §2: coefficients in `TopRep`, `fixedRepTop A W`
is `(relInvariantsFunctor k W).obj (discreteModel A)`, the descent identity is stated for the
bundled continuous quotient map `QuotientTopGroup.mk W` (whose underlying monoid hom is
`QuotientGroup.mk' W`), and the `eqToHom (congrArg …)` coefficient identification is the
identity morphism `resSquareCoeff` of `ContinuousCohomologyTransport.lean`.) -/
theorem continuousInf_comp_continuousCohomologyTransport
    (A : Rep k P) (n : ℕ) (W : OpenNormalSubgroup P)
    (φ : P ≃ₜ* P)
    (φbar : (P ⧸ (W : Subgroup P)) ≃ₜ* (P ⧸ (W : Subgroup P)))
    (hdesc : (contHom φbar).comp (QuotientTopGroup.mk (W : Subgroup P))
        = (QuotientTopGroup.mk (W : Subgroup P)).comp (contHom φ))
    (e : discreteModel A ≅ res ((contHom φ : P →ₜ* P) : P →* P) (discreteModel A))
    (ebar : (relInvariantsFunctor k (W : Subgroup P)).obj (discreteModel A) ≅
      res ((contHom φbar : _ →ₜ* _) : _ →* _)
        ((relInvariantsFunctor k (W : Subgroup P)).obj (discreteModel A)))
    (hcoeff : coeffInf (discreteModel A) (W : Subgroup P) ≫ e.hom
        = (resFunctor ((QuotientTopGroup.mk (W : Subgroup P) : P →ₜ* _) : P →* _)).map ebar.hom
          ≫ resSquareCoeff φbar φ (QuotientTopGroup.mk (W : Subgroup P))
              (QuotientTopGroup.mk (W : Subgroup P)) hdesc _
          ≫ (resFunctor ((contHom φ : P →ₜ* P) : P →* P)).map
              (coeffInf (discreteModel A) (W : Subgroup P))) :
    continuousInf (discreteModel A) n W ≫ (continuousCohomologyTransport φ n e).hom
      = (continuousCohomologyTransport φbar n ebar).hom ≫ continuousInf (discreteModel A) n W := by
  -- Each transport is a single `map` along `ψ.symm`.
  have ht {R : Type u} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] (ψ : R ≃ₜ* R)
      {A' B' : TopRep.{u} k R} (e' : A' ≅ res ((contHom ψ : R →ₜ* R) : R →* R) B') :
      (continuousCohomologyTransport ψ n e').hom =
        ContinuousCohomology.map (contHom ψ.symm)
          ((resFunctor ((contHom ψ.symm : R →ₜ* R) : R →* R)).map e'.hom ≫
            (continuousCohomologyResRoundTrip ψ B').hom) n := by
    rw [continuousCohomologyTransport, Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map,
      continuousCohomologyCochainsTransport]
  -- Merge each side into a single `map` along the composite group hom.
  have hL := ContinuousCohomology.map_comp (QuotientTopGroup.mk (W : Subgroup P))
    (contHom φ.symm) (coeffInf (discreteModel A) (W : Subgroup P))
    ((resFunctor ((contHom φ.symm : P →ₜ* P) : P →* P)).map e.hom ≫
      (continuousCohomologyResRoundTrip φ (discreteModel A)).hom) n
  have hR := ContinuousCohomology.map_comp (contHom φbar.symm)
    (QuotientTopGroup.mk (W : Subgroup P))
    ((resFunctor ((contHom φbar.symm : P ⧸ (W : Subgroup P) →ₜ* P ⧸ (W : Subgroup P)) :
        P ⧸ (W : Subgroup P) →* P ⧸ (W : Subgroup P))).map ebar.hom ≫
      (continuousCohomologyResRoundTrip φbar
        ((relInvariantsFunctor k (W : Subgroup P)).obj (discreteModel A))).hom)
    (coeffInf (discreteModel A) (W : Subgroup P)) n
  rw [ht, ht, continuousInf, ← hL, ← hR]
  refine ContinuousCohomology.map_congr (ContinuousMonoidHom.ext fun x => ?_) ?_ n
  · have h := DFunLike.congr_fun hdesc (φ.symm x)
    simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply, contHom,
      ContinuousMonoidHom.coe_ofClass, ContinuousMulEquiv.apply_symm_apply] at h ⊢
    rw [← h, ContinuousMulEquiv.symm_apply_apply]
  · ext x
    have h := DFunLike.congr_fun (congrArg TopRep.Hom.hom hcoeff) x
    exact h

end ContinuousCohomology
