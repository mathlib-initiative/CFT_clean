/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryagin

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.Duality


/-!
# Clean finite-group Tate cup-product duality for f.g. `ℤ`-free modules

For a **finite** group `Q` (`[Finite Q] [DecidableEq Q]`, discrete Tate layers)
and a finitely generated `ℤ`-free `Q`-representation `B`
(`[Module.Finite ℤ B] [Module.Free ℤ B]`), this file packages the **clean Tate
self-duality** into Pontryagin-dual form:
```
Multiplicative Ĥⁿ(Q, Hom(B,ℤ)) ≃* PontryaginDual (Multiplicative Ĥ⁻ⁿ(Q, B)).
```
This is the trivial-`ℤ` analog of
`ClassFieldTheory.nakayamaTatePontryaginEquiv`: the "class module" role is
played by `ℤ` with the cup pairing landing in `Ĥ⁰(Q, ℤ) ≅ ℤ/#Q ↪ ℚ/ℤ`.  Note
that `ℤ` is **not** a class module for a general finite `Q`, so
`nakayamaTatePontryaginEquiv` does not apply; the perfectness instead comes from
the `ℤ`-coefficient duality theorem `tn:duality-Z`.

## Route

* `TateCohomology.tn_duality_Z B n` (blueprint `tn:duality-Z`) gives
  `IsIso (dualityAdjointZ B n)`, the `ModuleCat ℤ` iso
  `Ĥⁿ(Q, Hom(B,ℤ)) ≅ (ihom Ĥ⁻ⁿ(Q,B)).obj Ĥ⁰(Q,ℤ)`, whenever `B` is `ℤ`-free.
* The trivial-module degree-0 identification `Ĥ⁰(Q,ℤ) ≅ ℤ/#Q`
  (`tateCohomologyIsoNormQuotient` + `cokernelTateH0NormTrivialIsoZMod`) together
  with the torsion identification `ZMod #Q ≅ (1/#Q)ℤ/ℤ ⊆ ℚ/ℤ`
  (`zmodQZTorsionEquiv`) and the torsion/`ℚ/ℤ` arrow bookkeeping
  (`torsionArrowEquiv`, `qArrowCharEquiv`) turn the internal-hom
  `Ĥ⁻ⁿ(Q,B) →ₗ[ℤ] Ĥ⁰(Q,ℤ)` into `CharacterModule Ĥ⁻ⁿ(Q,B)`.  This is
  `cleanTateDualIso`, the exact trivial-`ℤ`/degree-0 analog of
  `ClassFieldTheory.nakayamaTateDualIso`.
* `ContinuousCohomology.characterModulePontryaginDualEquiv` transports the
  finite `CharacterModule` dual into the topological Pontryagin dual, giving
  `cleanTatePontryaginEquiv`.

Both `[Module.Free ℤ B]` and `[Module.Finite ℤ B]` are carried exactly; no new
axioms are introduced.  This module lives in the `ClassFormations` part and
imports no `CFT/Duality/` module (cycle discipline).
-/

@[expose] public section

open CategoryTheory MonoidalCategory TateCohomology
open TateCohomology ClassFieldTheory ContinuousCohomology

namespace ClassFieldTheory

-- `Fintype` out of `[Finite]` (`tateCohomology`): `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids. A
-- named `local instance` is `instanceReducible`, so the statements stay defeq-interchangeable
-- with the `Fintype.ofFinite _` spelling of the neighbouring modules.
noncomputable local instance instFintypeOfFiniteCleanFiniteTateDuality
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

-- Finite refactor (p15-finite-refactor-1-1-1, FACT-1): uniform Fintype.ofFinite

variable {Q : Type} [Group Q] [Finite Q] [DecidableEq Q]

/-- **Object-level clean Tate duality in `CharacterModule` form** (trivial-`ℤ`
coefficient, degree `n`).  For a finite group `Q` and a `ℤ`-free `Q`-module `B`,
the `ModuleCat ℤ` isomorphism
`Ĥⁿ(Q, Hom(B,ℤ)) ≅ CharacterModule Ĥ⁻ⁿ(Q, B)`, obtained from the `ℤ`-duality
adjoint isomorphism `dualityAdjointZ` (`tn:duality-Z`) by identifying the codomain
`Ĥ⁰(Q,ℤ)` with the `#Q`-torsion `(1/#Q)ℤ/ℤ ⊆ ℚ/ℤ` and reading the internal-hom
`Ĥ⁻ⁿ(Q,B) →ₗ Ĥ⁰(Q,ℤ)` as a `ℚ/ℤ`-valued character.  This is the trivial-`ℤ`,
degree-0-pairing analog of `nakayamaTateDualIso` (which pairs into `Ĥ²` of a class
module). -/
-- blueprint.tex tn:duality-Z (CharacterModule form) + foundations:tate-def (Ĥ⁰(Q,ℤ)=ℤ/#Q)
noncomputable def cleanTateDualIso
    (B : Rep ℤ Q) [Module.Free ℤ B] (n : ℤ) :
    tateCohomology ((Rep.ihom B).obj (Zrep (G := Q))) n ≅
      ModuleCat.of ℤ (CharacterModule (tateCohomology B (-n))) := by
  -- Length (43 lines, ~half comments): necessary as a construction — four named
  -- identifications assembled into one iso. The `hZ0`/`e0`/`ea`/`codEquiv` codomain pipeline
  -- duplicates `nakayamaTateDualIso`'s (FiniteNakayamaTatePontryagin); a shared
  -- `(ihom X).obj (ℚ/ℤ)[#Q] ≃ₗ CharacterModule X` def is the extraction, not done here
  -- because re-assembling `nakayamaTateDualIso` from it would break its `rfl` bridges
  -- (`nakayamaTateDualIso_zrep_zero_eq_tnZeroDual`). Strategy direct, not circular.
  classical
  -- `B` is `ℤ`-free, so the `ℤ`-coefficient duality adjoint is an iso (`tn_duality_Z`).
  haveI := tn_duality_Z B n
  -- Every element of `Ĥ⁻ⁿ(Q,B)` is `#Q`-torsion (`foundations:annihilation`).
  have hX : ∀ x : (tateCohomology B (-n) : Type),
      (Nat.card Q : ℤ) • x = 0 := by
    intro x
    rw [Nat.card_eq_fintype_card, natCast_zsmul]
    exact card_smul_tateCohomology B (-n) x
  -- Trivial-module degree-0 identification `Ĥ⁰(Q,ℤ) ≅ ℤ/#Q`.
  let hZ0 : tateCohomology (Zrep (G := Q)) 0 ≅
      ModuleCat.of ℤ (ZMod (Nat.card Q)) :=
    tateCohomologyIsoNormQuotient (Zrep (G := Q)) ≪≫
      cokernelTateH0NormTrivialIsoZMod Q
  -- `Ĥ⁰(Q,ℤ) ≅ (ℚ/ℤ)[#Q]` (torsion subgroup), as an additive equivalence.
  let e0 :
      (tateCohomology (Zrep (G := Q)) 0 : Type) ≃+
        (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card Q : ℤ)) :=
    hZ0.toLinearEquiv.toAddEquiv.trans (zmodQZTorsionEquiv (G := Q))
  -- Promote to a `ℤ`-linear equivalence (`ℤ`-scalars are unique on both sides).
  let ea :
      tateCohomology (Zrep (G := Q)) 0 ≃ₗ[ℤ]
        (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card Q : ℤ)) :=
    e0.toLinearEquiv (fun r x => by
      simpa only [Int.cast_id] using map_intCast_smul e0 ℤ ℤ r x)
  -- The codomain identification lives on the nice torsion target `T = (ℚ/ℤ)[#Q]`:
  --   `(Ĥ⁻ⁿ(Q,B) ⟶ T) ≃ₗ (Ĥ⁻ⁿ(Q,B) →ₗ T) ≃ₗ (Ĥ⁻ⁿ(Q,B) →ₗ ℚ/ℤ) ≃ₗ CharacterModule …`.
  let codEquiv :
      ((ihom (tateCohomology B (-n))).obj
          (ModuleCat.of ℤ (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})
            (Nat.card Q : ℤ))) : Type)
        ≃ₗ[ℤ] CharacterModule (tateCohomology B (-n)) :=
    ModuleCat.homLinearEquiv.trans
      ((torsionArrowEquiv (tateCohomology B (-n) : Type) hX).trans
        (qArrowCharEquiv (tateCohomology B (-n) : Type)))
  -- Assemble: adjoint iso, reindex `n + -n = 0`, post-compose `ihom.mapIso ea`
  -- (kept in `ModuleCat`), then the codomain identification.
  refine asIso (dualityAdjointZ B n) ≪≫ eqToIso ?_ ≪≫
    (ihom (tateCohomology B (-n))).mapIso ea.toModuleIso ≪≫
    codEquiv.toModuleIso
  · congr 1
    congr 1
    ring

/-- Discrete-topology / finiteness plumbing plus the `CharacterModule`-form iso
give the **clean finite-group Tate cup-product duality in Pontryagin-dual form**.
For a finite group `Q` and a finitely generated `ℤ`-free `Q`-module `B`, and any
`n : ℤ`, the cup product `Ĥⁿ(Q,Hom(B,ℤ)) × Ĥ⁻ⁿ(Q,B) → Ĥ⁰(Q,ℤ) ≅ ℤ/#Q ↪ ℚ/ℤ` is a
perfect pairing, i.e. the group isomorphism
`Multiplicative Ĥⁿ(Q, Hom(B,ℤ)) ≃* PontryaginDual (Multiplicative Ĥ⁻ⁿ(Q, B))`.
Obtained from `cleanTateDualIso` and the finite-level reconciliation
`characterModulePontryaginDualEquiv`.  This is the trivial-`ℤ` analog of
`nakayamaTatePontryaginEquiv` (`ℤ` is *not* a class module, so that theorem does
not apply); the perfectness comes from `tn:duality-Z`. -/
-- blueprint.tex tn:duality-Z (Pontryagin-dual form)
noncomputable def cleanTatePontryaginEquiv
    (B : Rep ℤ Q) [Module.Free ℤ B] [Module.Finite ℤ B] (n : ℤ) :
    Multiplicative ↥((_root_.tateCohomologyFunctor n).obj
        ((Rep.ihom B).obj (Rep.trivial ℤ Q ℤ)))
      ≃* PontryaginDual (Multiplicative ↥((_root_.tateCohomologyFunctor (-n)).obj B)) := by
  classical
  -- `Ĥ⁻ⁿ(Q,B)` is finite (`foundations:annihilation`); give it the discrete
  -- topology so `characterModulePontryaginDualEquiv` applies.
  haveI : Finite ↥(tateCohomology B (-n)) := finite_tateCohomology B (-n)
  -- The `CharacterModule`-form iso, as an additive equivalence.
  let D := cleanTateDualIso B n
  exact (AddEquiv.toMultiplicative D.toLinearEquiv.toAddEquiv).trans
    (characterModulePontryaginDualEquiv ↥(tateCohomology B (-n)))

end ClassFieldTheory
