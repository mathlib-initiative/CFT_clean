/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRep

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimeToPTorsion

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairing

public import Mathlib.LinearAlgebra.LeftExact

/-!
# Part 10: coefficient-side algebra of the `A ⧸ T_{p'}` reduction

This module carries out the coefficient side of Step 3 of the abstract duality
theorem (blueprint.tex `\label{dual:abstract}` (ii) Step 3, lines ~8543–8559),
applying the contravariant left-exact functor `Hom(-,C)` to the prime-to-`p`
torsion short exact sequence

  `0 → T_{p'} →ⁱ A →q A ⧸ T_{p'} → 0`

of finitely generated discrete `G`-modules from
`CFT/Duality/PrimeToPTorsion.lean` (`dual-5-1-2-1`).

## Main declarations (namespace `TateCohomology`)

* `TateCohomology.precompHomRep φ C` — the pullback (precomposition) morphism
  `Hom(B,C) ⟶ Hom(A,C)` induced by `φ : A ⟶ B`, i.e. `Hom(-,C)` applied
  contravariantly in the first variable, `f ↦ f ∘ φ`.  Its underlying `k`-linear
  map is `(LinearMap.llcomp k A.V B.V C.V).flip φ.hom.toLinearMap`.
* `TateCohomology.qStar p hp A C` — `q* : Hom(A ⧸ T_{p'}, C) ⟶ Hom(A,C)`.
* `TateCohomology.iStar p hp A C` — `i* : Hom(A,C) ⟶ Hom(T_{p'},C)`, the next map of
  the `Hom(-,C)` sequence.
* `TateCohomology.qStar_injective` / `qStar_mono` — `q*` is **injective** / a
  monomorphism (`Hom(-,C)` is left exact and `q` is epi).
* `TateCohomology.homRep_exact_qStar_iStar` — the exactness
  `0 → Hom(A/T_{p'},C) →^{q*} Hom(A,C) →^{i*} Hom(T_{p'},C)`
  at `Hom(A,C)` (`ker i* = range q*`), the piece of the `Ext¹` sequence needed
  downstream (fuller `Ext¹` exactness is not required and is omitted).
* `TateCohomology.cokerQStar p hp A C` — `coker q*` realised as the quotient
  representation `Hom(A,C) ⧸ range q*`.
* `TateCohomology.cokerQStarToHomRepT` / `cokerQStarToHomRepT_injective` /
  `cokerQStarToHomRepT_mono` — the induced monomorphism `coker q* ↪ Hom(T_{p'},C)`
  (`coker q*` as a `G`-submodule of `Hom(T_{p'},C)`, via `i*`).
* `TateCohomology.homRepPrimeToPTorsion_killedBy` — `Hom(T_{p'},C)` is killed by the
  prime-to-`p` integer `n` that kills `T_{p'}`.
* `TateCohomology.cokerQStar_exists_killedBy` — hence `coker q*` is killed by the
  same `n` (`∃ n, 0 < n ∧ ¬ p ∣ n ∧ ∀ x : coker q*, n • x = 0`).
* `TateCohomology.isDiscrete_homRep_quotientByPrimeToPTorsion` etc. — the
  discreteness bookkeeping the layerwise consumer needs.

## Reuse

The pullback morphism mirrors Mathlib's `Rep.ihom.map` (which uses
`LinearMap.llcomp` for the *second*-variable functoriality); we take the `.flip`
for the *first* variable.  It is stated over a general commutative base ring `k`
so the `Module k (↑B →ₗ[k] ↑C)` instance resolves to `LinearMap.module` — at the
concrete base ring `ℤ` the competing `AddCommGroup.toIntModule` triggers the
well-known `Module ℤ` diamond (cf. `subrep_quotient_shortExact` in
`CFT/Duality/PrimeToPTorsion.lean`, stated general-`k` for the same reason).
Discreteness of internal homs reuses `TateCohomology.isDiscrete_homRep`
(`CFT/Duality/TopologicalPairing.lean`).  The `T_{p'}` data is imported from
`CFT/Duality/PrimeToPTorsion.lean`.
-/

@[expose] public section

open CategoryTheory Rep Representation ContinuousCohomology

namespace TateCohomology

universe u

section Precomp

variable {k : Type u} [CommRing k] {G : Type} [Group G]

/-- **Precomposition `Hom(-,C)`.** For `φ : A ⟶ B` in `Rep k G`, the pullback
morphism `Hom(B,C) ⟶ Hom(A,C)`, `f ↦ f ∘ φ`, the contravariant action of the
internal hom in its first variable.  The underlying `k`-linear map is
`(LinearMap.llcomp k A.V B.V C.V).flip φ.hom.toLinearMap`; equivariance is `φ`
being an intertwining map (`B.ρ g⁻¹ ∘ φ = φ ∘ A.ρ g⁻¹`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (contravariant `Hom(-,C)` in the first variable)
noncomputable def precompHomRep {A B : Rep k G} (φ : A ⟶ B) (C : Rep k G) :
    (Rep.ihom B).obj C ⟶ (Rep.ihom A).obj C :=
  Rep.ofHom ⟨(LinearMap.llcomp k A.V B.V C.V).flip φ.hom.toLinearMap, fun g => by
    apply LinearMap.ext; intro f
    apply LinearMap.ext; intro a
    simp [Representation.IntertwiningMap.toLinearMap_apply, ← Rep.hom_comm_apply,
      LinearMap.flip_apply, LinearMap.llcomp_apply, Representation.linHom_apply]⟩

theorem precompHomRep_hom_toLinearMap {A B : Rep k G} (φ : A ⟶ B) (C : Rep k G) :
    (precompHomRep φ C).hom.toLinearMap
      = (LinearMap.llcomp k A.V B.V C.V).flip φ.hom.toLinearMap :=
  rfl

/-- The underlying linear map of `precompHomRep φ C` is precomposition with `φ`,
i.e. `LinearMap.lcomp k C.V φ.hom.toLinearMap` (`f ↦ f ∘ φ`). -/
theorem precompHomRep_eq_lcomp {A B : Rep k G} (φ : A ⟶ B) (C : Rep k G) :
    (precompHomRep φ C).hom.toLinearMap = LinearMap.lcomp k C.V φ.hom.toLinearMap := by
  rw [precompHomRep_hom_toLinearMap]
  apply LinearMap.ext; intro f; rfl

/-- **`Hom(-,C)` sends epimorphisms to monomorphisms.** If `φ` is surjective on
underlying modules, then `precompHomRep φ C` is injective. -/
theorem precompHomRep_injective {A B : Rep k G} (φ : A ⟶ B) (C : Rep k G)
    (hφ : Function.Surjective φ.hom.toLinearMap) :
    Function.Injective (precompHomRep φ C).hom.toLinearMap := by
  rw [precompHomRep_eq_lcomp]
  exact LinearMap.lcomp_injective_of_surjective _ hφ

/-- **Left exactness of `Hom(-,C)`.** For an exact `T →ᵢ A →φ Q` with `φ`
surjective, `Hom(Q,C) → Hom(A,C) → Hom(T,C)` is exact. -/
theorem precompHomRep_exact {T A Q : Rep k G} (ι : T ⟶ A) (φ : A ⟶ Q) (C : Rep k G)
    (hex : Function.Exact ι.hom.toLinearMap φ.hom.toLinearMap)
    (hsurj : Function.Surjective φ.hom.toLinearMap) :
    Function.Exact (precompHomRep φ C).hom.toLinearMap
      (precompHomRep ι C).hom.toLinearMap := by
  rw [precompHomRep_eq_lcomp, precompHomRep_eq_lcomp]
  exact LinearMap.exact_lcomp_of_exact_of_surjective C.V hex hsurj

end Precomp

section QuotientLift

/-! ### Lifting a `Rep` morphism through a quotient by a subrepresentation

The induced embedding `coker q* ↪ Hom(T_{p'},C)` is a `Submodule.liftQ` of `i*`
along the quotient projection, promoted to a `Rep`-morphism.  Building it directly
over `ℤ` runs into the `Module ℤ` diamond flagged in the parent task
(`AddCommGroup.toIntModule` vs `Submodule.Quotient.module`/`LinearMap.module` on
the raw quotient and internal-hom carriers).  Stating the construction generically
over a base ring `k` sidesteps the diamond entirely (mirroring `precompHomRep`),
since for a variable `k` there is a unique `Module k` instance on each carrier; the
ℤ-level `coker q*` embedding is then the `k := ℤ` instantiation. -/

variable {k : Type} [CommRing k] {G : Type} [Group G]

/-- **Lift a `Rep k G` morphism `f : A ⟶ B` through the quotient `A ⧸ W`.**  When the
`G`-stable submodule `W` is contained in `ker f`, precomposition-free descent gives
an induced morphism `A ⧸ W ⟶ B`; underlying it is `Submodule.liftQ W f _`, with
equivariance descending from that of `f` by quotient induction. -/
noncomputable def repQuotientLift {A B : Rep k G} (W : Submodule k A.V)
    (le_comap : ∀ g, W ≤ W.comap (A.ρ g)) (f : A ⟶ B)
    (hW : W ≤ LinearMap.ker f.hom.toLinearMap) :
    Rep.quotient A W le_comap ⟶ B :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (Submodule.liftQ W f.hom.toLinearMap hW) <| by
    intro g v
    obtain ⟨x, rfl⟩ := W.mkQ_surjective v
    change Submodule.liftQ _ _ _ ((Rep.quotient A W le_comap).ρ g (W.mkQ x))
      = B.ρ g (Submodule.liftQ _ _ _ (W.mkQ x))
    rw [show (Rep.quotient A W le_comap).ρ g (W.mkQ x) = W.mkQ (A.ρ g x) from rfl,
      Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      Submodule.liftQ_apply]
    exact LinearMap.congr_fun (f.hom.isIntertwining' g) x

/-- On a class `[x] = mkQ x`, `repQuotientLift` is just `f x`. -/
@[simp] theorem repQuotientLift_hom_mkQ {A B : Rep k G} (W : Submodule k A.V)
    (le_comap : ∀ g, W ≤ W.comap (A.ρ g)) (f : A ⟶ B)
    (hW : W ≤ LinearMap.ker f.hom.toLinearMap) (x : A.V) :
    (repQuotientLift W le_comap f hW).hom ((W.mkQ) x) = f.hom.toLinearMap x :=
  Submodule.liftQ_apply _ _ _

/-- `repQuotientLift` is **injective** exactly when `W = ker f` (it suffices that
`ker f ≤ W`, since `W ≤ ker f` is already assumed). -/
theorem repQuotientLift_injective {A B : Rep k G} (W : Submodule k A.V)
    (le_comap : ∀ g, W ≤ W.comap (A.ρ g)) (f : A ⟶ B)
    (hW : W ≤ LinearMap.ker f.hom.toLinearMap)
    (hker : LinearMap.ker f.hom.toLinearMap ≤ W) :
    Function.Injective ⇑(repQuotientLift W le_comap f hW).hom := by
  have h : Function.Injective ⇑(Submodule.liftQ W f.hom.toLinearMap hW) :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot W f.hom.toLinearMap hW hker)
  exact h

end QuotientLift

section Discrete

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (p : ℕ) (hp : p.Prime) (A C : Rep ℤ G)

/-- **`Hom(A,C)` is discrete** (discreteness bookkeeping for the layerwise
consumer). -/
theorem isDiscrete_homRep_ambient [Module.Finite ℤ A]
    (hA : IsDiscrete A) (hC : IsDiscrete C) : IsDiscrete (homRep A C) :=
  isDiscrete_homRep A C hA hC

/-- **`Hom(A ⧸ T_{p'}, C)` is discrete.** -/
-- blueprint.tex dual:abstract (ii) Step 3 (Hom(A/T_{p'},C) discrete)
theorem isDiscrete_homRep_quotientByPrimeToPTorsion [Module.Finite ℤ A]
    (hA : IsDiscrete A) (hC : IsDiscrete C) :
    IsDiscrete (homRep (quotientByPrimeToPTorsion p hp A) C) := by
  -- `quotientByPrimeToPTorsion_finiteModule` needs the `A.hV2`-pinned finiteness;
  -- bridge it from the ambient `[Module.Finite ℤ A]` via `homRep_finite_hV2`.
  have := homRep_finite_hV2 A
  have := quotientByPrimeToPTorsion_finiteModule p hp A
  exact isDiscrete_homRep (quotientByPrimeToPTorsion p hp A) C
    (isDiscrete_quotientByPrimeToPTorsion p hp A hA) hC

end Discrete

-- (The source pinned `Rep.hV2` here with a file-level `attribute [local instance 100000]`;
-- PORT_STANDARD.md rule 1 forbids file-level attributes. Since Mathlib #44219 `Rep.hV2`
-- already outranks `AddCommGroup.toIntModule` (TechDebt.md §C17, "the `Rep ℤ` diamond").)

section HomApply

variable {G : Type} [Group G]

/-- The `X.hV2`/`Y.hV2`-pinned linear-map type underlying `↑(homRep X Y)` (local
copy of `TateCohomology.homRepLM`, which is stated in the topological-group context).
Writing the module instances explicitly sidesteps the `Module ℤ` diamond. -/
abbrev hLM (X Y : Rep ℤ G) :=
  @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) ↑X ↑Y _ _ X.hV2 Y.hV2

/-- Diamond-safe application of an internal-hom vector (local copy of
`TateCohomology.homRepApply`). -/
@[implicit_reducible]
noncomputable def hApp {X Y : Rep ℤ G} (f : ↑(homRep X Y)) (x : ↑X) : ↑Y :=
  DFunLike.coe (F := hLM X Y) f x

/-- Extensionality for `↑(homRep X Y)` via `hApp`. -/
theorem hApp_ext {X Y : Rep ℤ G} {f g : ↑(homRep X Y)}
    (h : ∀ x, hApp f x = hApp g x) : f = g :=
  DFunLike.ext (F := hLM X Y) f g h

-- §G20 build-certified RETIREMENT (2026-11-02). The `.implicit` seam
-- `↑(homRep X Y) ≠ hLM X Y` needs ONLY `Rep.ihom` (Mathlib, upstream) at `.implicit`.
-- A LOCAL `implicit_reducible` seal on that single carrier retires the flag honestly:
-- flag-free build is GREEN with the seal and RED without it (the seal is load-bearing,
-- not a default-transparency `rfl` escape), and seamcheck `--assume Rep.ihom` clears the
-- stored term with no relocation (no new seam). Supersedes the 2026-11-01 FLOOR note,
-- which described the *tactic* reshape (= the no-seal control, which does fail) — this
-- local-seal variant was untested then. First measured genuine L0 reduction.
attribute [local implicit_reducible] Rep.ihom in
@[simp] theorem hApp_nsmul {X Y : Rep ℤ G} (n : ℕ) (f : ↑(homRep X Y)) (x : ↑X) :
    hApp (n • f) x = n • hApp f x := by
  simp only [hApp]; rw [← LinearMap.smul_apply]; rfl

@[simp] theorem hApp_zero {X Y : Rep ℤ G} (x : ↑X) :
    hApp (0 : ↑(homRep X Y)) x = 0 := rfl

/-- `hApp f` is `ℤ`-linear in the argument (it *is* the pinned linear map `f`):
`hApp f (n • x) = n • hApp f x`. -/
theorem hApp_map_nsmul {X Y : Rep ℤ G} (f : ↑(homRep X Y)) (n : ℕ) (x : ↑X) :
    hApp f (n • x) = n • hApp f x :=
  map_nsmul (show hLM X Y from f) n x

end HomApply

section Maps

variable {G : Type} [Group G] (p : ℕ) (hp : p.Prime) (A C : Rep ℤ G)

/-- **`q* : Hom(A ⧸ T_{p'}, C) ⟶ Hom(A,C)`**, the pullback along the quotient map
`q : A ⟶ A ⧸ T_{p'}` (`Hom(-,C)` applied contravariantly to `q`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (`q*` in the `Hom(-,C)` sequence)
noncomputable def qStar : homRep (quotientByPrimeToPTorsion p hp A) C ⟶ homRep A C :=
  precompHomRep (quotientMap p hp A) C

/-- **`i* : Hom(A,C) ⟶ Hom(T_{p'},C)`**, the pullback along the inclusion
`i : T_{p'} ⟶ A`; the next map of the `Hom(-,C)` exact sequence after `q*`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`i*` in the `Hom(-,C)` sequence)
noncomputable def iStar : homRep A C ⟶ homRep (primeToPTorsionSubrep p hp A) C :=
  precompHomRep (primeToPTorsionIncl p hp A) C

/-- The quotient map `q : A ⟶ A ⧸ T_{p'}` is surjective on underlying modules
(`q` is an epimorphism in `Rep ℤ G`). -/
theorem quotientMap_surjective :
    Function.Surjective ⇑(quotientMap p hp A).hom :=
  (Rep.epi_iff_surjective (quotientMap p hp A)).mp
    (primeToPTorsionSES_shortExact p hp A).epi_g

/-- The underlying `Hom(-,C)`-source exactness `T_{p'} →ⁱ A →ᵠ A ⧸ T_{p'}`, read off
the short exact sequence via the exact forgetful functor `Rep ℤ G ⥤ ModuleCat ℤ`. -/
theorem primeToPTorsion_underlying_exact :
    Function.Exact ⇑(primeToPTorsionIncl p hp A).hom
      ⇑(quotientMap p hp A).hom :=
  LinearMap.exact_subtype_mkQ (primeToPTorsion p hp A)

/-- **`q*` is injective.** `Hom(-,C)` is left exact and `q` is surjective, so
precomposition with `q` is injective. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`q*` injective)
theorem qStar_injective :
    Function.Injective (qStar p hp A C).hom.toLinearMap :=
  precompHomRep_injective (quotientMap p hp A) C (quotientMap_surjective p hp A)

/-- **`q*` is a monomorphism** in `Rep ℤ G`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`q*` mono)
theorem qStar_mono : Mono (qStar p hp A C) :=
  (Rep.mono_iff_injective _).mpr (qStar_injective p hp A C)

/-- **Exactness of `Hom(-,C)` at `Hom(A,C)`.** Applying the left-exact functor
`Hom(-,C)` to the short exact sequence `0 → T_{p'} → A → A ⧸ T_{p'} → 0` gives the
exact row `0 → Hom(A/T_{p'},C) →^{q*} Hom(A,C) →^{i*} Hom(T_{p'},C)`, i.e.
`ker i* = range q*`.  (Only this segment of the fuller `Ext¹` sequence is needed
downstream, so the `Ext¹` terms are omitted.) -/
-- blueprint.tex dual:abstract (ii) Step 3 (Hom(-,C) exact at Hom(A,C))
theorem homRep_exact_qStar_iStar :
    Function.Exact (qStar p hp A C).hom.toLinearMap (iStar p hp A C).hom.toLinearMap :=
  precompHomRep_exact (primeToPTorsionIncl p hp A) (quotientMap p hp A) C
    (primeToPTorsion_underlying_exact p hp A) (quotientMap_surjective p hp A)

end Maps

section Coker

variable {G : Type} [Group G] (p : ℕ) (hp : p.Prime) (A C : Rep ℤ G)

/-- The image submodule `range q* ⊆ Hom(A,C)` — a `G`-stable `ℤ`-submodule (the
range of the `Rep` morphism `q*`). -/
@[implicit_reducible]
noncomputable def qStarRange : Submodule ℤ (homRep A C).V :=
  LinearMap.range (qStar p hp A C).hom.toLinearMap

/-- `range q*` is `G`-stable. -/
theorem qStarRange_le_comap (g : G) :
    qStarRange p hp A C ≤ (qStarRange p hp A C).comap ((homRep A C).ρ g) := by
  rintro x ⟨f, rfl⟩
  refine ⟨(homRep (quotientByPrimeToPTorsion p hp A) C).ρ g f, ?_⟩
  exact LinearMap.congr_fun ((qStar p hp A C).hom.isIntertwining' g) f

/-- **`coker q*`**, realised as the quotient representation `Hom(A,C) ⧸ range q*`
in `Rep ℤ G`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`coker q*` as a `G`-module)
noncomputable abbrev cokerQStar : Rep ℤ G :=
  Rep.quotient (homRep A C) (qStarRange p hp A C) (qStarRange_le_comap p hp A C)

/-- The canonical projection `Hom(A,C) ⟶ coker q*`. -/
noncomputable abbrev cokerQStarMk : homRep A C ⟶ cokerQStar p hp A C :=
  Rep.mkQ (homRep A C) (qStarRange p hp A C) (qStarRange_le_comap p hp A C)

/-- `range q* ⊆ ker i*`, the containment that makes `i*` descend to `coker q*`
(the `.ge` half of the exactness `ker i* = range q*`). -/
theorem qStarRange_le_ker_iStar :
    qStarRange p hp A C ≤ LinearMap.ker (iStar p hp A C).hom.toLinearMap :=
  (LinearMap.exact_iff.mp (homRep_exact_qStar_iStar p hp A C)).ge

/-- `ker i* ⊆ range q*`, the reverse containment of `qStarRange_le_ker_iStar`
(the `.le` half of the exactness `ker i* = range q*`). -/
theorem ker_iStar_le_qStarRange :
    LinearMap.ker (iStar p hp A C).hom.toLinearMap ≤ qStarRange p hp A C :=
  (LinearMap.exact_iff.mp (homRep_exact_qStar_iStar p hp A C)).le

/-- **The induced `G`-equivariant embedding `coker q* ↪ Hom(T_{p'},C)`.**
The map `i* : Hom(A,C) ⟶ Hom(T_{p'},C)` kills `range q* = ker i*`, hence factors
through the projection `Hom(A,C) ⟶ coker q*`; this is the induced `Rep ℤ G`-morphism
`coker q* ⟶ Hom(T_{p'},C)` (the `k := ℤ` instantiation of `repQuotientLift`, which
dodges the `Module ℤ` diamond by being stated over a generic base ring). -/
-- blueprint.tex dual:abstract (ii) Step 3 (coker q* ↪ Hom(T_{p'},C) as G-module)
noncomputable def cokerQStarToHomRepT :
    cokerQStar p hp A C ⟶ homRep (primeToPTorsionSubrep p hp A) C :=
  repQuotientLift (qStarRange p hp A C) (qStarRange_le_comap p hp A C)
    (iStar p hp A C) (qStarRange_le_ker_iStar p hp A C)

/-- Underlying-map description of `cokerQStarToHomRepT` on a class `[f] = mkQ f`:
it is just `i* f`. -/
@[simp] theorem cokerQStarToHomRepT_apply_mkQ (f : (homRep A C).V) :
    (cokerQStarToHomRepT p hp A C).hom ((qStarRange p hp A C).mkQ f)
      = (iStar p hp A C).hom.toLinearMap f :=
  repQuotientLift_hom_mkQ _ _ _ _ f

/-- **`coker q* ↪ Hom(T_{p'},C)` is injective** on underlying `V`.  Its kernel is
`ker i* / range q*`, which is trivial because `ker i* = range q*`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (coker q* ↪ Hom(T_{p'},C) injective)
theorem cokerQStarToHomRepT_injective :
    Function.Injective ⇑(cokerQStarToHomRepT p hp A C).hom :=
  repQuotientLift_injective _ _ _ _ (ker_iStar_le_qStarRange p hp A C)

/-- **`coker q* ↪ Hom(T_{p'},C)` is a monomorphism** in `Rep ℤ G`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (coker q* ↪ Hom(T_{p'},C) mono)
theorem cokerQStarToHomRepT_mono : Mono (cokerQStarToHomRepT p hp A C) :=
  (Rep.mono_iff_injective _).mpr (cokerQStarToHomRepT_injective p hp A C)

end Coker

section KilledBy

variable {G : Type} [Group G] (p : ℕ) (hp : p.Prime) (A C : Rep ℤ G)

/-- **`Hom(T_{p'},C)` is killed by any `n` killing `T_{p'}`.** A homomorphism out of
a group annihilated by `n` is annihilated by `n`: `(n • f)(x) = f(n • x) = f 0 = 0`
for `x ∈ T_{p'}`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (Hom(T_{p'},C) killed by n)
theorem homRepPrimeToPTorsion_killedBy [Module.Finite ℤ A.V] :
    ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧
      ∀ f : ↑(homRep (primeToPTorsionSubrep p hp A) C), n • f = 0 := by
  obtain ⟨n, hn0, hnp, hnkill⟩ := primeToPTorsion_exists_killedBy p hp A
  refine ⟨n, hn0, hnp, fun f => ?_⟩
  apply hApp_ext
  intro x
  rw [hApp_nsmul, hApp_zero, ← hApp_map_nsmul, hnkill x, hApp]
  exact map_zero (show hLM _ _ from f)

/-- **`coker q*` is killed by `n`.** For any `f : Hom(A,C)`, `n • f` vanishes on
`T_{p'}` (which is killed by `n`), hence factors through `q`, i.e. `n • f ∈ range q*`;
so `n • [f] = 0` in `coker q*`.  Delivered in the shape of
`primeToPTorsion_exists_killedBy`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (coker q* killed by n prime to p)
theorem cokerQStar_exists_killedBy [Module.Finite ℤ A.V] :
    ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ ∀ x : cokerQStar p hp A C, n • x = 0 := by
  obtain ⟨n, hn0, hnp, hkill⟩ := homRepPrimeToPTorsion_killedBy p hp A C
  refine ⟨n, hn0, hnp, fun x => ?_⟩
  obtain ⟨f, rfl⟩ := (qStarRange p hp A C).mkQ_surjective x
  rw [← map_nsmul, Submodule.mkQ_apply]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  -- `n • f ∈ range q*` because, by left-exactness `range q* = ker i*`, it suffices
  -- that `i*(n • f) = n • i*(f) = 0`, and `i*(f) : Hom(T_{p'},C)` is killed by `n`.
  have hker : (iStar p hp A C).hom.toLinearMap (n • f) = 0 := by
    rw [map_nsmul]
    exact hkill _
  exact (homRep_exact_qStar_iStar p hp A C (n • f)).mp hker

end KilledBy

end TateCohomology
