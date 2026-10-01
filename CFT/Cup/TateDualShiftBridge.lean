/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.TateAssocShiftRight

/-!
# Dual dimension-shift bridge (`tn:duality-QZ`)

This module isolates the `dualShiftBridgeIso*` cluster (previously living inside
`CFT.Cup.TateAssocShiftDown`).  It identifies the contravariant dual (into `ℚ/ℤ`)
of the shift-down / shift-up short complexes with the shift-up / shift-down short
complexes of the dual module, packaged as isomorphisms of short complexes.

Per `tasks/sources/TRANSPORT-API.md` (migration map, item 5): this cluster is
independent of the cup-associativity assembly and sits on the duality critical
path's import cone, so it is split out into its own (early) module.  The
declarations are moved verbatim — identical mathematical content, only the module
boundary changes.  It depends only on `dualSC` (from `TateAssocShiftRight`) and
the `CFT.Foundations` dimension-shift/induced material.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed TensorProduct

namespace CFT.Cup

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (port-cup-l16-1, PORT_STANDARD.md rule 1): the source's file-level
-- `attribute [local instance] Fintype.ofFinite` is replaced by a named `local instance` (the
-- sibling idiom of `CFT/Cup/TateAssocSlotA.lean`), `local` so it does not leak downstream.
noncomputable local instance fintypeOfFiniteTateDualShiftBridge : Fintype G := Fintype.ofFinite G

omit [Finite G] in
/-- **Precomposition description of `MonoidalClosed.pre` on `Rep`.** For
`f : X ⟶ Y`, the natural transformation `MonoidalClosed.pre f` evaluated at `B`
acts on underlying modules by precomposition `φ ↦ φ ∘ₗ f`. This is the local copy
of `CFT.Triviality.HomTensor.pre_app_eq_precompIH` (which lives downstream of this
file and so cannot be imported here); proof route identical (uncurry both sides
against the evaluation pairing). -/
-- blueprint.tex tn:duality-QZ: `pre f` is precomposition on internal Hom
private theorem pre_app_hom_apply {X Y : Rep k G} (f : X ⟶ Y) (B : Rep k G)
    (φ : Y.V →ₗ[k] B.V) :
    ((MonoidalClosed.pre f).app B).hom.toLinearMap φ = φ ∘ₗ f.hom.toLinearMap := by
  exact Foundations.pre_app_hom_apply_eq_comp f B φ

/-- **Norm-map compatibility of the Hom-out-of-induced self-duality**
(`foundations:ind-acyclic`(iii) / `foundations:dim-shift`, used in
`tn:duality-QZ`). Transporting the dual of the constant inclusion
`shiftUpHom A : A ↪ Ind_G(A)` across `ihomIndLeftIso` yields the norm map of the
dual module: for any `B`,
`ihomIndLeftIso A B ≫ normHom ((ihom A).obj B) = (pre (shiftUpHom A)).app B`.
On `φ : Homₖ(Ind_G A, B)` the left path restricts `φ` along the coordinate
inclusions `single σ` then sums over `σ`, while the right path precomposes with
the constant inclusion; these agree because `∑_σ single σ a` is the constant
function `τ ↦ a`. Stated for general coefficients `k` (so `Module k ↑A` has no
instance diamond); instantiated at `k = ℤ`, `B = ℚ/ℤ` for the dual bridge. -/
private theorem ihomIndLeftIso_hom_normHom (A B : Rep k G) :
    (Foundations.ihomIndLeftIso A B).hom
        ≫ Foundations.normHom ((Rep.ihom A).obj B)
      = (MonoidalClosed.pre (Foundations.shiftUpHom A)).app B := by
  -- PORT (port-cup-l16-1, TechDebt.md §C16): the Foundations dual-clause API now states this
  -- square for every coefficient `V`; it replaces the source's elementwise proof.
  exact ((Iso.inv_comp_eq _).mp (Foundations.ihomIndLeftIso_shiftUpHom_compat A B)).symm

/-- **δ-bridge short-complex iso for the dual factor** (`tn:duality-QZ`,
blueprint "General i", ~L3535-3661). The contravariant dual (into `ℚ/ℤ`) of the
shift-*down* short complex `0 → A₋₁ → Ind_G(A) → A → 0`
(`Foundations.shiftDownShortComplex A`) is identified term by term with the
shift-*up* short complex `0 → D A → Ind_G(D A) → (D A)₁ → 0` of the dual module
`D A = (Rep.ihom A).obj ℚ/ℤ` (`Foundations.shiftUpShortComplex (D A)`):

  * `τ₁ = 𝟙 (D A)` — both `X₁` are `(Rep.ihom A).obj ℚ/ℤ` (dualSC.X₁ =
    `(ihom (shiftDownSC A).X₃).obj ℚ/ℤ` with `(shiftDownSC A).X₃ = A`);
  * `τ₂ = (Foundations.ihomIndLeftIso A ℚ/ℤ).hom` — the Hom-out-of-induced
    self-duality `(ihom (ind A)).obj ℚ/ℤ ≅ ind ((ihom A).obj ℚ/ℤ)`
    (`foundations:ind-acyclic`(iii));
  * `τ₃ = (Foundations.shiftUpIter_ihom_iso A 1).inv` — the dual dimension-shift
    identification `shiftUp (D A) ≅ (ihom (shiftDown A)).obj ℚ/ℤ`
    (`shiftUpIter _ 1 = shiftUp _` and `shiftDownIter A 1 = shiftDown A` defeq;
    `foundations:dim-shift` dual clause).

Since all three `τ` are isos, `ShortComplex.isoMk` packages the whole thing as an
iso of short complexes (so `IsIso` of the underlying morphism is automatic). -/
-- blueprint.tex tn:duality-QZ (General i, ~L3535-3661)
@[implicit_reducible]
noncomputable def dualShiftBridgeIso {G : Type} [Group G] [Finite G]
    (A : Rep ℤ G) :
    dualSC (Foundations.shiftDownShortComplex A) (Foundations.QZMod (G := G))
      ≅ Foundations.shiftUpShortComplex
          ((Rep.ihom A).obj (Foundations.QZMod (G := G))) :=
  ShortComplex.isoMk (Iso.refl _)
    (Foundations.ihomIndLeftIso A (Foundations.QZMod (G := G)))
    (Foundations.shiftUpIter_ihom_iso A (Foundations.QZMod (G := G)) 1).symm
    (by
      -- `τ₁ ≫ shiftUpHom (D A) = (pre (normHom A)).app ℚ/ℤ ≫ ihomIndLeftIso`
      -- Both sides send `φ : D A` to the constant function `τ ↦ φ`: on the right
      -- `pre (normHom A)` precomposes with `ν = (x ↦ Σ_σ x σ)`, then
      -- `ihomIndLeftIso` restricts along `single τ`, and `ν ∘ single τ = id`.
      -- PORT (port-cup-l16-1, TechDebt.md §C16): the Foundations dual-clause square
      -- `ihomIndLeftIso_normHom_compat` replaces the source's elementwise `hcomm`.
      exact (Foundations.ihomIndLeftIso_normHom_compat A (Foundations.QZMod (G := G))).symm)
    (by
      -- `ihomIndLeftIso ≫ cokernel.π = (pre (kernel.ι (normHom A))).app ℚ/ℤ ≫ τ₃`
      -- This is exactly the reusable foundations lemma
      -- `shiftUpIter_ihom_iso_one_cokernel_comm` (blueprint foundations:dim-shift,
      -- dual clause), which identifies the cokernel projection of the dual
      -- complex with the dual of `kernel.ι (normHom A)` under `τ₃`.
      exact Foundations.shiftUpIter_ihom_iso_one_cokernel_comm A (Foundations.QZMod (G := G)))

/-- **δ-bridge short-complex iso for the dual factor, UP direction**
(`tn:duality-QZ`, blueprint "General i", ~L3535-3661). Mirror of
`dualShiftBridgeIso` for the *up*-shift step. The contravariant dual (into
`ℚ/ℤ`) of the shift-*up* short complex `0 → A → Ind_G(A) → A₁ → 0`
(`Foundations.shiftUpShortComplex A`) is identified term by term with the
shift-*down* short complex `0 → (D A)₋₁ → Ind_G(D A) → D A → 0` of the dual
module `D A = (Rep.ihom A).obj ℚ/ℤ` (`Foundations.shiftDownShortComplex (D A)`):

  * `τ₁ = (Foundations.shiftDownIter_ihom_iso A 1).inv` — identifying
    `(ihom (shiftUp A)).obj ℚ/ℤ` (= dualSC.X₁, note `shiftUpIter A 1 = shiftUp A`
    defeq) with `shiftDown (D A)` (= shiftDownSC.X₁, note
    `shiftDownIter (D A) 1 = shiftDown (D A)` defeq);
  * `τ₂ = (Foundations.ihomIndLeftIso A ℚ/ℤ).hom` — the Hom-out-of-induced
    self-duality `(ihom (ind A)).obj ℚ/ℤ ≅ ind ((ihom A).obj ℚ/ℤ)`
    (`foundations:ind-acyclic`(iii); dualSC.X₂ = `(ihom (ind A)).obj ℚ/ℤ`,
    shiftDownSC.X₂ = `ind (D A)`);
  * `τ₃ = 𝟙 (D A)` — both `X₃` are `(Rep.ihom A).obj ℚ/ℤ` (dualSC.X₃ =
    `(ihom (shiftUpSC A).X₁).obj ℚ/ℤ` with `(shiftUpSC A).X₁ = A`;
    shiftDownSC.X₃ = `D A = (ihom A).obj ℚ/ℤ`).

Since all three `τ` are isos, `ShortComplex.isoMk` packages the whole thing as an
iso of short complexes (so `IsIso` of the underlying morphism is automatic). -/
-- blueprint.tex tn:duality-QZ (General i, ~L3535-3661)
@[implicit_reducible]
noncomputable def dualShiftBridgeIsoUp {G : Type} [Group G] [Finite G]
    (A : Rep ℤ G) :
    dualSC (Foundations.shiftUpShortComplex A) (Foundations.QZMod (G := G))
      ≅ Foundations.shiftDownShortComplex
          ((Rep.ihom A).obj (Foundations.QZMod (G := G))) :=
  ShortComplex.isoMk (Foundations.shiftDownIter_ihom_iso A (Foundations.QZMod (G := G)) 1).symm
    (Foundations.ihomIndLeftIso A (Foundations.QZMod (G := G)))
    (Iso.refl _)
    (by
      -- `τ₁ ≫ kernel.ι (normHom (D A))`
      --   `= (pre (cokernel.π (shiftUpHom A))).app ℚ/ℤ ≫ ihomIndLeftIso`
      -- Reduce `isoMk`'s `comm₁₂` to the concrete kernel/pre square (all
      -- projections are definitional: `(shiftDownShortComplex (D A)).f =
      -- kernel.ι (normHom (D A))`, `(dualSC (shiftUpSC A) ℚ/ℤ).f =
      -- (pre (cokernel.π (shiftUpHom A))).app ℚ/ℤ`, `symm.hom = inv`).
      change (Foundations.shiftDownIter_ihom_iso A (Foundations.QZMod (G := G)) 1).inv
            ≫ kernel.ι (Foundations.normHom
                ((Rep.ihom A).obj (Foundations.QZMod (G := G))))
          = (MonoidalClosed.pre (cokernel.π (Foundations.shiftUpHom A))).app
                (Foundations.QZMod (G := G))
              ≫ (Foundations.ihomIndLeftIso A (Foundations.QZMod (G := G))).hom
      -- The `shiftDownMapIso (Iso.refl _)` factor is transparent on `kernel.ι`
      -- (its `.inv` is `kernel.map` along `indFunctor.mapIso refl = 𝟙`).
      have hrefl : (Foundations.shiftDownMapIso
              (Iso.refl ((Rep.ihom A).obj (Foundations.QZMod (G := G))))).inv
            ≫ kernel.ι (Foundations.normHom
                ((Rep.ihom A).obj (Foundations.QZMod (G := G))))
          = kernel.ι (Foundations.normHom
                ((Rep.ihom A).obj (Foundations.QZMod (G := G)))) := by
        rw [Foundations.shiftDownMapIso]
        simp only [kernel.mapIso_inv, Functor.mapIso_refl, Iso.refl_inv]
        exact (kernel.lift_ι _ _ _).trans (Category.comp_id _)
      -- `shiftDownIter_ihom_iso A 1` is defeq (the `p+1` branch, `p = 0`) to
      -- `shiftDownMapIso (Iso.refl _) ≪≫ shiftDownBaseIhomIso A`, so its `.inv`
      -- is defeq to the two-factor composite below; prove the reduced square
      -- (typed entirely in `shiftDown`-land) and transport by `exact`.
      have key : (Foundations.shiftDownBaseIhomIso A (Foundations.QZMod (G := G))).inv
            ≫ ((Foundations.shiftDownMapIso
                (Iso.refl ((Rep.ihom A).obj (Foundations.QZMod (G := G))))).inv
              ≫ kernel.ι (Foundations.normHom
                  ((Rep.ihom A).obj (Foundations.QZMod (G := G)))))
          = (MonoidalClosed.pre (cokernel.π (Foundations.shiftUpHom A))).app
                (Foundations.QZMod (G := G))
              ≫ (Foundations.ihomIndLeftIso A (Foundations.QZMod (G := G))).hom := by
        rw [hrefl, Foundations.shiftDownBaseIhomIso_kernelι_compat]
      exact key) -- proof: tate-nakayama-1-1-2-2-1-1-1-2-1
    (by
      -- `ihomIndLeftIso ≫ normHom (D A) = (pre (shiftUpHom A)).app ℚ/ℤ ≫ τ₃`.
      -- UP mirror of `dualShiftBridgeIso`'s comm₁₂: on `φ : (ihom (ind A)).obj ℚ/ℤ`,
      -- the left path restricts `φ` along the coordinate inclusions `single σ`
      -- (`ihomIndLeftIso`) then sums over `σ` (`normHom`), giving `∑_σ φ ∘ₗ single σ`;
      -- the right path precomposes with the constant-inclusion `shiftUpHom A`
      -- (`pre`). These agree because `∑_σ single σ a` is the constant function `τ ↦ a`.
      exact ihomIndLeftIso_hom_normHom A (Foundations.QZMod (G := G)))
      -- proof: tate-nakayama-1-1-2-2-1-1-1-2-2

/-- `τ₃` of the UP dual-bridge iso is the identity on `D A = (ihom A).obj ℚ/ℤ`
(both `X₃` objects are definitionally equal). -/
@[simp] lemma dualShiftBridgeIsoUp_hom_τ₃ {G : Type} [Group G] [Finite G]
    (A : Rep ℤ G) :
    (dualShiftBridgeIsoUp A).hom.τ₃
      = 𝟙 ((Rep.ihom A).obj (Foundations.QZMod (G := G))) := rfl

/-- `τ₁` of the UP dual-bridge iso is the inverse of the dual dimension-shift
identification `shiftDownIter_ihom_iso A 1`. -/
@[simp] lemma dualShiftBridgeIsoUp_hom_τ₁ {G : Type} [Group G] [Finite G]
    (A : Rep ℤ G) :
    (dualShiftBridgeIsoUp A).hom.τ₁
      = (Foundations.shiftDownIter_ihom_iso A (Foundations.QZMod (G := G)) 1).inv := rfl

end CFT.Cup
