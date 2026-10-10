/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.Theorem

public import CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.Periodicity

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Part 5: the tensored short exact sequences `(eq:tn-ses1 ⊗ A)`, `(eq:tn-ses2 ⊗ A)`

For a finite group `G` and a **`ℤ`-free** `G`-module `A : Rep ℤ G`, the tensor-form
Tate–Nakayama argument tensors the two splitting short exact sequences

* `eq:tn-ses1` : `0 → I_G → ℤ[G] → ℤ → 0`  (`TateCohomology.splittingSes1`), and
* `eq:tn-ses2` : `0 → C → C(γ) → I_G → 0`  (`TateCohomology.splittingSes2`)

with `A` on the right (`- ⊗ A`, i.e. right whiskering `_ ▷ A`).  Because `A` is
`ℤ`-free it is flat over `ℤ` (`Module.Flat.of_free`), so `Tor₁^ℤ(-, A) = 0` and
`- ⊗ A` is an **exact** functor on `Rep ℤ G`: it sends short exact sequences to
short exact sequences.

## Main declarations

* `TateCohomology.tnSes1Tensor A`, `tnSes2Tensor C c A : ShortComplex (Rep ℤ G)`
  — the `- ⊗ A` (right whiskering by `A`) of `splittingSes1` / `splittingSes2`;
  their `X₃` is `ℤ ⊗ A` (resp. `I_G ⊗ A`), with `ℤ ⊗ A ≅ A`.
  -- blueprint.tex tn:splitting-well-defined (`eq:tn-ses1 ⊗ A`, `eq:tn-ses2 ⊗ A`)
* `TateCohomology.tnSes1Tensor_shortExact`, `tnSes2Tensor_shortExact` —
  short-exactness, using flatness of `A` (`[Module.Free ℤ A.V]`, carried exactly).

## Reuse / faithfulness

Short-exactness is proved at the level of underlying `ℤ`-linear maps, where the
whiskering `f ▷ A` forgets to `LinearMap.rTensor A.V f.hom` (`Rep.hom_whiskerRight`,
`IntertwiningMap.toLinearMap_rTensor`), so exactness of `- ⊗ A` is the flatness
input `Module.Flat.rTensor_exact` (`Tor₁^ℤ(-,A) = 0`), injectivity is
`Module.Flat.rTensor_preserves_injective_linearMap`, and surjectivity is the
right-exactness `LinearMap.rTensor_surjective`.  The `Rep`-level exactness is then
recovered through the faithful exact forgetful functor via
`groupCohomology.rep_exact_of_range_eq_ker` / `TateCohomology.shortExact_function_exact`
(the same `Module ℤ`-diamond-avoiding route used throughout Part 5).  The
`[Module.Free ℤ A.V]` hypothesis is carried exactly, never weakened.  This is the
`Rep`-level analogue of the flatness / `Tor`-vanishing exactness used in
`CFT/Triviality/HomTensorTor.lean`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TateCohomology groupCohomology

namespace TateCohomology

-- Enumerations obtained from `[Finite _]` via the proof-irrelevant `Fintype.ofFinite` local
-- instance (Route-P idiom). The source carried a file-level `attribute [local instance]
-- Fintype.ofFinite`, which the port standard (rule 1) forbids; a named `local instance` is
-- `instanceReducible`, so the statements below stay defeq-interchangeable with the
-- `Fintype.ofFinite _` spelling (TechDebt.md §21; idiom of `CFT/TateNakayama/Theorem.lean`).
noncomputable local instance instFintypeOfFiniteTensorSes (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {G : Type} [Group G] [Finite G] [DecidableEq G]

/-! ## `- ⊗ A` preserves short-exactness for `ℤ`-free `A` -/

section Generic

universe u

variable {k H : Type u} [CommRing k] [Group H]

/-- **`- ⊗ A` is exact for a flat `A` (generic base ring `k`)**: right whiskering
by a flat `k[H]`-module `A` sends a short exact sequence in `Rep k H` to a short
exact sequence.  Proved through the faithful, exact forgetful functor
`forget₂ (Rep k H) (ModuleCat k)`: the underlying `ModuleCat k` short complex is
short exact (`forget₂` is exact) and `- ⊗ A.V` on `ModuleCat k` is exact for a
flat `A.V` (`Module.Flat.PreservesFiniteLimits`/left-adjoint colimit
preservation, `ShortComplex.ShortExact.map_of_exact`); we transport this along the
natural iso `(- ⊗ A) ⋙ forget₂ ≅ forget₂ ⋙ (- ⊗ A.V)` and reflect back.

Stated over an abstract `CommRing k` (with `k, H` in the same universe) exactly so
that `forget₂ (Rep k H) (ModuleCat k)` elaborates cleanly; instantiated at `k = ℤ`
below this sidesteps the concrete-`ℤ` `Module ℤ` diamond
(`AddCommGroup.toIntModule` vs `TensorProduct.instModule` / `hV2`). -/
-- blueprint.tex tn:splitting-well-defined (`- ⊗ A` exact, `Tor₁(-,A) = 0`)
theorem shortExact_map_tensorRight_generic (A : Rep k H) [Module.Free k A.V]
    {S : ShortComplex (Rep k H)} (hS : S.ShortExact) :
    (S.map (tensorRight A)).ShortExact := by
  -- `A` free ⇒ flat; derive it here over the *abstract* `k`, where no competing
  -- `AddCommGroup.toIntModule` instance exists to spoil `A.hV2`.
  have : Module.Flat k A.V := Module.Flat.of_free
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (forget₂ (Rep k H) (ModuleCat k))
  -- `(- ⊗ A) ⋙ forget₂ ≅ forget₂ ⋙ (- ⊗ A.V)` (tensor computed on modules).
  have e : tensorRight A ⋙ forget₂ (Rep k H) (ModuleCat k) ≅
      forget₂ (Rep k H) (ModuleCat k) ⋙ tensorRight (ModuleCat.of k A.V) :=
    NatIso.ofComponents (fun X => Iso.refl _) (by
      intro X Y f
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl)
  -- The underlying `ModuleCat k` short complex is short exact (`forget₂` exact),
  -- and `- ⊗ A.V` is exact for flat `A.V`.
  have : PreservesFiniteColimits (tensorRight (ModuleCat.of k A.V)) :=
    preservesFiniteColimits_of_natIso
      (BraidedCategory.tensorLeftIsoTensorRight (ModuleCat.of k A.V))
  have hSM : (S.map (forget₂ (Rep k H) (ModuleCat k))).ShortExact :=
    hS.map_of_exact (forget₂ (Rep k H) (ModuleCat k))
  have hT : ((S.map (forget₂ (Rep k H) (ModuleCat k))).map
      (tensorRight (ModuleCat.of k A.V))).ShortExact :=
    hSM.map_of_exact (tensorRight (ModuleCat.of k A.V))
  -- `(S.map (tensorRight A)).map forget₂ = S.map (tensorRight A ⋙ forget₂)` and
  -- `S.map (forget₂ ⋙ (- ⊗ A.V)) = (S.map forget₂).map (- ⊗ A.V)` definitionally;
  -- transport `hT` across `S.mapNatIso e`.
  exact ShortComplex.shortExact_of_iso (S.mapNatIso e).symm hT

/-- **`- ⊗ A` preserves short-exactness of a `k`-split sequence (generic base
ring `k`)**: if the underlying `ModuleCat k` quotient `X₃` of a short exact
`S : ShortComplex (Rep k H)` is projective, then the underlying `ModuleCat k`
sequence splits (`ShortExact.splittingOfProjective`), and a split short exact
sequence is preserved by *any* additive functor — in particular by `- ⊗ A.V` on
`ModuleCat k`, *without* any flatness/freeness hypothesis on `A`.  We map the
splitting through `- ⊗ A.V` and reflect back through the faithful exact
forgetful functor, exactly as in `shortExact_map_tensorRight_generic`.

Stated over an abstract `CommRing k` (with `k, H` in the same universe) so that
`forget₂ (Rep k H) (ModuleCat k)` elaborates cleanly; instantiated at `k = ℤ`
below this sidesteps the concrete-`ℤ` `Module ℤ` / `IntertwiningMap` diamond that
otherwise blocks the `forget₂`-naturality `rfl`. -/
-- blueprint.tex thm:finrec-explicit (S2): `- ⊗ A` of a `ℤ`-split sequence
theorem shortExact_map_tensorRight_of_projX₃_generic (A : Rep k H)
    {S : ShortComplex (Rep k H)} (hS : S.ShortExact) [Module.Free k S.X₃.V] :
    (S.map (tensorRight A)).ShortExact := by
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (forget₂ (Rep k H) (ModuleCat k))
  have e : tensorRight A ⋙ forget₂ (Rep k H) (ModuleCat k) ≅
      forget₂ (Rep k H) (ModuleCat k) ⋙ tensorRight (ModuleCat.of k A.V) :=
    NatIso.ofComponents (fun X => Iso.refl _) (by
      intro X Y f
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl)
  have hSE : (S.map (forget₂ (Rep k H) (ModuleCat k))).ShortExact :=
    hS.map_of_exact _
  -- `(S.map forget₂).X₃ = (forget₂).obj S.X₃` has `ℤ`-free (hence projective)
  -- carrier `S.X₃.V`, so the module sequence splits; map that splitting through
  -- the additive `- ⊗ A.V`.
  have : CategoryTheory.Projective (S.map (forget₂ (Rep k H) (ModuleCat k))).X₃ := by
    change CategoryTheory.Projective ((forget₂ (Rep k H) (ModuleCat k)).obj S.X₃)
    infer_instance
  have hT : ((S.map (forget₂ (Rep k H) (ModuleCat k))).map
      (tensorRight (ModuleCat.of k A.V))).ShortExact :=
    (hSE.splittingOfProjective.map (tensorRight (ModuleCat.of k A.V))).shortExact
  exact ShortComplex.shortExact_of_iso (S.mapNatIso e).symm hT

end Generic

omit [Finite G] [DecidableEq G] in
/-- **`- ⊗ A` preserves short-exactness of a sequence whose (module) quotient is
projective** (base ring `ℤ`): the `ℤ`-instantiation of
`shortExact_map_tensorRight_of_projX₃_generic`.  This needs *no* freeness of `A`
(useful for `A = ℚ/ℤ`, which is not `ℤ`-free), only projectivity of the underlying
quotient `X₃`. -/
-- blueprint.tex thm:finrec-explicit (S2): `- ⊗ A` of a `ℤ`-split sequence
theorem shortExact_map_tensorRight_of_projX₃ {S : ShortComplex (Rep ℤ G)}
    (hS : S.ShortExact) (A : Rep ℤ G) [Module.Free ℤ S.X₃.V] :
    (S.map (tensorRight A)).ShortExact := by
  -- As in `shortExact_map_tensorRight`, the ambient `[Module.Free ℤ S.X₃.V]` is
  -- synthesised with the `AddCommGroup.toIntModule` structure, whereas the
  -- generic helper wants the representation's own bundled module `S.X₃.hV2`.
  -- These `Module ℤ ↑S.X₃` structures are equal (`Subsingleton`), so transport.
  have : @Module.Free ℤ (↑S.X₃) _ S.X₃.hV1.toAddCommMonoid S.X₃.hV2 := inferInstance
    -- (over `S.X₃.hV2`, the default since Mathlib #44219)
  exact shortExact_map_tensorRight_of_projX₃_generic A hS

omit [Finite G] [DecidableEq G] in
-- blueprint.tex tn:splitting-well-defined (`- ⊗ A` exact, `Tor₁^ℤ(-,A) = 0`)
theorem shortExact_map_tensorRight {S : ShortComplex (Rep ℤ G)} (hS : S.ShortExact)
    (A : Rep ℤ G) [Module.Free ℤ A.V] : (S.map (tensorRight A)).ShortExact := by
  -- `A` is `ℤ`-free ⇒ flat, and the generic helper (abstract base ring) runs the
  -- exactness argument without tripping the concrete-`ℤ` `Module ℤ` diamond.  The
  -- one remaining friction is passing the freeness instance: at concrete `ℤ` the
  -- ambient `[Module.Free ℤ A.V]` is synthesised with the `AddCommGroup.toIntModule`
  -- structure on `↑A`, whereas the helper wants the representation module `A.hV2`.
  -- These two `Module ℤ ↑A` structures are equal (`ℤ`-module structures are unique,
  -- `Subsingleton`), so we transport the instance across that equality.
  have hfree : @Module.Free ℤ (↑A) _ A.hV1.toAddCommMonoid A.hV2 := inferInstance
    -- (over `A.hV2`, the default since Mathlib #44219)
  exact shortExact_map_tensorRight_generic A hS

/-! ## The tensored short exact sequences -/

variable (C : Rep ℤ G) (c : cocycles₂ C) (A : Rep ℤ G) [Module.Free ℤ A.V]

/-- **`eq:tn-ses1 ⊗ A`** `0 → I_G ⊗ A → ℤ[G] ⊗ A → ℤ ⊗ A → 0`, the right
whiskering `- ⊗ A` of the augmentation-ideal sequence `splittingSes1`.
(Here `ℤ ⊗ A ≅ A`.) -/
-- blueprint.tex tn:splitting-well-defined (`eq:tn-ses1 ⊗ A`)
@[implicit_reducible]
noncomputable def tnSes1Tensor : ShortComplex (Rep ℤ G) :=
  (splittingSes1 (G := G)).map (tensorRight A)

/-- **`eq:tn-ses2 ⊗ A`** `0 → C ⊗ A → C(γ) ⊗ A → I_G ⊗ A → 0`, the right
whiskering `- ⊗ A` of the splitting-module sequence `splittingSes2`. -/
-- blueprint.tex tn:splitting-well-defined (`eq:tn-ses2 ⊗ A`)
@[implicit_reducible]
noncomputable def tnSes2Tensor : ShortComplex (Rep ℤ G) :=
  (splittingSes2 C c).map (tensorRight A)

omit [Finite G] [DecidableEq G] in
/-- Short-exactness of `eq:tn-ses1 ⊗ A`: `- ⊗ A` is exact since `A` is `ℤ`-free
(flat), so it sends the short exact `splittingSes1` to a short exact sequence. -/
-- blueprint.tex tn:splitting-well-defined (`eq:tn-ses1 ⊗ A` short exact)
theorem tnSes1Tensor_shortExact : (tnSes1Tensor A).ShortExact :=
  shortExact_map_tensorRight (splittingSes1_shortExact (G := G)) A

omit [Finite G] in
/-- Short-exactness of `eq:tn-ses2 ⊗ A`: `- ⊗ A` is exact since `A` is `ℤ`-free
(flat), so it sends the short exact `splittingSes2` to a short exact sequence. -/
-- blueprint.tex tn:splitting-well-defined (`eq:tn-ses2 ⊗ A` short exact)
theorem tnSes2Tensor_shortExact : (tnSes2Tensor C c A).ShortExact :=
  shortExact_map_tensorRight (splittingSes2_shortExact C c) A

/-! ## The connecting maps of the tensored sequences are isomorphisms

(`tate-nakayama-4-3-1-3`.)  Since the middle terms `ℤ[G] ⊗ A` and `C(γ) ⊗ A` of
`eq:tn-ses1 ⊗ A`, `eq:tn-ses2 ⊗ A` are cohomologically trivial for a `ℤ`-free `A`
(`tate-nakayama-4-3-1-2`), their Tate cohomology vanishes in every degree, so the
Tate long exact sequence forces the connecting maps `TateCohomology.δ` to be isomorphisms in
every degree — exactly the dimension-shift argument used for the dual (`Hom(A,-)`)
form in `isIso_tateδ_homIhomSes1`/`isIso_tateδ_homIhomSes2`. -/

omit [DecidableEq G] [Module.Free ℤ A.V] in
/-- **First tensor dimension shift** — the Tate connecting map `TateCohomology.δ` of
`eq:tn-ses1 ⊗ A` (`0 → I_G ⊗ A → ℤ[G] ⊗ A → A → 0`) is an isomorphism in every
degree `n`, giving `Ĥⁿ(G, A) ≅ Ĥⁿ⁺¹(G, I_G ⊗ A)`.  The middle term
`ℤ[G] ⊗ A = leftRegular ⊗ A` is cohomologically trivial
(`cohomologicallyTrivial_leftRegular_tensor`, `tate-nakayama-4-3-1-2`), so both
its flanking Tate groups vanish and `δ₁` is mono and epi. -/
-- blueprint.tex tn:nakayama-tate-tensor (dimension shift on eq:tn-ses1 ⊗ A)
theorem isIso_tateδ_tnSes1Tensor
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (hSE : (tnSes1Tensor A).ShortExact)
    (hTate : groupCohomology.TateTrivial (tnSes1Tensor A).X₂)
    (n : ℤ) :
    IsIso (TateCohomology.δ hSE n) := by
  have hz1 : IsZero (tateCohomology (tnSes1Tensor A).X₂ n) :=
    isZero_tateCohomology_of_tateTrivial hTate n
  have hz2 : IsZero (tateCohomology (tnSes1Tensor A).X₂ (n + 1)) :=
    isZero_tateCohomology_of_tateTrivial hTate (n + 1)
  have hmono : Mono (TateCohomology.δ hSE n) :=
    (TateCohomology.exact₃ hSE n).mono_g (hz1.eq_of_src _ _)
  have hepi : Epi (TateCohomology.δ hSE n) :=
    (TateCohomology.exact₁ hSE n).epi_f (hz2.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

omit [Module.Free ℤ A.V] in
/-- **Second tensor dimension shift** — the Tate connecting map `TateCohomology.δ` of
`eq:tn-ses2 ⊗ A` (`0 → C ⊗ A → C(γ) ⊗ A → I_G ⊗ A → 0`) is an isomorphism in
every degree `n`, giving `Ĥⁿ⁺¹(G, I_G ⊗ A) ≅ Ĥⁿ⁺²(G, C ⊗ A)`.  The middle term
`C(γ) ⊗ A = SplittingModule C c ⊗ A` is cohomologically trivial under the
class-module hypotheses (`cohomologicallyTrivial_splittingModule_tensor`,
`tate-nakayama-4-3-1-2`), so both its flanking Tate groups vanish and `δ₂` is
mono and epi. -/
-- blueprint.tex tn:nakayama-tate-tensor (dimension shift on eq:tn-ses2 ⊗ A)
theorem isIso_tateδ_tnSes2Tensor
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (hSE : (tnSes2Tensor C c A).ShortExact)
    (hTate : groupCohomology.TateTrivial (tnSes2Tensor C c A).X₂)
    (n : ℤ) :
    IsIso (TateCohomology.δ hSE n) := by
  have hz1 : IsZero (tateCohomology (tnSes2Tensor C c A).X₂ n) :=
    isZero_tateCohomology_of_tateTrivial hTate n
  have hz2 : IsZero (tateCohomology (tnSes2Tensor C c A).X₂ (n + 1)) :=
    isZero_tateCohomology_of_tateTrivial hTate (n + 1)
  have hmono : Mono (TateCohomology.δ hSE n) :=
    (TateCohomology.exact₃ hSE n).mono_g (hz1.eq_of_src _ _)
  have hepi : Epi (TateCohomology.δ hSE n) :=
    (TateCohomology.exact₁ hSE n).epi_f (hz2.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-! ## The tensor form of the Tate–Nakayama isomorphism (assembly)

(`tate-nakayama-4-3-1-4`.)  The composite `δ² = δ₂ ∘ δ₁` of the connecting maps
of the two tensored short exact sequences is an isomorphism
`Ĥⁿ(G, A) ≅ Ĥⁿ⁺²(G, C ⊗ A)` (composite of the two isos
`isIso_tateδ_tnSes1Tensor`, `isIso_tateδ_tnSes2Tensor`).  Cup-product with the
fundamental class, `gammaCupTensor` (tn:nakayama-tate-tensor, blueprint.tex
~L3939), equals this composite pre-composed with the left unitor `ℤ ⊗ A ≅ A`
(`λ_ A`) and post-composed with the braiding `C ⊗ A ≅ A ⊗ C` (`β_ C A`) used in
its definition; hence it is an isomorphism. -/

/-! ### The `delta_left` compatibility for the untensored/tensored pair

These two lemmas are the mechanism (recorded in the task notes) that migrates
cup-with-a-`δ`-class INTO the connecting map of the *tensored* sequence.  Each is
exactly clause (iii) `delta_left` of `groupCohomology.tateCup_isTateCup` (`cup:tate`)
applied with the **untensored** splitting SES as `SA`, its `- ⊗ A` (right
whiskering) as `SC`, second cup slot `B = A`, and the **identity** pairings
`𝟙 (SA.Xᵢ ⊗ A)` on the outer terms (legal because `SC.Xᵢ = SA.Xᵢ ⊗ A`
definitionally).  So `TateCohomology.δ hSC` is the connecting map of the tensored sequence
(`δ₁`, resp. `δ₂`), `TateCohomology.δ hSA` is the untensored connecting map, and
`F SA.Xᵢ A (SA.Xᵢ ⊗ A) 𝟙` is the external product with `A`.  Like
`splitDeltaSq_cup_left_ses1/2` (`tn:cup-delta-gamma` (a)) these are direct term
applications of `delta_left` — no `sorry`. -/

omit [DecidableEq G] [Module.Free ℤ A.V] in
/-- **δ₁-compatibility for `eq:tn-ses1 ⊗ A`** (untensored/tensored `delta_left`).
Cup on the left with the identity pairing commutes with the connecting map of
`tnSes1Tensor`. -/
-- blueprint.tex tn:cup-delta-gamma (a) (δ₁ compatibility, untensored/tensored)
theorem tnSes1Tensor_cup_left (hSE : (tnSes1Tensor A).ShortExact) (p q : ℤ) :
    MonoidalCategory.tensorHom
        (TateCohomology.δ (splittingSes1_shortExact (G := G)) p)
        (𝟙 (tateCohomology A q)) ≫
        groupCohomology.tateCup (splittingSes1 (G := G)).X₁ A (tnSes1Tensor A).X₁
          (𝟙 ((splittingSes1 (G := G)).X₁ ⊗ A)) (p + 1) q =
      groupCohomology.tateCup (splittingSes1 (G := G)).X₃ A (tnSes1Tensor A).X₃
          (𝟙 ((splittingSes1 (G := G)).X₃ ⊗ A)) p q ≫
        TateCohomology.δ hSE (p + q) ≫
        eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]) :=
  groupCohomology.tateCup_isTateCup.delta_left
    (splittingSes1_shortExact (G := G))
    hSE
    A
    (𝟙 ((splittingSes1 (G := G)).X₂ ⊗ A))
    (𝟙 ((splittingSes1 (G := G)).X₁ ⊗ A))
    (𝟙 ((splittingSes1 (G := G)).X₃ ⊗ A))
    (by simp [tnSes1Tensor, MonoidalCategory.tensorHom_id]) -- BUMP: A.3, `simp` now closes
    (by simp [tnSes1Tensor, MonoidalCategory.tensorHom_id]) -- BUMP: A.3, `simp` now closes
    p q

omit [Module.Free ℤ A.V] in
/-- **δ₂-compatibility for `eq:tn-ses2 ⊗ A`** (untensored/tensored `delta_left`).
Cup on the left with the identity pairing commutes with the connecting map of
`tnSes2Tensor`. -/
-- blueprint.tex tn:cup-delta-gamma (a) (δ₂ compatibility, untensored/tensored)
theorem tnSes2Tensor_cup_left (hSE : (tnSes2Tensor C c A).ShortExact) (p q : ℤ) :
    MonoidalCategory.tensorHom
        (TateCohomology.δ (splittingSes2_shortExact C c) p)
        (𝟙 (tateCohomology A q)) ≫
        groupCohomology.tateCup (splittingSes2 C c).X₁ A (tnSes2Tensor C c A).X₁
          (𝟙 ((splittingSes2 C c).X₁ ⊗ A)) (p + 1) q =
      groupCohomology.tateCup (splittingSes2 C c).X₃ A (tnSes2Tensor C c A).X₃
          (𝟙 ((splittingSes2 C c).X₃ ⊗ A)) p q ≫
        TateCohomology.δ hSE (p + q) ≫
        eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]) :=
  groupCohomology.tateCup_isTateCup.delta_left
    (splittingSes2_shortExact C c)
    hSE
    A
    (𝟙 ((splittingSes2 C c).X₂ ⊗ A))
    (𝟙 ((splittingSes2 C c).X₁ ⊗ A))
    (𝟙 ((splittingSes2 C c).X₃ ⊗ A))
    (by simp [tnSes2Tensor, MonoidalCategory.tensorHom_id]) -- BUMP: A.3, `simp` now closes
    (by simp [tnSes2Tensor, MonoidalCategory.tensorHom_id]) -- BUMP: A.3, `simp` now closes
    p q

omit [DecidableEq G] in
/-- `tateCohomologyFunctor`'s action on a morphism commutes with a degree transport `eqToHom`
(extracted from `gammaCupTensor_eq_deltaSqTensor`). -/
private lemma tateCohomologyFunctor_map_eqToHom_apply {X Y : Rep ℤ G} (f : X ⟶ Y) {a b : ℤ}
    (e : a = b) (z : tateCohomology X a) :
    ((tateCohomologyFunctor b).map f).hom
        ((eqToHom (by rw [e]) : tateCohomology X a ⟶ tateCohomology X b).hom z)
      = (eqToHom (by rw [e]) : tateCohomology Y a ⟶ tateCohomology Y b).hom
          (((tateCohomologyFunctor a).map f).hom z) := by
  subst e; simp

omit [DecidableEq G] [Module.Free ℤ A.V] in
/-- The unit-slot cup `1̄ ∪ x` for the identity pairing on `ℤ ⊗ A` is the left unitor's image of
`x`, up to the degree transport `n = 0 + n` (`IsTateCup.functorial` along `λ_ A` and
`groupCohomology.tateCup_one_left`; extracted from `gammaCupTensor_eq_deltaSqTensor`). -/
private lemma tateCup_tateH0Class_one_left_apply (n : ℤ) (x : tateCohomology A n) :
    (groupCohomology.tateCup (Rep.trivial ℤ G ℤ) A (Rep.trivial ℤ G ℤ ⊗ A)
        (𝟙 (Rep.trivial ℤ G ℤ ⊗ A)) 0 n).hom
        (groupCohomology.tateH0Class (Rep.trivial ℤ G ℤ)
          (⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩) ⊗ₜ[ℤ] x)
      = ((tateCohomologyFunctor (0 + n)).map (λ_ A).inv).hom
          ((eqToHom (by rw [zero_add]) :
              tateCohomology A n ⟶ tateCohomology A (0 + n)).hom x) := by
  have hf := congr($(groupCohomology.tateCup_isTateCup.functorial (𝟙 (Rep.trivial ℤ G ℤ)) (𝟙 A)
      (λ_ A).hom (𝟙 (Rep.trivial ℤ G ℤ ⊗ A)) (λ_ A).hom (by simp) 0 n)
      (groupCohomology.tateH0Class (Rep.trivial ℤ G ℤ)
        (⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩) ⊗ₜ[ℤ] x))
  simp only [ModuleCat.comp_apply, CategoryTheory.Functor.map_id,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] at hf
  rw [groupCohomology.tateCup_one_left A n x] at hf
  rw [hf, ← ModuleCat.comp_apply, ← CategoryTheory.Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, ModuleCat.id_apply]
  rfl

omit [Module.Free ℤ A.V] in
/-- **`tn:cup-delta-gamma` (a) / `tn:nakayama-tate-tensor`, tensor form.**  Cup
with the fundamental class equals the iterated connecting map `δ² = δ₂ ∘ δ₁` of
the tensored sequences `eq:tn-ses1 ⊗ A`, `eq:tn-ses2 ⊗ A`, up to the left unitor
`ℤ ⊗ A ≅ A` (on the source) and the braiding `C ⊗ A ≅ A ⊗ C` (on the target)
built into `gammaCupTensor`.

This is the tensor-form analogue of `splitDeltaSq_eq_cup` (`tn:cup-delta-gamma`
(a)): it is `IsTateCup.delta_left` of `tateCup_isTateCup` (`cup:tate`) applied to
each of the two tensored short exact sequences with second slot `B = A`, together
with `splitDeltaSq_eq_cup`/`splittingModule_splits_gamma` to identify the pinned
left factor with `γ = [c]`.  Its proof is deferred to `tate-nakayama-4-3-1-4-1`. -/
-- blueprint.tex tn:cup-delta-gamma (a) / tn:nakayama-tate-tensor (~L3939)
-- Proof length (~95 lines). Necessary: it chains five independent identifications (`γ = δ²(1̄)`,
-- the two `delta_left` migrations onto the tensored sequences, the unit-slot cup, braiding
-- functoriality), each with its own degree transport `eqToHom`, since `1 + n`, `n + 1`, `2 + n`,
-- `n + 2` are not defeq in `ℤ`. Extracted: `tateCohomologyFunctor_map_eqToHom_apply` and
-- `tateCup_tateH0Class_one_left_apply`; the tags on `tnSes1Tensor`/`tnSes2Tensor` removed three
-- `default`-transparency `rfl` closers and all five `erw`. What remains is intrinsic
-- degree-transport bookkeeping (each identification lands in a different but propositionally
-- equal degree); no construction is wrong and no further general lemma recurs.
-- The strategy is direct (`IsTateCup.delta_left`), not circular.
theorem gammaCupTensor_eq_deltaSqTensor
    (hSE1 : (tnSes1Tensor A).ShortExact)
    (hSE2 : (tnSes2Tensor C c A).ShortExact)
    (n : ℤ) :
    gammaCupTensor C c A n =
      (tateCohomologyFunctor n).map (λ_ A).inv ≫
        TateCohomology.δ hSE1 n ≫
        TateCohomology.δ hSE2 (n + 1) ≫
        eqToHom (by congr 1; ring) ≫
        (tateCohomologyFunctor (n + 2)).map (β_ C A).hom := by
  apply ModuleCat.hom_ext
  ext x
  set se1 := hSE1 with hse1
  set se2 := hSE2 with hse2
  set Se1u := splittingSes1_shortExact (G := G) with hSe1u
  set Se2u := splittingSes2_shortExact C c with hSe2u
  set g0 := groupCohomology.tateH0Class (Rep.trivial ℤ G ℤ)
    (⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩) with hg0
  set base := ((tateCohomologyFunctor n).map (λ_ A).inv).hom x with hbase
  -- pull a degree transport out of the first cup slot
  have hcupdeg : ∀ {a b : ℤ} (e : a = b) (v : tateCohomology C a),
      (groupCohomology.tateCup C A (C ⊗ A) (𝟙 (C ⊗ A)) b n).hom
          ((eqToHom (by rw [e]) :
              tateCohomology C a ⟶ tateCohomology C b).hom v ⊗ₜ[ℤ] x)
        = (eqToHom (by rw [e]) :
              tateCohomology (tnSes2Tensor C c A).X₁ (a + n) ⟶
                tateCohomology (tnSes2Tensor C c A).X₁ (b + n)).hom
            ((groupCohomology.tateCup C A (C ⊗ A) (𝟙 (C ⊗ A)) a n).hom (v ⊗ₜ[ℤ] x)) := by
    intro a b e v; subst e; simp
  -- base identity `γ = δ²(1̄)` (G-level), in `.hom` form
  have hgamma : tateClassOfCocycle C c
      = (eqToHom (by congr 1) :
          tateCohomology C (1 + 1) ⟶ tateCohomology C 2).hom
          ((TateCohomology.δ Se2u 1).hom ((TateCohomology.δ Se1u 0).hom g0)) := by
    rw [← deltaSq_one_eq_class C c]; simp only [ModuleCat.comp_apply]; rfl
  -- δ₂-migration onto the tensored sequence
  have h2 : (groupCohomology.tateCup C A (C ⊗ A) (𝟙 (C ⊗ A)) (1 + 1) n).hom
        ((TateCohomology.δ Se2u 1).hom ((TateCohomology.δ Se1u 0).hom g0) ⊗ₜ[ℤ] x)
      = (eqToHom (by congr 1; ring) :
          tateCohomology (tnSes2Tensor C c A).X₁ ((1 + n) + 1) ⟶
            tateCohomology (tnSes2Tensor C c A).X₁ ((1 + 1) + n)).hom
          ((TateCohomology.δ se2 (1 + n)).hom
            ((groupCohomology.tateCup (splitAugIdeal (G := G)) A (splitAugIdeal (G := G) ⊗ A)
                (𝟙 (splitAugIdeal (G := G) ⊗ A)) 1 n).hom
              ((TateCohomology.δ Se1u 0).hom g0 ⊗ₜ[ℤ] x))) := by
    have hh := congr($(tnSes2Tensor_cup_left C c A hSE2 1 n)
      (((TateCohomology.δ Se1u 0).hom g0) ⊗ₜ[ℤ] x))
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.id_apply] at hh
    exact hh
  -- δ₁-migration onto the tensored sequence
  have h1 : (groupCohomology.tateCup (splitAugIdeal (G := G)) A (splitAugIdeal (G := G) ⊗ A)
          (𝟙 (splitAugIdeal (G := G) ⊗ A)) 1 n).hom
        ((TateCohomology.δ Se1u 0).hom g0 ⊗ₜ[ℤ] x)
      = (eqToHom (by congr 1; ring) :
          tateCohomology (tnSes1Tensor A).X₁ ((0 + n) + 1) ⟶
            tateCohomology (tnSes1Tensor A).X₁ (1 + n)).hom
          ((TateCohomology.δ se1 (0 + n)).hom
            ((groupCohomology.tateCup (Rep.trivial ℤ G ℤ) A (Rep.trivial ℤ G ℤ ⊗ A)
                (𝟙 (Rep.trivial ℤ G ℤ ⊗ A)) 0 n).hom (g0 ⊗ₜ[ℤ] x))) := by
    have hh := congr($(tnSes1Tensor_cup_left A hSE1 0 n) (g0 ⊗ₜ[ℤ] x))
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.id_apply] at hh
    exact hh
  -- base external product = left unitor (unit-slot cup)
  have h0 : (groupCohomology.tateCup (Rep.trivial ℤ G ℤ) A (Rep.trivial ℤ G ℤ ⊗ A)
        (𝟙 (Rep.trivial ℤ G ℤ ⊗ A)) 0 n).hom (g0 ⊗ₜ[ℤ] x)
      = ((tateCohomologyFunctor (0 + n)).map (λ_ A).inv).hom
          ((eqToHom (by rw [zero_add]) :
              tateCohomology A n ⟶ tateCohomology A (0 + n)).hom x) := by
    rw [hg0]
    exact tateCup_tateH0Class_one_left_apply A n x
  -- braiding functoriality on the pinned-γ cup
  have hB := congr($(groupCohomology.tateCup_isTateCup.functorial (𝟙 C) (𝟙 A) (β_ C A).hom
      (𝟙 (C ⊗ A)) (β_ C A).hom (by simp) 2 n) (tateClassOfCocycle C c ⊗ₜ[ℤ] x))
  simp only [ModuleCat.comp_apply, CategoryTheory.Functor.map_id,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] at hB
  -- collapse `toSpanSingleton γ (1) = γ`
  have hg1 : (ConcreteCategory.hom (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ
        (↑(tateCohomology C 2)) (tateClassOfCocycle C c)))) 1
      = tateClassOfCocycle C c := by
    change (LinearMap.toSpanSingleton ℤ _ (tateClassOfCocycle C c)) 1 = _
    rw [LinearMap.toSpanSingleton_apply]; module
  -- the identity-pairing cup with γ equals `δ₂(δ₁(base))` (up to degree transport)
  have hcup : (groupCohomology.tateCup C A (C ⊗ A) (𝟙 (C ⊗ A)) 2 n).hom
      (tateClassOfCocycle C c ⊗ₜ[ℤ] x)
      = (eqToHom (by congr 1; ring) :
          tateCohomology (tnSes2Tensor C c A).X₁ ((n + 1) + 1) ⟶
            tateCohomology (tnSes2Tensor C c A).X₁ (2 + n)).hom
          ((TateCohomology.δ se2 (n + 1)).hom ((TateCohomology.δ se1 n).hom base)) := by
    rw [hgamma]
    rw [hcupdeg (show (1 + 1 : ℤ) = 2 by ring)
      ((TateCohomology.δ Se2u 1).hom ((TateCohomology.δ Se1u 0).hom g0))]
    rw [h2, h1, h0]
    rw [tateCohomologyFunctor_map_eqToHom_apply (λ_ A).inv (show (n : ℤ) = 0 + n by ring) x]
    rw [tateδ_push se1 (show (n : ℤ) = 0 + n by ring) base]
    simp only [eqToHom_hom_eqToHom]
    rw [tateδ_push se2 (show (n : ℤ) + 1 = 1 + n by ring) ((TateCohomology.δ se1 n).hom base)]
    simp only [eqToHom_hom_eqToHom]
  -- assemble: unfold `gammaCupTensor`, rewrite the cup, and merge the degree transports.
  simp only [gammaCupTensor, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply]
  rw [hg1, hB, hcup]
  rw [tateCohomologyFunctor_map_eqToHom_apply (β_ C A).hom (show ((n + 1) + 1 : ℤ) = 2 + n by ring)]
  rw [eqToHom_hom_eqToHom]
  rw [tateCohomologyFunctor_map_eqToHom_apply (β_ C A).hom (show ((n + 1) + 1 : ℤ) = n + 2 by ring)]

omit [DecidableEq G] in
/-- **Tate–Nakayama theorem, tensor form** (`tn:nakayama-tate-tensor`,
blueprint.tex ~L3939).  For a finite group `G`, a class module `C` with
fundamental class `γ = [c] ∈ Ĥ²(G, C)`, a `ℤ`-free `G`-module `A`, and every
`n ∈ ℤ`, cup-product with `γ` is an isomorphism
`γ ∪ : Ĥⁿ(G, A) ≅ Ĥⁿ⁺²(G, A ⊗ C)`.

Assembled from `gammaCupTensor_eq_deltaSqTensor` (which identifies
`gammaCupTensor` with `δ² = δ₂ ∘ δ₁` up to unitor/braiding) and the two
connecting-map isomorphisms `isIso_tateδ_tnSes1Tensor` /
`isIso_tateδ_tnSes2Tensor` (`tate-nakayama-4-3-1-3`): the unitor, braiding and
degree-normalising `eqToHom` are isomorphisms, so the whole composite is.  The
`[Module.Free ℤ A.V]` hypothesis is load-bearing (exactness of `- ⊗ A`), carried
exactly. -/
-- blueprint.tex tn:nakayama-tate-tensor (~L3939)
theorem gammaCupTensor_isIso
    (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (n : ℤ) :
    IsIso (gammaCupTensor C c A n) := by
  classical
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : IsTopologicalGroup G := inferInstance
  -- The two tensored splitting sequences are short exact (`A` ℤ-free ⇒ flat), and
  -- their middle terms `ℤ[G] ⊗ A`, `C(γ) ⊗ A` are cohomologically trivial.
  have hSE1 := tnSes1Tensor_shortExact A
  have hSE2 := tnSes2Tensor_shortExact C c A
  have hT1 : groupCohomology.TateTrivial (tnSes1Tensor A).X₂ :=
    groupCohomology.tateTrivial_of_cohomologicallyTrivial _
      (cohomologicallyTrivial_leftRegular_tensor A)
  have hT2 : groupCohomology.TateTrivial (tnSes2Tensor C c A).X₂ :=
    groupCohomology.tateTrivial_of_cohomologicallyTrivial _
      (cohomologicallyTrivial_splittingModule_tensor C c A hC hγ)
  have h2 := isIso_tateδ_tnSes1Tensor A hSE1 hT1 n
  have h3 := isIso_tateδ_tnSes2Tensor C c A hSE2 hT2 (n + 1)
  have h5 : IsIso ((tateCohomologyFunctor (n + 2)).map (β_ C A).hom) :=
    inferInstance
  have h1 : IsIso ((tateCohomologyFunctor n).map (λ_ A).inv) :=
    inferInstance
  have h4 : IsIso (eqToHom (show tateCohomology (C ⊗ A) ((n + 1) + 1)
      = tateCohomology (C ⊗ A) (n + 2) by congr 1; ring)) := inferInstance
  rw [gammaCupTensor_eq_deltaSqTensor C c A hSE1 hSE2 n]
  exact IsIso.comp_isIso' h1
    (IsIso.comp_isIso' h2
      (IsIso.comp_isIso' h3
        (IsIso.comp_isIso' h4 h5)))

omit [DecidableEq G] in
/-- **Tate–Nakayama theorem, tensor form** (`tn:nakayama-tate`, last display, and
`tn:nakayama-tate-tensor`).  For a finite group `G`, a class module `C` with
fundamental class `γ = [c] ∈ Ĥ²(G, C)`, a **`ℤ`-free** `G`-module `A`, and every
`n ∈ ℤ`, cup-product with `γ` is an isomorphism
`γ ∪ : Ĥⁿ(G, A) ≅ Ĥⁿ⁺²(G, A ⊗ C)`.

The `ℤ`-freeness hypothesis `[Module.Free ℤ A]` is load-bearing: it makes
`- ⊗ A` exact (`Tor¹_ℤ(A, -) = 0`), so `C(γ) ⊗ A` and `ℤ[G] ⊗ A` are
cohomologically trivial (`triviality:hom-tensor`, `foundations:ind-acyclic`) and
the dimension shift of the blueprint proof applies.

Scaffolded in `CFT/TateNakayama/Theorem.lean` (tate-nakayama-9); the proof body
is assembled here (tate-nakayama-9-2) because `nakayamaTensorMap` is
definitionally `gammaCupTensor` (`nakayamaTensorMap_eq_gammaCupTensor`) whose
`IsIso` proof `gammaCupTensor_isIso` lives in this downstream module. -/
-- blueprint.tex tn:nakayama-tate (tensor form) / tn:nakayama-tate-tensor
theorem tn_nakayama_tate_tensor (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (n : ℤ) :
    IsIso (nakayamaTensorMap C c A n) := by
  rw [nakayamaTensorMap_eq_gammaCupTensor C c A n]
  exact gammaCupTensor_isIso C c A hC hγ n

end TateCohomology
