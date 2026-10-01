/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.HomologyDoubleCoset
import CFT.ProfiniteCohomology.HomologyMackeySidesDelta
import CFT.Foundations.HomologyDimensionShiftRes

/-!
# δ-naturality squares for the coefficient-preserving homology Mackey identity

δ-NATURALITY step (task `…-honest-ses-2-4`) of the corrected, coefficient-preserving
homology Mackey/double-coset identity — the homology dual of the cohomology
δ-naturality squares `CFT.Foundations.corRes_shiftUpIter_δ_naturality` (LHS) and
`CFT.Foundations.dcTerm_shiftUpIter_δ_naturality` (RHS).

Both squares are against the **restricted** whole-group source dimension shift
`CFT.Foundations.shiftDownIter_δ_res` (`HomologyDimensionShiftRes.lean`), the
homology dual of the restricted cohomology shift `shiftUpIter_δ A H` that the
cohomology Mackey template `res_cor_eq_sum_dcTerm` consumes.  The homology `δ`
lowers degree, so it is **mono** at the base degree (`shiftDownIter_δ_res_mono`),
and the assembly `…-2-5` closes by `cancel_mono` — the exact dual of the
cohomology `cancel_epi`.

## Main declarations

* `corResHomology_shiftDown_δ_res_naturality` — single-step LHS square.
* `corResHomology_shiftDownIter_δ_res_naturality` — iterated LHS square.

-- blueprint.tex foundations:cor-res (Cor. 1.21); foundations:double-coset (Prop.);
-- profinite-cohom:functor-limit (b)
-/

open CategoryTheory Rep CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- The LHS of the homology double-coset formula as a single named morphism
`corResHomology A U H n = corHomology A H n ≫ resHomology A U n : Hₙ(H,A|_H) → Hₙ(U,A|_U)`.
Packaged as a `def` (opaque codomain) so its δ-naturality composes with the
iterated restricted shift `shiftDownIter_δ_res` without the abbrev-unfolding
friction that unfolding `corHomology`/`resHomology` next to the shift would trigger
(the packaging `CFT.Foundations.corRes` uses on the cohomology side). -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — the LHS `cor ≫ res` on homology
noncomputable def corResHomology (A : Rep.{u} k G) (U H : Subgroup G) (n : ℕ) :
    groupHomology (Rep.res H.subtype A) n ⟶ groupHomology (Rep.res U.subtype A) n :=
  corHomology A H n ≫ resHomology A U n

/-- Unfolding lemma for `corResHomology` (the API consumers rewrite with, instead of
unfolding the definition). -/
theorem corResHomology_eq (A : Rep.{u} k G) (U H : Subgroup G) (n : ℕ) :
    corResHomology A U H n = corHomology A H n ≫ resHomology A U n :=
  rfl

/-! ## Single-step δ-naturality of `corHomology ≫ resHomology` (LHS) -/

/-- **`corHomology` intertwines the restricted source `δ` (over `H`) with the
whole-group `δ` (over `G`).**  Instance of `groupHomology_map_δ_naturality` for
`f = H.subtype`, `S =` the shiftDown SES restricted to `H`, `S' =` the whole-group
shiftDown SES, all coefficient morphisms `𝟙` (restriction is coefficient-preserving).
-- blueprint.tex foundations:cor-res (Cor. 1.21) — homology dual of `cor_δ` -/
theorem corHomology_shiftDown_δ_naturality (A : Rep.{u} k G) (H : Subgroup G) (n : ℕ) :
    groupHomology.δ (shiftDownShortComplex_res_shortExact A H) (n + 1) n rfl
        ≫ corHomology (shiftDown A) H n
      = corHomology A H (n + 1)
        ≫ groupHomology.δ (shiftDownShortComplex_shortExact A) (n + 1) n rfl :=
  groupHomology_map_δ_naturality H.subtype
    (shiftDownShortComplex_res_shortExact A H) (shiftDownShortComplex_shortExact A)
    (𝟙 _) (𝟙 _) (𝟙 _)
    (by aesop_cat) (by aesop_cat) (n + 1) n rfl

/-- **`resHomology` intertwines the whole-group `δ` (over `G`) with the restricted
target `δ` (over `U`).**  This is exactly `homologyRes_δ_naturality` for the
whole-group shiftDown SES and its restriction to `U`.
-- blueprint.tex foundations:cor-res (Cor. 1.21) — homology dual of `res_comm_δ` -/
theorem resHomology_shiftDown_δ_naturality (A : Rep.{u} k G) (U : Subgroup G) (n : ℕ) :
    groupHomology.δ (shiftDownShortComplex_shortExact A) (n + 1) n rfl
        ≫ resHomology (shiftDown A) U n
      = resHomology A U (n + 1)
        ≫ groupHomology.δ (shiftDownShortComplex_res_shortExact A U) (n + 1) n rfl := by
  have : Fintype U := Fintype.ofFinite _
  exact homologyRes_δ_naturality U (shiftDownShortComplex_shortExact A)
    (shiftDownShortComplex_res_shortExact A U) (n + 1) n rfl

/-- **Single-step δ-naturality of `corHomology ≫ resHomology`** (LHS of the homology
double-coset formula).  The composite `corHomology A H ≫ resHomology A U :
Hₙ(H, A|_H) → Hₙ(U, A|_U)` commutes with the single-step restricted source `δ`, at
`H` on the source and `U` on the target.  Homology dual of
`CFT.Foundations.corRes_shiftUp_δ_naturality`; obtained by composing the
`corHomology`-`δ` square (`corHomology_shiftDown_δ_naturality`) with the
`resHomology`-`δ` square (`resHomology_shiftDown_δ_naturality`).  Orientation is
dual to cohomology: the (degree-lowering) source `δ` is *post-composed*.
-- blueprint.tex foundations:cor-res (Cor. 1.21) — δ ∘ (cor∘res) single step -/
theorem corResHomology_shiftDown_δ_res_naturality (A : Rep.{u} k G) (U H : Subgroup G)
    (n : ℕ) :
    (corHomology A H (n + 1) ≫ resHomology A U (n + 1))
        ≫ groupHomology.δ (shiftDownShortComplex_res_shortExact A U) (n + 1) n rfl
      = groupHomology.δ (shiftDownShortComplex_res_shortExact A H) (n + 1) n rfl
        ≫ (corHomology (shiftDown A) H n ≫ resHomology (shiftDown A) U n) := by
  -- Term-mode reassociation chain (mirrors the cohomology `corRes_shiftUp_δ_naturality`),
  -- to tolerate the `ShortComplex.X₁` vs `shiftDown A` defeq that trips up `rw`.
  have hcor := corHomology_shiftDown_δ_naturality A H n
  have hres := resHomology_shiftDown_δ_naturality A U n
  exact
    (Category.assoc (corHomology A H (n + 1)) (resHomology A U (n + 1))
        (groupHomology.δ (shiftDownShortComplex_res_shortExact A U) (n + 1) n rfl)).trans
      ((congrArg (corHomology A H (n + 1) ≫ ·) hres.symm).trans
        ((Category.assoc (corHomology A H (n + 1))
            (groupHomology.δ (shiftDownShortComplex_shortExact A) (n + 1) n rfl)
            (resHomology (shiftDown A) U n)).symm.trans
          ((congrArg (· ≫ resHomology (shiftDown A) U n) hcor.symm).trans
            (Category.assoc
              (groupHomology.δ (shiftDownShortComplex_res_shortExact A H) (n + 1) n rfl)
              (corHomology (shiftDown A) H n) (resHomology (shiftDown A) U n)))))

/-- **Iterated δ-naturality of `corHomology ≫ resHomology`** (LHS of the homology
double-coset formula).  `corResHomology(A)_{n+p} ≫ δ^p_U = δ^p_H ≫
corResHomology(A₋ₚ)_n`, by induction on `p` from the single-step square
`corResHomology_shiftDown_δ_res_naturality`, dualising
`CFT.Foundations.corRes_shiftUpIter_δ_naturality`.  This is the commuting square
that propagates the base-degree homology Mackey identity to all degrees.
-- blueprint.tex foundations:cor-res (Cor. 1.21) — δ^p ∘ (cor∘res) = (cor∘res) ∘ δ^p -/
-- Proof length (~40 lines). Necessary: induction on `p` with an explicit degree-`eqToHom`
-- commutation `hcomm` and a single-step square; the term-mode tail is forced by the
-- `ShortComplex.X₃` vs `shiftDownIter` presentation of the trailing `δ`. No general lemma to
-- extract beyond the two sibling iterates (LHS/RHS), which differ in the single-step input.
-- Strategy: the cohomology `…_shiftUpIter_δ_naturality` induction, dualised; not circular.
theorem corResHomology_shiftDownIter_δ_res_naturality (A : Rep.{u} k G) (U H : Subgroup G)
    (n p : ℕ) :
    corResHomology A U H (n + p) ≫ shiftDownIter_δ_res A U n p
      = shiftDownIter_δ_res A H n p ≫ corResHomology (shiftDownIter A p) U H n := by
  -- Commuting a degree-`eqToHom` past `corResHomology` (source `H`, target `U`);
  -- stated in the `(Rep.resFunctor _).obj` form used by `shiftDownIter_δ_res`.
  have hcomm : ∀ (m m' : ℕ) (_ : m = m'),
      corResHomology A U H m
          ≫ (eqToHom (by subst ‹m = m'›; rfl) :
              groupHomology ((Rep.resFunctor U.subtype).obj A) m
                ⟶ groupHomology ((Rep.resFunctor U.subtype).obj A) m')
        = (eqToHom (by subst ‹m = m'›; rfl) :
              groupHomology ((Rep.resFunctor H.subtype).obj A) m
                ⟶ groupHomology ((Rep.resFunctor H.subtype).obj A) m')
            ≫ corResHomology A U H m' := by
    intro m m' hm; subst hm; simp
  induction p generalizing n with
  | zero =>
    rw [shiftDownIter_δ_res, shiftDownIter_δ_res]
    -- Declared seam: the base case identifies `shiftDownIter A 0` with `A` (see the annotation).
    set_option backward.isDefEq.respectTransparency false in
    exact hcomm (n + 0) n (by omega)
  | succ p ih =>
    -- Single-step square at `A₋ₚ = shiftDownIter A p`, degree `n`.
    have step :
        corResHomology (shiftDownIter A p) U H (n + 1)
            ≫ groupHomology.δ
                (shiftDownShortComplex_res_shortExact (shiftDownIter A p) U) (n + 1) n rfl
          = groupHomology.δ
                (shiftDownShortComplex_res_shortExact (shiftDownIter A p) H) (n + 1) n rfl
            ≫ corResHomology (shiftDownIter A (p + 1)) U H n := by
      rw [corResHomology_eq, corResHomology_eq]
      exact corResHomology_shiftDown_δ_res_naturality (shiftDownIter A p) U H n
    rw [shiftDownIter_δ_res, shiftDownIter_δ_res]
    simp only [Category.assoc]
    -- BUMP (A.1): the trailing `δ` lives on the `shiftDownShortComplex_res` `X₃` presentation
    -- of `(resFunctor _).obj (shiftDownIter A p)`, so `rw [reassoc_of% (ih (n + 1))]` cannot
    -- match the motive; assemble the remaining steps as a term (default transparency).
    rw [reassoc_of% (hcomm (n + (p + 1)) ((n + 1) + p) (by omega))]
    refine congrArg (fun t => _ ≫ t) ?_
    exact ((reassoc_of% (ih (n + 1)))
        (groupHomology.δ (shiftDownShortComplex_res_shortExact (shiftDownIter A p) U)
          (n + 1) n rfl)).trans
      ((congrArg (fun t => shiftDownIter_δ_res A H (n + 1) p ≫ t) step).trans
        (Category.assoc _ _ _).symm)

/-! ## δ-naturality of the homology double-coset term `dcTermHomology` (RHS) -/

omit [Finite G] in
/-- **Naturality of the homology conjugation coefficient morphism `conjCoeffHomology`
in the module.**  A morphism `ψ : A ⟶ B` of `G`-modules commutes with the
coefficient maps `conjCoeffHomology` (whose underlying map is `ρ σ`), because `ψ` is
`G`-equivariant (`hom_comm_apply ψ σ`).  Homology dual of
`CFT.Foundations.conjCoeff_naturality`; supplies the `hf`/`hg` squares fed to
`groupHomology_map_δ_naturality` for the conjugation factor of `dcTermHomology`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — naturality of conjCoeffHomology in A
theorem conjCoeffHomology_naturality {A B : Rep.{u} k G} (ψ : A ⟶ B) (K : Subgroup G)
    (σ : G) :
    (Rep.resFunctor K.subtype).map ψ ≫ conjCoeffHomology B K σ
      = conjCoeffHomology A K σ
        ≫ (Rep.resFunctor (conjHomForward K σ)).map
            ((Rep.resFunctor (conjSubgroup K σ).subtype).map ψ) := by
  ext x
  rw [Rep.hom_comp_toLinearMap, Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
    LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.toLinearMap_apply, conjCoeffHomology_hom_apply,
    Rep.resMap_hom_toLinearMap, Rep.resMap_hom_toLinearMap,
    Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.toLinearMap_apply, conjCoeffHomology_hom_apply,
    Rep.resMap_hom_apply]
  exact (Rep.hom_comm_apply ψ σ x).symm

/-- **δ-transport across an equality of subgroups (homology).**  For an equality
`K = K'` of subgroups, the (degree-lowering) restricted homology connecting map
commutes with the `eqToHom` subgroup relabels on source and target.  Homology dual
of `CFT.Foundations.shiftUp_δ_eqToHom_subgroup`; threads the
`eqToHom (conjSubgroup_Ksub …)` factor of `dcTermHomology` through the δ-square. -/
-- blueprint.tex foundations:double-coset — δ-transport across `conjSubgroup Kσ σ = Lσ`
theorem shiftDown_δ_eqToHom_subgroup (B : Rep.{u} k G) {K K' : Subgroup G} (h : K = K')
    (n : ℕ) :
    (eqToHom (show groupHomology (Rep.res K.subtype B) (n + 1)
            = groupHomology (Rep.res K'.subtype B) (n + 1) by rw [h]))
        ≫ groupHomology.δ (shiftDownShortComplex_res_shortExact B K') (n + 1) n rfl
      = groupHomology.δ (shiftDownShortComplex_res_shortExact B K) (n + 1) n rfl
        ≫ (eqToHom (show groupHomology (Rep.res K.subtype (shiftDown B)) n
            = groupHomology (Rep.res K'.subtype (shiftDown B)) n by rw [h])) := by
  subst h
  simp only [eqToHom_refl, Category.id_comp]
  exact (Category.comp_id _).symm

/-- **Single-step δ-naturality of the homology double-coset term `dcTermHomology`**
(RHS, per-`σ` square).  The double-coset summand
`dcTermHomology U H A σ : Hₙ(H, A|_H) → Hₙ(U, A|_U)` (homology dual of
`CFT.Foundations.dcTerm`, `HomologyDoubleCoset.lean`) commutes with the single-step
restricted source `δ`, at `H` on the source and `U` on the target:
`dcTermHomology(A)_{n+1} ≫ δ_U = δ_H ≫ dcTermHomology(shiftDown A)_n`.

Homology dual of `CFT.Foundations.dcTerm_shiftUp_δ_naturality`; obtained by tiling
the per-factor δ-commutations of the four sub-morphisms of `dcTermHomology`
(`HomologyDoubleCoset.lean:152`):
(1) the homology `res`-transfer `homologyRes … ((Ksub …).subgroupOf H)` (ambient
`↥H`) — `homologyRes_δ_naturality` — followed by the `subgroupOfEquivOfLe` relabel
map — `groupHomology_map_δ_naturality`; (2) the conjugation `conjHomology`
(`groupHomology.map (conjHomForward) (conjCoeffHomology)`) with the
`conjSubgroup_Ksub` `eqToHom` relabel — `groupHomology_map_δ_naturality`; and
(3) the functorial map along `Lσ ↪ U` — `groupHomology_map_δ_naturality`.  The
orientation is dual to cohomology: the (degree-lowering) source `δ` is
*post-composed*.

Tiled from the five per-factor δ-squares (`S1`…`S5` below) in the dual
(post-composed δ) orientation. -/
-- blueprint.tex foundations:double-coset (Prop.) — homology dual of
-- `CFT.Foundations.dcTerm_shiftUp_δ_naturality`; δ ∘ dcTermHomology single step
-- Proof length (~90 lines). Necessary: `dcTermHomology` is a composite of five factors and
-- each needs its own δ-square (`S1`…`S5`, instances of `homologyRes_δ_naturality`,
-- `groupHomology_map_δ_naturality`, `shiftDown_δ_eqToHom_subgroup`); most of the length is
-- the explicit statements of those squares, which the tiling needs because the intermediate
-- objects come in both `ShortComplex.X₁/X₃` and `Rep.res` spellings. Extraction: the generic
-- tiling helper was replaced by `reassoc_of%` and the coefficient `eqToHom` proofs shortened;
-- a per-factor lemma would restate the same squares with the same arguments (no saving).
-- Strategy: the same tiling as the cohomology `dcTerm_shiftUp_δ_naturality`; not circular.
theorem dcTermHomology_shiftDown_δ_res_naturality (U H : Subgroup G) (A : Rep.{u} k G)
    (σ : G) (n : ℕ) :
    dcTermHomology U H A σ (n + 1)
        ≫ groupHomology.δ (shiftDownShortComplex_res_shortExact A U) (n + 1) n rfl
      = groupHomology.δ (shiftDownShortComplex_res_shortExact A H) (n + 1) n rfl
        ≫ dcTermHomology U H (shiftDown A) σ n := by
  classical
  have : Fintype ↥H := Fintype.ofFinite _
  have : Fintype ↥((Ksub U H σ).subgroupOf H) := Fintype.ofFinite _
  -- abbreviations for the subgroups / group homs of the four factors
  set K' : Subgroup ↥H := (Ksub U H σ).subgroupOf H with hK'
  -- the coefficient morphisms of the `groupHomology.map` factors `m2`, `m4`
  -- (`eqToHom`s identifying the doubly-restricted module with the once-restricted
  -- module along the composite subgroup inclusion — by proof irrelevance these are
  -- exactly the coefficients in the definition of `dcTermHomology`)
  let coeff2 : ∀ B : Rep.{u} k G,
      Rep.res K'.subtype (Rep.res H.subtype B) ⟶
        Rep.res (Subgroup.subgroupOfEquivOfLe (Ksub_le_V U H σ)).toMonoidHom
          (Rep.res (Ksub U H σ).subtype B) := fun B =>
    eqToHom (congrArg (Rep.res · B) (subtype_comp_subgroupOf_subtype (Ksub_le_V U H σ)))
  let coeff4 : ∀ B : Rep.{u} k G,
      Rep.res (Lsub U H σ).subtype B ⟶
        Rep.res (Subgroup.inclusion (Lsub_le_U U H σ)) (Rep.res U.subtype B) :=
    fun B => eqToHom rfl
  -- the five per-factor δ-squares, in the dual (post-composed δ) orientation
  -- S1: homology res-transfer factor `m1` (over `↥H`)
  have S1 :
      homologyRes (Rep.res H.subtype A) K' (n + 1)
          ≫ groupHomology.δ
              ((shiftDownShortComplex_res_shortExact A H).map_of_exact
                (Rep.resFunctor K'.subtype)) (n + 1) n rfl
        = groupHomology.δ (shiftDownShortComplex_res_shortExact A H) (n + 1) n rfl
          ≫ homologyRes (Rep.res H.subtype (shiftDown A)) K' n :=
    (homologyRes_δ_naturality K' (shiftDownShortComplex_res_shortExact A H)
      ((shiftDownShortComplex_res_shortExact A H).map_of_exact (Rep.resFunctor K'.subtype))
      (n + 1) n rfl).symm
  -- S2: `subgroupOf` relabel factor `m2`
  have S2 :
      groupHomology.map (Subgroup.subgroupOfEquivOfLe (Ksub_le_V U H σ)).toMonoidHom
            (coeff2 A) (n + 1)
          ≫ groupHomology.δ (shiftDownShortComplex_res_shortExact A (Ksub U H σ)) (n + 1) n rfl
        = groupHomology.δ
              ((shiftDownShortComplex_res_shortExact A H).map_of_exact
                (Rep.resFunctor K'.subtype)) (n + 1) n rfl
          ≫ groupHomology.map (Subgroup.subgroupOfEquivOfLe (Ksub_le_V U H σ)).toMonoidHom
              (coeff2 (shiftDown A)) n :=
    (groupHomology_map_δ_naturality
      (Subgroup.subgroupOfEquivOfLe (Ksub_le_V U H σ)).toMonoidHom
      ((shiftDownShortComplex_res_shortExact A H).map_of_exact (Rep.resFunctor K'.subtype))
      (shiftDownShortComplex_res_shortExact A (Ksub U H σ))
      (coeff2 (shiftDown A)) (coeff2 (shiftDownShortComplex A).X₂) (coeff2 A)
      (by apply Rep.hom_ext; ext x; rfl) (by apply Rep.hom_ext; ext x; rfl)
      (n + 1) n rfl).symm
  -- S3: conjugation factor `m3`
  have S3 :
      conjHomology A (Ksub U H σ) σ (n + 1)
          ≫ groupHomology.δ
              (shiftDownShortComplex_res_shortExact A (conjSubgroup (Ksub U H σ) σ)) (n + 1) n rfl
        = groupHomology.δ (shiftDownShortComplex_res_shortExact A (Ksub U H σ)) (n + 1) n rfl
          ≫ conjHomology (shiftDown A) (Ksub U H σ) σ n :=
    (groupHomology_map_δ_naturality (conjHomForward (Ksub U H σ) σ)
      (shiftDownShortComplex_res_shortExact A (Ksub U H σ))
      (shiftDownShortComplex_res_shortExact A (conjSubgroup (Ksub U H σ) σ))
      (conjCoeffHomology (shiftDown A) (Ksub U H σ) σ)
      (conjCoeffHomology (shiftDownShortComplex A).X₂ (Ksub U H σ) σ)
      (conjCoeffHomology A (Ksub U H σ) σ)
      (conjCoeffHomology_naturality (shiftDownShortComplex A).f (Ksub U H σ) σ)
      (conjCoeffHomology_naturality (shiftDownShortComplex A).g (Ksub U H σ) σ)
      (n + 1) n rfl).symm
  -- S4: `eqToHom (conjSubgroup_Ksub …)` subgroup relabel factor `m3'`
  have S4 := shiftDown_δ_eqToHom_subgroup A (conjSubgroup_Ksub U H σ) n
  -- S5: functorial factor `m4` (along `Lσ ↪ U`)
  have S5 :
      groupHomology.map (Subgroup.inclusion (Lsub_le_U U H σ)) (coeff4 A) (n + 1)
          ≫ groupHomology.δ (shiftDownShortComplex_res_shortExact A U) (n + 1) n rfl
        = groupHomology.δ (shiftDownShortComplex_res_shortExact A (Lsub U H σ)) (n + 1) n rfl
          ≫ groupHomology.map (Subgroup.inclusion (Lsub_le_U U H σ)) (coeff4 (shiftDown A)) n :=
    (groupHomology_map_δ_naturality (Subgroup.inclusion (Lsub_le_U U H σ))
      (shiftDownShortComplex_res_shortExact A (Lsub U H σ))
      (shiftDownShortComplex_res_shortExact A U)
      (coeff4 (shiftDown A)) (coeff4 (shiftDownShortComplex A).X₂) (coeff4 A)
      (by apply Rep.hom_ext; ext x; rfl) (by apply Rep.hom_ext; ext x; rfl)
      (n + 1) n rfl).symm
  -- Right-associate the composite; then tile the five squares in term mode
  -- (`whisk` + `congrArg (fun m => _ ≫ m)`), mirroring the cohomology
  -- `dcTerm_shiftUp_δ_naturality` chain in the dual orientation.  Term mode is
  -- required (not `rw`/`slice`) because the intermediate homology objects appear
  -- in both the `ShortComplex.X₁/X₃` and the `Rep.res`/`.obj` forms, whose defeq a
  -- rewrite motive rejects but `exact`/`congrArg` tolerate.
  rw [dcTermHomology, dcTermHomology]
  simp only [Category.assoc]
  have T4 := (congrArg (fun m => _ ≫ m) S5).trans ((reassoc_of% S4) _)
  have T3 := (congrArg (fun m => _ ≫ m) T4).trans ((reassoc_of% S3) _)
  have T2 := (congrArg (fun m => _ ≫ m) T3).trans ((reassoc_of% S2) _)
  exact (congrArg (fun m => _ ≫ m) T2).trans ((reassoc_of% S1) _)

/-- **Iterated δ-naturality of the homology double-coset term `dcTermHomology`**
(RHS, per-`σ`).  `dcTermHomology(A)_{n+p} ≫ δ^p_U = δ^p_H ≫
dcTermHomology(A₋ₚ)_n`, by induction on `p` from the single-step square
`dcTermHomology_shiftDown_δ_res_naturality`, dualising
`CFT.Foundations.dcTerm_shiftUpIter_δ_naturality`.  Uses the same
`reassoc_of%` + `congrArg (fun t => _ ≫ _ ≫ t)` idiom as the LHS iterate
`corResHomology_shiftDownIter_δ_res_naturality` to tolerate the
`ShortComplex.X₁/X₃` vs `shiftDownIter`/`Rep.res` vs `(Rep.resFunctor _).obj`
defeq friction. -/
-- blueprint.tex foundations:double-coset (Prop.) — δ^p ∘ dcTermHomology, iterated
-- Proof length (~40 lines). Necessary: induction on `p` with an explicit degree-`eqToHom`
-- commutation `hcomm` and a single-step square; the term-mode tail is forced by the
-- `ShortComplex.X₃` vs `shiftDownIter` presentation of the trailing `δ`. No general lemma to
-- extract beyond the two sibling iterates (LHS/RHS), which differ in the single-step input.
-- Strategy: the cohomology `…_shiftUpIter_δ_naturality` induction, dualised; not circular.
theorem dcTermHomology_shiftDownIter_δ_res_naturality (U H : Subgroup G) (A : Rep.{u} k G)
    (σ : G) (n p : ℕ) :
    dcTermHomology U H A σ (n + p) ≫ shiftDownIter_δ_res A U n p
      = shiftDownIter_δ_res A H n p ≫ dcTermHomology U H (shiftDownIter A p) σ n := by
  -- Commuting a degree-`eqToHom` past `dcTermHomology` (source `H`, target `U`);
  -- stated in the `(Rep.resFunctor _).obj` form used by `shiftDownIter_δ_res`.
  have hcomm : ∀ (m m' : ℕ) (_ : m = m'),
      dcTermHomology U H A σ m
          ≫ (eqToHom (by subst ‹m = m'›; rfl) :
              groupHomology ((Rep.resFunctor U.subtype).obj A) m
                ⟶ groupHomology ((Rep.resFunctor U.subtype).obj A) m')
        = (eqToHom (by subst ‹m = m'›; rfl) :
              groupHomology ((Rep.resFunctor H.subtype).obj A) m
                ⟶ groupHomology ((Rep.resFunctor H.subtype).obj A) m')
            ≫ dcTermHomology U H A σ m' := by
    intro m m' hm; subst hm; simp
  induction p generalizing n with
  | zero =>
    rw [shiftDownIter_δ_res, shiftDownIter_δ_res]
    -- Declared seam: the base case identifies `shiftDownIter A 0` with `A` (see the annotation).
    set_option backward.isDefEq.respectTransparency false in
    exact hcomm (n + 0) n (by omega)
  | succ p ih =>
    -- Single-step square at `A₋ₚ = shiftDownIter A p`, degree `n`.
    have step :
        dcTermHomology U H (shiftDownIter A p) σ (n + 1)
            ≫ groupHomology.δ
                (shiftDownShortComplex_res_shortExact (shiftDownIter A p) U) (n + 1) n rfl
          = groupHomology.δ
                (shiftDownShortComplex_res_shortExact (shiftDownIter A p) H) (n + 1) n rfl
            ≫ dcTermHomology U H (shiftDownIter A (p + 1)) σ n :=
      dcTermHomology_shiftDown_δ_res_naturality U H (shiftDownIter A p) σ n
    rw [shiftDownIter_δ_res, shiftDownIter_δ_res]
    simp only [Category.assoc]
    -- BUMP (A.1): the trailing `δ` lives on the `shiftDownShortComplex_res` `X₃` presentation
    -- of `(resFunctor _).obj (shiftDownIter A p)`, so `rw [reassoc_of% (ih (n + 1))]` cannot
    -- match the motive; assemble the remaining steps as a term (default transparency).
    rw [reassoc_of% (hcomm (n + (p + 1)) ((n + 1) + p) (by omega))]
    refine congrArg (fun t => _ ≫ t) ?_
    exact ((reassoc_of% (ih (n + 1)))
        (groupHomology.δ (shiftDownShortComplex_res_shortExact (shiftDownIter A p) U)
          (n + 1) n rfl)).trans
      ((congrArg (fun t => shiftDownIter_δ_res A H (n + 1) p ≫ t) step).trans
        (Category.assoc _ _ _).symm)

/-- **Summed iterated δ-naturality of `dcTermHomology`** (RHS of the homology
double-coset formula).  Summing the iterated per-`σ` squares
`dcTermHomology_shiftDownIter_δ_res_naturality` over the finite double-coset set
`U\G/H` via `Preadditive.sum_comp`/`Preadditive.comp_sum`:
`(∑_q dcTermHomology(A)_{n+p}) ≫ δ^p_U = δ^p_H ≫ (∑_q dcTermHomology(A₋ₚ)_n)`.
Homology dual of `CFT.Foundations.dcTerm_sum_shiftUpIter_δ_naturality`.  This is the
RHS commuting square consumed by the `cancel_mono` assembly `…-2-5`. -/
-- blueprint.tex foundations:double-coset (Prop.) — δ^p ∘ (∑_q dcTermHomology), summed
theorem dcTermSumHomology_shiftDownIter_δ_res_naturality (U H : Subgroup G)
    (A : Rep.{u} k G) [Finite (G ⧸ H)] (n p : ℕ) :
    (∑ q : DoubleCoset.Quotient (U : Set G) H,
          dcTermHomology U H A (dcRep U H q) (n + p))
        ≫ shiftDownIter_δ_res A U n p
      = shiftDownIter_δ_res A H n p
        ≫ (∑ q : DoubleCoset.Quotient (U : Set G) H,
            dcTermHomology U H (shiftDownIter A p) (dcRep U H q) n) := by
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl
    (fun q _ => dcTermHomology_shiftDownIter_δ_res_naturality U H A (dcRep U H q) n p)

/-! ## The homology double-coset formula (assembly) -/

-- blueprint.tex foundations:double-coset (Prop.) / foundations:cor-res (Cor. 1.21);
-- profinite-cohom:functor-limit (b).  Literal homology dual of
-- `CFT.Foundations.res_cor_eq_sum_dcTerm` (`ChangeCompat.lean:1236`).
/-- **Coefficient-preserving homology Mackey/double-coset formula.**  The literal
homology dual of `CFT.Foundations.res_cor_eq_sum_dcTerm`:

`corHomology A H n ≫ resHomology A U n = ∑_q dcTermHomology U H A (dcRep U H q) n`,

on `groupHomology (Rep.res H.subtype A) n`, summed over the finite double-coset set
`U\G/H`.  Coefficient-preserving throughout; the `∑_q dcTerm` correction is
explicit; the only hypothesis beyond the finite ambient group is finite index
`[Fintype (G ⧸ H)]`, exactly as in the cohomology template.

Proof = EXACT homology mirror of `CFT.Foundations.res_cor_eq_sum_dcTerm`: reduce
the degree-`n` identity at coefficient `A` to the base-degree-`0` identity at the
shifted coefficient `shiftDownIter A n` (`corHomology_res_eq_sum_dcTermHomology_zero`)
by the two iterated δ-naturality squares, and close with `cancel_mono` of the
base-degree-MONO iterated restricted target source δ `shiftDownIter_δ_res A U 0 n`
(`shiftDownIter_δ_res_mono`; the homology δ lowers degree, so it is mono at the
base degree — the honest dual of the cohomology `cancel_epi`). -/
theorem corHomology_res_eq_sum_dcTermHomology
    (U H : Subgroup G) (A : Rep.{u} k G) [Finite (G ⧸ H)] (n : ℕ) :
    corHomology A H n ≫ resHomology A U n
      = ∑ q : DoubleCoset.Quotient (U : Set G) H,
          dcTermHomology U H A (dcRep U H q) n := by
  have : Mono (shiftDownIter_δ_res A U 0 n) := shiftDownIter_δ_res_mono A U n
  have natL := corResHomology_shiftDownIter_δ_res_naturality A U H 0 n
  have natR := dcTermSumHomology_shiftDownIter_δ_res_naturality U H A 0 n
  rw [corResHomology_eq, corResHomology_eq] at natL
  rw [corHomology_res_eq_sum_dcTermHomology_zero U H (shiftDownIter A n)] at natL
  rw [show n = 0 + n from (Nat.zero_add n).symm]
  refine (cancel_mono (shiftDownIter_δ_res A U 0 n)).1 ?_
  rw [natL]
  exact natR.symm

end CFT.ProfiniteCohomology
