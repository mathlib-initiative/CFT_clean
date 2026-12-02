/-
Copyright (c) 2026 CFT Phase 1 formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.ComplexShapeSigns
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Acyclic assembly: degreewise quasi-iso ⇒ total-complex edge quasi-iso

This file provides the reusable general homological-algebra API needed to fill the
two augmentation-edge quasi-isomorphism `sorry`s of the comparison total complex in
`CFT/Foundations/AcyclicResolution.lean` (`R.cochainsToTotal_quasiIso` and
`R.fixedPointsToTotal_quasiIso`).

Mathlib provides the total-complex construction (`HomologicalComplex₂.total`,
`Mathlib/Algebra/Homology/TotalComplex.lean`) and the flip symmetry
(`HomologicalComplex₂.totalFlipIso`, `TotalComplexSymmetry.lean`), but **no**
homology/quasi-iso API for `total`: there is no lemma deriving quasi-iso of a map
into `K.total c₁₂` from degreewise (rowwise/columnwise) exactness.  This is the
classical *acyclic assembly lemma* (the collapse of the two-column spectral
sequence of a first-quadrant bicomplex whose augmented rows are resolutions).

We phrase the "augmented row is a resolution" hypothesis faithfully as: the
augmentation chain map `(single 0).obj (K.X p) ⟶ D.X p` (the `p`-th row complex,
augmented by the object `K.X p` placed in inner-degree `0`) is a `QuasiIso`.  The
conclusion is that the assembled edge map `e : K ⟶ D.total (up ℕ)` is itself a
`QuasiIso`.

## Main statements

* `TateCohomology.quasiIso_of_rowwise_quasiIso` — the row-augmented
  version, directly applicable to `R.cochainsToTotal` (rows
  `Hom_G(P_p, A) → Hom_G(P_p, Y•)`, exact because `P_p` is projective).
* `TateCohomology.quasiIso_of_columnwise_quasiIso` — the column-augmented
  version obtained by applying the row version to `D.flip`, directly applicable to
  `R.fixedPointsToTotal` (columns `(Y^q)ᴳ → Hom_G(P•, Y^q)`, exact because they
  compute `H•(G, Y^q)` which vanishes in positive degree).

Both proofs are genuine developments deferred to their own proof children.
-/

@[expose] public section

open CategoryTheory Category Limits HomologicalComplex ComplexShape

/-- `TensorSigns` instance for `ComplexShape.up ℕ`.  Mathlib supplies
`TensorSigns (ComplexShape.down ℕ)` and `TensorSigns (ComplexShape.up ℤ)` but not
`TensorSigns (ComplexShape.up ℕ)`; the sign convention `ε' = n ↦ (-1)^n` is the
same as for `down ℕ` (see `Mathlib/Algebra/Homology/ComplexShapeSigns.lean`).
This yields the generic `TotalComplexShape (up ℕ) (up ℕ) (up ℕ)` instance used to
form total complexes of `(up ℕ, up ℕ)`-bicomplexes. -/
instance : (ComplexShape.up ℕ).TensorSigns where
  ε' := (MonoidHom.mk' Int.negOnePow Int.negOnePow_add :
      Multiplicative ℤ →* ℤˣ).comp
    (AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom ℤ))
  rel_add p q r (hpq : p + 1 = q) := by change p + r + 1 = q + r; omega
  add_rel p q r (hpq : p + 1 = q) := by change r + p + 1 = r + q; omega
  ε'_succ := by
    rintro p _ rfl
    change Int.negOnePow ((p + 1 : ℕ) : ℤ) = -Int.negOnePow ((p : ℕ) : ℤ)
    push_cast
    rw [Int.negOnePow_succ]

/-- `TotalComplexShapeSymmetry (up ℕ) (up ℕ) (up ℕ)`.  Mathlib supplies the
symmetry instance for `up ℤ` (see `Mathlib/Algebra/Homology/ComplexShapeSigns.lean`)
but not for `up ℕ`; the sign convention `σ p q = (-1)^{pq}` is the same, cast
through `ℕ → ℤ`.  This instance is what enables `HomologicalComplex₂.totalFlipIso`
for `(up ℕ, up ℕ)`-bicomplexes, used below to transpose the rowwise assembly
lemma into the columnwise one. -/
instance : TotalComplexShapeSymmetry
    (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) where
  symm p q := add_comm q p
  σ p q := ((p * q : ℕ) : ℤ).negOnePow
  σ_ε₁ := by
    rintro p _ rfl q
    change ((p * q : ℕ) : ℤ).negOnePow * 1 =
      ((q : ℕ) : ℤ).negOnePow * (((p + 1) * q : ℕ) : ℤ).negOnePow
    rw [mul_one]
    push_cast
    rw [add_mul, one_mul, Int.negOnePow_add, ← mul_assoc,
      ← Int.negOnePow_add, add_comm, Int.negOnePow_add, mul_assoc,
      Int.units_mul_self, mul_one]
  σ_ε₂ := by
    rintro p q _ rfl
    change ((p * q : ℕ) : ℤ).negOnePow * ((p : ℕ) : ℤ).negOnePow =
      1 * ((p * (q + 1) : ℕ) : ℤ).negOnePow
    rw [one_mul]
    push_cast
    rw [mul_add, mul_one, Int.negOnePow_add]

namespace TateCohomology

universe u v

variable {k : Type u} [CommRing k]

/-! ### Column-truncation bicomplex and reindexed single-row complex

Infrastructure for the column filtration used to prove the acyclic-assembly
lemma `total_acyclic_of_rows_acyclic` by induction on the number of columns.

We reuse Mathlib's brutal/stupid truncation `HomologicalComplex.stupidTrunc`
(`Mathlib/Algebra/Homology/Embedding/StupidTrunc.lean`,
`K.stupidTrunc e = (K.restriction e).extend e`) along the self-embedding
`ComplexShape.embeddingUp'Add (1 : ℕ) m : Embedding (up ℕ) (up ℕ)`
(`i ↦ i + m`, carrying `IsRelIff`/`IsTruncGE`), applied at the level of the
OUTER complex — whose objects live in the abelian category
`HomologicalComplex (ModuleCat k) (up ℕ)`.  Note `up ℕ = up' (1 : ℕ)`, so the
embedding does have shape `Embedding (up ℕ) (up ℕ)`.
-/

-- acyclic assembly infra (column filtration)

variable
  (B : HomologicalComplex₂ (ModuleCat k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))

/-- The self-embedding `i ↦ i + m` of `up ℕ`, used to select the columns
`p ≥ m`.  `up ℕ = up' (1 : ℕ)`, so `embeddingUp'Add (1 : ℕ) m` has shape
`Embedding (up ℕ) (up ℕ)`. -/
-- acyclic assembly infra (column filtration)
def colEmb (m : ℕ) : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
  ComplexShape.embeddingUp'Add (1 : ℕ) m

instance (m : ℕ) : (colEmb m).IsRelIff :=
  (inferInstance : (ComplexShape.embeddingUp'Add (1 : ℕ) m).IsRelIff)

instance (m : ℕ) : (colEmb m).IsTruncGE :=
  (inferInstance : (ComplexShape.embeddingUp'Add (1 : ℕ) m).IsTruncGE)

/-- **Column truncation.** The stupid (brutal) truncation of the outer complex
`B` onto the columns `p ≥ m`: `colTruncGE B m` agrees with `B` on outer degrees
`p ≥ m` and is zero on `p < m`.  Because the outer objects of `B` live in the
abelian category `HomologicalComplex (ModuleCat k) (up ℕ)`, Mathlib's
`stupidTrunc` applies directly with `C := HomologicalComplex (ModuleCat k) (up ℕ)`. -/
-- acyclic assembly infra (column filtration)
noncomputable def colTruncGE (m : ℕ) :
    HomologicalComplex₂ (ModuleCat k) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  B.stupidTrunc (colEmb m)

/-- On columns `p ≥ m` the truncation agrees with `B`: `(colTruncGE B m).X p ≅ B.X p`.
Here `p = (p - m) + m = (colEmb m).f (p - m)`. -/
-- acyclic assembly infra (column filtration)
noncomputable def colTruncGEXIso {m p : ℕ} (h : m ≤ p) :
    (colTruncGE B m).X p ≅ B.X p :=
  B.stupidTruncXIso (colEmb m) (i := p - m) (by
    simp only [colEmb, ComplexShape.embeddingUp'Add_f]; omega)

/-- On columns `p < m` the truncation is zero. -/
-- acyclic assembly infra (column filtration)
lemma isZero_colTruncGE_X {m p : ℕ} (h : p < m) :
    Limits.IsZero ((colTruncGE B m).X p) :=
  B.isZero_stupidTrunc_X (colEmb m) p (by
    intro i hi
    -- `(colEmb m).f i = i + m ≥ m > p`
    simp only [colEmb, ComplexShape.embeddingUp'Add_f] at hi
    omega)

/-- `HasTotal (up ℕ)` for the column truncation.  As for any `(up ℕ, up ℕ)`‑
bicomplex of modules, every total degree receives only finitely many
contributing `(p, q)` (first quadrant), so the required coproducts exist. -/
instance (m : ℕ) : (colTruncGE B m).HasTotal (ComplexShape.up ℕ) :=
  fun _ => inferInstance

/-- The outer differential of the column truncation, transported to `B` via the
comparison isomorphisms on columns `≥ m`.  This is the stupid-truncation
differential rewritten through `colTruncGEXIso`. -/
-- acyclic assembly infra (column filtration)
lemma colTruncGE_d_eq {m p q : ℕ} (hp : m ≤ p) (hq : m ≤ q) :
    (colTruncGE B m).d p q =
      (colTruncGEXIso B hp).hom ≫ B.d p q ≫ (colTruncGEXIso B hq).inv := by
  have hi : (colEmb m).f (p - m) = p := by
    simp only [colEmb, ComplexShape.embeddingUp'Add_f]; omega
  have hj : (colEmb m).f (q - m) = q := by
    simp only [colEmb, ComplexShape.embeddingUp'Add_f]; omega
  simp only [colTruncGE, colTruncGEXIso, HomologicalComplex.stupidTrunc,
    HomologicalComplex.stupidTruncXIso, Iso.trans_hom, Iso.trans_inv,
    Category.assoc]
  rw [HomologicalComplex.extend_d_eq _ (colEmb m) hi hj,
    HomologicalComplex.restriction_d_eq _ (colEmb m) hi hj]
  simp only [HomologicalComplex.restrictionXIso, eqToIso.hom, eqToIso.inv,
    Category.assoc]

/-- The degreewise component of the column-truncation inclusion
`colTruncGE B (m+1) ⟶ colTruncGE B m` at outer index `p`.  For `p ≥ m+1` it is
the canonical identification of `B.X p` (both truncations agree there); for
`p ≤ m` the source is zero and the map is `0`. -/
-- acyclic assembly infra (column filtration)
noncomputable def colTruncInclX (m p : ℕ) :
    (colTruncGE B (m + 1)).X p ⟶ (colTruncGE B m).X p :=
  if h : m + 1 ≤ p then
    (colTruncGEXIso B h).hom ≫ (colTruncGEXIso B (Nat.le_of_succ_le h)).inv
  else 0

lemma colTruncInclX_eq_of_le {m p : ℕ} (h : m + 1 ≤ p) :
    colTruncInclX B m p =
      (colTruncGEXIso B h).hom ≫ (colTruncGEXIso B (Nat.le_of_succ_le h)).inv := by
  rw [colTruncInclX, dite_eq_left h]

lemma colTruncInclX_eq_zero {m p : ℕ} (h : p < m + 1) :
    colTruncInclX B m p = 0 := by
  rw [colTruncInclX, dite_eq_right (by omega)]

/-- **Column-truncation inclusion.** The sub-bicomplex inclusion
`colTruncGE B (m+1) ⟶ colTruncGE B m` of `(up ℕ, up ℕ)`-bicomplexes: degreewise
the identity on columns `p ≥ m+1` and zero on columns `p ≤ m`. -/
-- acyclic assembly infra (column filtration)
noncomputable def colTruncIncl (m : ℕ) :
    colTruncGE B (m + 1) ⟶ colTruncGE B m where
  f p := colTruncInclX B m p
  comm' p q (hpq : p + 1 = q) := by
    by_cases hp : m + 1 ≤ p
    · -- Both `p` and `q = p+1` lie in columns `≥ m+1`; the map is an identity.
      have hq : m + 1 ≤ q := by omega
      rw [colTruncInclX_eq_of_le B hp, colTruncInclX_eq_of_le B hq,
        colTruncGE_d_eq B (Nat.le_of_succ_le hp) (Nat.le_of_succ_le hq),
        colTruncGE_d_eq B hp hq]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · -- `p ≤ m`: the source `(colTruncGE B (m+1)).X p` is zero.
      have hz : Limits.IsZero ((colTruncGE B (m + 1)).X p) :=
        isZero_colTruncGE_X B (by omega)
      exact hz.eq_of_src _ _

@[simp]
lemma colTruncIncl_f (m p : ℕ) : (colTruncIncl B m).f p = colTruncInclX B m p := rfl

/-- **Induced total map.** The map of total complexes induced by the
column-truncation inclusion `colTruncIncl B m`. -/
-- acyclic assembly infra (column filtration)
noncomputable def colTruncInclTot (m : ℕ) :
    (colTruncGE B (m + 1)).total (ComplexShape.up ℕ) ⟶
      (colTruncGE B m).total (ComplexShape.up ℕ) :=
  HomologicalComplex₂.total.map (colTruncIncl B m) (ComplexShape.up ℕ)

/-- Compatibility of the induced total map with the summand inclusions
`ιTotal`: on the `(p, q)` summand it is `colTruncInclX B m p` on the inner
degree `q` followed by the target's `ιTotal`.  This is the accessor the
SES-assembly child consumes. -/
-- acyclic assembly infra (column filtration)
@[reassoc]
lemma ιTotal_colTruncInclTot (m p q n : ℕ)
    (h : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ) (p, q) = n) :
    (colTruncGE B (m + 1)).ιTotal (ComplexShape.up ℕ) p q n h ≫
        (colTruncInclTot B m).f n =
      ((colTruncInclX B m p).f q) ≫
        (colTruncGE B m).ιTotal (ComplexShape.up ℕ) p q n h := by
  rw [colTruncInclTot, HomologicalComplex₂.ιTotal_map]
  rfl

/-- The column-truncation inclusion is a monomorphism in each outer degree: on
columns `≥ m+1` it is an isomorphism, and on columns `≤ m` its source is the zero
complex. -/
-- acyclic assembly infra (column filtration)
instance colTruncInclX_mono (m p : ℕ) : Mono (colTruncInclX B m p) := by
  by_cases h : m + 1 ≤ p
  · rw [colTruncInclX_eq_of_le B h]; infer_instance
  · rw [colTruncInclX_eq_zero B (by omega)]
    have hz : Limits.IsZero ((colTruncGE B (m + 1)).X p) :=
      isZero_colTruncGE_X B (by omega)
    exact ⟨fun g h' _ => hz.eq_of_tgt _ _⟩

/-- The column-truncation inclusion is a monomorphism in each *inner* degree
`q` of each outer degree `p` — the degreewise-injectivity facts the SES-assembly
child consumes to see that `colTruncInclTot` is a monomorphism. -/
-- acyclic assembly infra (column filtration)
instance mono_colTruncInclX_f (m p q : ℕ) : Mono ((colTruncInclX B m p).f q) := by
  by_cases h : m + 1 ≤ p
  · rw [colTruncInclX_eq_of_le B h, HomologicalComplex.comp_f]
    infer_instance
  · rw [colTruncInclX_eq_zero B (by omega)]
    have hz : Limits.IsZero (((colTruncGE B (m + 1)).X p).X q) :=
      (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) q).map_isZero
        (isZero_colTruncGE_X B (by omega))
    rw [HomologicalComplex.zero_f]
    exact ⟨fun g h' _ => hz.eq_of_tgt _ _⟩

/-- Per-column retraction of `colTruncInclX`.  On columns `p ≥ m+1` it is the
inverse identification (both truncations agree with `B.X p` there); on columns
`p ≤ m` the target is zero so the map is `0`.  This is *not* a bicomplex
morphism (it need not commute with the outer differential), only a family of
inner-complex maps — enough to split `colTruncInclX` degreewise. -/
-- acyclic assembly infra (column filtration)
noncomputable def colTruncRetrX (m p : ℕ) :
    (colTruncGE B m).X p ⟶ (colTruncGE B (m + 1)).X p :=
  if h : m + 1 ≤ p then
    (colTruncGEXIso B (Nat.le_of_succ_le h)).hom ≫ (colTruncGEXIso B h).inv
  else 0

/-- `colTruncInclX` is split by `colTruncRetrX` (as inner complexes). -/
-- acyclic assembly infra (column filtration)
lemma colTruncInclX_comp_colTruncRetrX (m p : ℕ) :
    colTruncInclX B m p ≫ colTruncRetrX B m p = 𝟙 _ := by
  by_cases h : m + 1 ≤ p
  · rw [colTruncInclX_eq_of_le B h, colTruncRetrX, dite_eq_left h]
    simp
  · rw [colTruncInclX_eq_zero B (by omega), Limits.zero_comp]
    have hz : Limits.IsZero ((colTruncGE B (m + 1)).X p) :=
      isZero_colTruncGE_X B (by omega)
    exact hz.eq_of_src _ _

/-- **`colTruncInclTot` is a monomorphism.**  Each total-degree component
`(colTruncInclTot B m).f n` is `GradedObject.mapMap` of the degreewise inclusion
family; the per-column retractions `colTruncRetrX` assemble into a graded-object
retraction of that family, so each component is a split mono, hence mono. -/
-- acyclic assembly infra (column filtration)
theorem mono_colTruncInclTot (m : ℕ) : Mono (colTruncInclTot B m) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  -- Graded-object retraction of the degreewise inclusion family.
  let ρ : (colTruncGE B m).toGradedObject ⟶ (colTruncGE B (m + 1)).toGradedObject :=
    fun x => (colTruncRetrX B m x.1).f x.2
  have hsplit :
      GradedObject.mapMap (HomologicalComplex₂.toGradedObjectMap (colTruncIncl B m))
          (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)) ≫
        GradedObject.mapMap ρ
          (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)) =
        𝟙 _ := by
    rw [← GradedObject.mapMap_comp]
    have hid :
        HomologicalComplex₂.toGradedObjectMap (colTruncIncl B m) ≫ ρ = 𝟙 _ := by
      apply GradedObject.hom_ext
      intro x
      rw [GradedObject.categoryOfGradedObjects_comp,
        GradedObject.categoryOfGradedObjects_id]
      change ((colTruncIncl B m).f x.1).f x.2 ≫ (colTruncRetrX B m x.1).f x.2 = 𝟙 _
      rw [colTruncIncl_f, ← HomologicalComplex.comp_f,
        colTruncInclX_comp_colTruncRetrX, HomologicalComplex.id_f]
    rw [hid, GradedObject.mapMap_id]
  have h2 := congrArg (fun t => t n) hsplit
  rw [GradedObject.categoryOfGradedObjects_comp,
    GradedObject.categoryOfGradedObjects_id] at h2
  exact
    (IsSplitMono.mk'
      ⟨GradedObject.mapMap ρ
          (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)) n,
        h2⟩).mono

/-- **Reindexed single-row complex `R_m`.** The single row `B.X m` shifted so
that its inner degree `q` sits in total degree `q + m`; equivalently the
`extend` of `B.X m` along `colEmb m`.  Concretely total degree `n` receives
`(B.X m).X (n - m)` for `n ≥ m` and `0` otherwise, with differential induced by
`d₂` of `B.X m`.  We reuse `HomologicalComplex.extend`
(`Mathlib/Algebra/Homology/Embedding/Extend.lean`) along `colEmb m` rather than
hand-rolling the reindex. -/
-- acyclic assembly infra (column filtration)
noncomputable def colTruncQuotient (m : ℕ) : CochainComplex (ModuleCat k) ℕ :=
  (B.X m).extend (colEmb m)

/-- On total degrees `n ≥ m` the reindexed row agrees with `B.X m` in inner
degree `n - m`. -/
-- acyclic assembly infra (column filtration)
noncomputable def colTruncQuotientXIso {m n : ℕ} (h : m ≤ n) :
    (colTruncQuotient B m).X n ≅ (B.X m).X (n - m) :=
  (B.X m).extendXIso (colEmb m) (i := n - m) (by
    simp only [colEmb, ComplexShape.embeddingUp'Add_f]; omega)

/-- On total degrees `n < m` the reindexed row is zero. -/
-- acyclic assembly infra (column filtration)
lemma isZero_colTruncQuotient_X {m n : ℕ} (h : n < m) :
    Limits.IsZero ((colTruncQuotient B m).X n) :=
  (B.X m).isZero_extend_X (colEmb m) n (by
    intro i hi
    simp only [colEmb, ComplexShape.embeddingUp'Add_f] at hi
    omega)

/-- **Degreewise column-truncation quotient map.** In total degree `n`, projects
`((colTruncGE B m).total (up ℕ)).X n` onto its `p = m` column summand and reindexes
it into `colTruncQuotient B m`. Concretely: for `n ≥ m` the `(p, q) = (m, n - m)`
summand is carried by `colTruncGEXIso` (outer identification with `B.X m`) followed
by `(colTruncQuotientXIso B m ..).inv`, and every other summand (`p ≠ m`) maps to
`0`; for `n < m` the target is zero. -/
-- acyclic assembly infra (column filtration)
noncomputable def colTruncQuotientMapf (m n : ℕ) :
    ((colTruncGE B m).total (ComplexShape.up ℕ)).X n ⟶ (colTruncQuotient B m).X n :=
  (colTruncGE B m).totalDesc (i₁₂ := n) (fun p q (hpq : p + q = n) =>
    (ComplexShape.up ℕ).ε (m * n) • (if h : p = m then
      eqToHom (by rw [h]) ≫
        ((colTruncGEXIso B (le_refl m)).hom).f q ≫
        eqToHom (by rw [show q = n - m by omega]) ≫
        (colTruncQuotientXIso B (by omega)).inv
    else 0))

/-- Value of `colTruncQuotientMapf` on the `p = m` column summand: precomposing with
`ιTotal .. m (n - m) n` yields the reindexing iso composite. -/
-- acyclic assembly infra (column filtration)
@[reassoc]
lemma ιTotal_colTruncQuotientMapf {m n : ℕ} (h : m ≤ n)
    (hpi : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (m, n - m) = n) :
    (colTruncGE B m).ιTotal (ComplexShape.up ℕ) m (n - m) n hpi ≫
        colTruncQuotientMapf B m n =
      (ComplexShape.up ℕ).ε (m * n) •
        (((colTruncGEXIso B (le_refl m)).hom).f (n - m) ≫
          (colTruncQuotientXIso B h).inv) := by
  rw [colTruncQuotientMapf, (colTruncGE B m).ι_totalDesc]
  rw [dite_eq_left rfl]
  -- the two `eqToHom` factors are on `refl`-equal indices (`q = n - m`)
  simp only [eqToHom_refl, Category.id_comp]

/-- **Degreewise section** of the quotient map: reindexes `colTruncQuotient B m`
back into the `p = m` column summand of the total complex. -/
-- acyclic assembly infra (column filtration)
noncomputable def colTruncQuotientSectionf (m n : ℕ) :
    (colTruncQuotient B m).X n ⟶ ((colTruncGE B m).total (ComplexShape.up ℕ)).X n :=
  (ComplexShape.up ℕ).ε (m * n) • (if h : m ≤ n then
    (colTruncQuotientXIso B h).hom ≫
      ((colTruncGEXIso B (le_refl m)).inv).f (n - m) ≫
      (colTruncGE B m).ιTotal (ComplexShape.up ℕ) m (n - m) n (by
        change m + (n - m) = n; omega)
  else 0)

/-- The section splits the quotient map degreewise (surjectivity witness). -/
-- acyclic assembly infra (column filtration)
lemma colTruncQuotientSectionf_comp (m n : ℕ) :
    colTruncQuotientSectionf B m n ≫ colTruncQuotientMapf B m n =
      𝟙 ((colTruncQuotient B m).X n) := by
  by_cases h : m ≤ n
  · have hpi : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) (m, n - m) = n := by change m + (n - m) = n; omega
    rw [colTruncQuotientSectionf, dite_eq_left h]
    simp only [Linear.units_smul_comp, Category.assoc]
    rw [ιTotal_colTruncQuotientMapf B h hpi]
    simp only [Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul]
    -- `(inv).f ≫ (hom).f = 𝟙` on the outer iso, then the reindex iso cancels
    rw [← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id, HomologicalComplex.id_f,
      Category.id_comp, Iso.hom_inv_id]
  · -- source is zero, so any two maps out of it agree
    apply (isZero_colTruncQuotient_X B (not_le.mp h)).eq_of_src

instance colTruncQuotientMapf_isSplitEpi (m n : ℕ) :
    IsSplitEpi (colTruncQuotientMapf B m n) :=
  IsSplitEpi.mk' ⟨colTruncQuotientSectionf B m n, colTruncQuotientSectionf_comp B m n⟩

/-- On a `p ≠ m` column summand the quotient map is zero (that column is killed). -/
-- acyclic assembly infra (column filtration)
@[reassoc]
lemma ιTotal_colTruncQuotientMapf_ne {m n p q : ℕ} (hp : p ≠ m)
    (hpi : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (p, q) = n) :
    (colTruncGE B m).ιTotal (ComplexShape.up ℕ) p q n hpi ≫ colTruncQuotientMapf B m n = 0 := by
  rw [colTruncQuotientMapf, (colTruncGE B m).ι_totalDesc, dite_eq_right hp, smul_zero]

/-- The reindexed-row differential, transported to `B.X m` via `colTruncQuotientXIso`. -/
-- acyclic assembly infra (column filtration)
lemma colTruncQuotient_d_eq {m i j : ℕ} (hi : m ≤ i) (hj : m ≤ j) :
    (colTruncQuotient B m).d i j =
      (colTruncQuotientXIso B hi).hom ≫ (B.X m).d (i - m) (j - m) ≫
        (colTruncQuotientXIso B hj).inv :=
  HomologicalComplex.extend_d_eq (B.X m) (colEmb m)
    (by simp only [colEmb, ComplexShape.embeddingUp'Add_f]; omega)
    (by simp only [colEmb, ComplexShape.embeddingUp'Add_f]; omega)

/-- `(up ℕ).ε` is `Int.negOnePow` of the natural-number cast. -/
lemma upNat_ε (n : ℕ) : (ComplexShape.up ℕ).ε n = Int.negOnePow (n : ℤ) := rfl

/-- **Differential commutativity** of the degreewise column projection. -/
-- acyclic assembly infra (column filtration)
lemma colTruncQuotientMap_comm (m i j : ℕ) (hij : (ComplexShape.up ℕ).Rel i j) :
    colTruncQuotientMapf B m i ≫ (colTruncQuotient B m).d i j =
      ((colTruncGE B m).total (ComplexShape.up ℕ)).d i j ≫ colTruncQuotientMapf B m j := by
  have hij' : i + 1 = j := hij
  subst hij'
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  have hpq' : p + q = i := hpq
  by_cases hpm : p < m
  · have hz : Limits.IsZero (((colTruncGE B m).X p).X q) :=
      (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) q).map_isZero
        (isZero_colTruncGE_X B hpm)
    exact hz.eq_of_src _ _
  · push Not at hpm
    rw [HomologicalComplex₂.total_d]
    simp only [Preadditive.add_comp, Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc]
    have hrel₁ : (ComplexShape.up ℕ).Rel p (p + 1) := rfl
    have hπ₁ : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) (p + 1, q) = i + 1 := by change (p + 1) + q = i + 1; omega
    rw [(colTruncGE B m).d₁_eq (ComplexShape.up ℕ) hrel₁ q (i + 1) hπ₁, Linear.units_smul_comp,
      Category.assoc, ιTotal_colTruncQuotientMapf_ne B (by omega) hπ₁, comp_zero,
      smul_zero, zero_add]
    by_cases hpe : p = m
    · obtain rfl : m = p := hpe.symm
      have hmi : m ≤ i := by omega
      have hmj : m ≤ i + 1 := by omega
      have hqi : q = i - m := by omega
      subst hqi
      have hrel₂ : (ComplexShape.up ℕ).Rel (i - m) ((i + 1) - m) := by
        change (i - m) + 1 = (i + 1) - m; omega
      have hπ₂ : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          (ComplexShape.up ℕ) (m, (i + 1) - m) = i + 1 := by
        change m + ((i + 1) - m) = i + 1; omega
      rw [(colTruncGE B m).d₂_eq (ComplexShape.up ℕ) m hrel₂ (i + 1) hπ₂,
        Linear.units_smul_comp, Category.assoc,
        ιTotal_colTruncQuotientMapf B hmj hπ₂,
        ιTotal_colTruncQuotientMapf_assoc B hmi hpq,
        colTruncQuotient_d_eq B hmi hmj]
      rw [Linear.units_smul_comp, Category.assoc, Iso.inv_hom_id_assoc,
        Linear.comp_units_smul, ← HomologicalComplex.Hom.comm_assoc, smul_smul]
      congr 1
      change (ComplexShape.up ℕ).ε (m * i) =
        (ComplexShape.up ℕ).ε m * (ComplexShape.up ℕ).ε (m * (i + 1))
      simp only [upNat_ε]
      rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
      push_cast
      exact ⟨- (m : ℤ), by ring⟩
    · have hrel₂ : (ComplexShape.up ℕ).Rel q (q + 1) := rfl
      have hπ₂ : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          (ComplexShape.up ℕ) (p, q + 1) = i + 1 := by change p + (q + 1) = i + 1; omega
      rw [(colTruncGE B m).d₂_eq (ComplexShape.up ℕ) p hrel₂ (i + 1) hπ₂,
        Linear.units_smul_comp, Category.assoc,
        ιTotal_colTruncQuotientMapf_ne B hpe hπ₂, comp_zero, smul_zero,
        ← Category.assoc, ιTotal_colTruncQuotientMapf_ne B hpe hpq, zero_comp]

/-- **Column-truncation quotient chain map** `(colTruncGE B m).total (up ℕ) ⟶ R_m`.
Degreewise the column projection `colTruncQuotientMapf`. It is a (split) epimorphism.
The differential-commutativity `comm'` is the deep step (the `p = m` summand's
total differential agrees, under the reindex, with `d₂` of `B.X m`; the `p > m`
summands' `d₁` contributions land in `p ≥ m` columns that are killed and their `d₂`
stays in `p > m`), deferred to this task's own proof. -/
-- acyclic assembly infra (column filtration)
noncomputable def colTruncQuotientMap (m : ℕ) :
    (colTruncGE B m).total (ComplexShape.up ℕ) ⟶ colTruncQuotient B m where
  f n := colTruncQuotientMapf B m n
  comm' i j hij := colTruncQuotientMap_comm B m i j hij

@[simp]
lemma colTruncQuotientMap_f (m n : ℕ) :
    (colTruncQuotientMap B m).f n = colTruncQuotientMapf B m n := rfl

/-- The column-truncation quotient chain map is an epimorphism (degreewise split epi). -/
-- acyclic assembly infra (column filtration)
instance colTruncQuotientMap_epi (m : ℕ) : Epi (colTruncQuotientMap B m) :=
  HomologicalComplex.epi_of_epi_f _ (fun n => by
    rw [colTruncQuotientMap_f]; infer_instance)

/-- **The inclusion followed by the quotient projection is zero.**
Degreewise on the `(p, q)` summand: for `p ≤ m` the source column is zero
(`colTruncInclX B m p = 0`), and for `p ≥ m+1` the target `p = m` summand
receives nothing (`ιTotal_colTruncQuotientMapf_ne`, since `p ≠ m`). -/
-- acyclic assembly infra (column filtration)
lemma colTruncInclTot_comp_colTruncQuotientMap (m : ℕ) :
    colTruncInclTot B m ≫ colTruncQuotientMap B m = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  rw [comp_zero, ← Category.assoc, ιTotal_colTruncInclTot]
  by_cases h : m + 1 ≤ p
  · rw [Category.assoc, colTruncQuotientMap_f,
      ιTotal_colTruncQuotientMapf_ne B (by omega : p ≠ m) hpq, comp_zero]
  · rw [colTruncInclX_eq_zero B (by omega), HomologicalComplex.zero_f, zero_comp,
      zero_comp]

/-- **The column-filtration short complex.**
The short complex of cochain complexes
`0 → Tot(colTruncGE B (m+1)) → Tot(colTruncGE B m) → R_m → 0`,
with `f := colTruncInclTot B m` the inclusion of the columns `≥ m+1` and
`g := colTruncQuotientMap B m` the projection onto the `p = m` column
(`R_m = colTruncQuotient B m`).  The `zero` field holds because the `p = m`
summand of the middle term receives nothing from `colTruncGE B (m+1)`, all of
whose columns are `> m`. -/
-- acyclic assembly infra (column filtration)
noncomputable def colTruncSES (m : ℕ) :
    CategoryTheory.ShortComplex (CochainComplex (ModuleCat k) ℕ) where
  X₁ := (colTruncGE B (m + 1)).total (ComplexShape.up ℕ)
  X₂ := (colTruncGE B m).total (ComplexShape.up ℕ)
  X₃ := colTruncQuotient B m
  f := colTruncInclTot B m
  g := colTruncQuotientMap B m
  zero := colTruncInclTot_comp_colTruncQuotientMap B m

/-- Degreewise the inclusion into the total complex is a monomorphism
(`mono_colTruncInclTot` transported through the exact functor `eval`). -/
-- acyclic assembly infra (column filtration)
instance mono_colTruncInclTot_f (m n : ℕ) :
    Mono ((colTruncInclTot B m).f n) := by
  have := mono_colTruncInclTot B m
  exact (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) n).map_mono
    (colTruncInclTot B m)

/-- Degreewise the quotient projection is an epimorphism (it is a split epi). -/
-- acyclic assembly infra (column filtration)
instance epi_colTruncQuotientMap_f (m n : ℕ) :
    Epi ((colTruncQuotientMap B m).f n) := by
  rw [colTruncQuotientMap_f]; infer_instance

/-- On columns `p ≥ m+1` the per-column retraction `colTruncRetrX` is a two-sided
inverse of the inclusion `colTruncInclX` (both truncations agree with `B.X p`
there), so `retr ≫ incl = 𝟙` on the `p`-column of `colTruncGE B m`. -/
-- acyclic assembly infra (column filtration)
lemma colTruncRetrX_comp_colTruncInclX {m p : ℕ} (h : m + 1 ≤ p) :
    colTruncRetrX B m p ≫ colTruncInclX B m p = 𝟙 ((colTruncGE B m).X p) := by
  rw [colTruncRetrX, dite_eq_left h, colTruncInclX_eq_of_le B h]
  simp

/-- **Degreewise total retraction** of `colTruncInclTot`. -/
-- acyclic assembly infra (column filtration)
noncomputable def colTruncRetrTotf (m n : ℕ) :
    ((colTruncGE B m).total (ComplexShape.up ℕ)).X n ⟶
      ((colTruncGE B (m + 1)).total (ComplexShape.up ℕ)).X n :=
  GradedObject.mapMap
    (show (colTruncGE B m).toGradedObject ⟶ (colTruncGE B (m + 1)).toGradedObject from
      fun x => (colTruncRetrX B m x.1).f x.2)
    (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)) n

/-- Value of the total retraction on the `(p, q)` summand. -/
-- acyclic assembly infra (column filtration)
@[reassoc]
lemma ιTotal_colTruncRetrTotf (m p q n : ℕ)
    (h : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ) (p, q) = n) :
    (colTruncGE B m).ιTotal (ComplexShape.up ℕ) p q n h ≫ colTruncRetrTotf B m n =
      (colTruncRetrX B m p).f q ≫
        (colTruncGE B (m + 1)).ιTotal (ComplexShape.up ℕ) p q n h := by
  rw [colTruncRetrTotf]
  exact GradedObject.ι_mapMap ..

/-- The total retraction splits the total inclusion (`f ≫ r = 𝟙`). -/
-- acyclic assembly infra (column filtration)
lemma colTruncInclTot_comp_colTruncRetrTotf (m n : ℕ) :
    (colTruncInclTot B m).f n ≫ colTruncRetrTotf B m n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  rw [comp_id, ← Category.assoc, ιTotal_colTruncInclTot, Category.assoc,
    ιTotal_colTruncRetrTotf, ← HomologicalComplex.comp_f_assoc,
    colTruncInclX_comp_colTruncRetrX, HomologicalComplex.id_f, Category.id_comp]

/-- The complementary split relation `r ≫ f + g ≫ s = 𝟙` of the degreewise
column decomposition. -/
-- acyclic assembly infra (column filtration)
lemma colTruncSES_split_id (m n : ℕ) :
    colTruncRetrTotf B m n ≫ (colTruncInclTot B m).f n +
        (colTruncQuotientMap B m).f n ≫ colTruncQuotientSectionf B m n =
      𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  have hpq' : p + q = n := h
  rw [comp_id, Preadditive.comp_add]
  by_cases hpm : p < m
  · have hz : Limits.IsZero (((colTruncGE B m).X p).X q) :=
      (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) q).map_isZero
        (isZero_colTruncGE_X B hpm)
    exact hz.eq_of_src _ _
  · push Not at hpm
    rw [← Category.assoc, ιTotal_colTruncRetrTotf, Category.assoc,
      ιTotal_colTruncInclTot, ← HomologicalComplex.comp_f_assoc]
    by_cases hpe : p = m
    · subst hpe
      rw [colTruncRetrX, dite_eq_right (by omega), zero_comp, HomologicalComplex.zero_f,
        zero_comp, zero_add]
      have hmn : p ≤ n := by omega
      have hq : q = n - p := by omega
      subst hq
      have hpi : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          (ComplexShape.up ℕ) (p, n - p) = n := h
      rw [colTruncQuotientMap_f, ← Category.assoc, ιTotal_colTruncQuotientMapf B hmn hpi,
        colTruncQuotientSectionf, dite_eq_left hmn]
      simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc,
        smul_smul, Int.units_mul_self, one_smul]
      rw [Iso.inv_hom_id_assoc, ← HomologicalComplex.comp_f_assoc, Iso.hom_inv_id,
        HomologicalComplex.id_f, Category.id_comp]
    · rw [colTruncRetrX_comp_colTruncInclX B (by omega), HomologicalComplex.id_f,
        Category.id_comp, colTruncQuotientMap_f, ← Category.assoc,
        ιTotal_colTruncQuotientMapf_ne B hpe h, zero_comp, add_zero]

/-- **Degreewise splitting** of the column-filtration short complex. -/
-- acyclic assembly infra (column filtration)
noncomputable def colTruncSESMapEvalSplitting (m n : ℕ) :
    ((colTruncSES B m).map
      (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) n)).Splitting where
  r := colTruncRetrTotf B m n
  s := colTruncQuotientSectionf B m n
  f_r := colTruncInclTot_comp_colTruncRetrTotf B m n
  s_g := colTruncQuotientSectionf_comp B m n
  id := colTruncSES_split_id B m n

/-- **Degreewise exactness of the column-filtration short complex.**
In each total degree `n` this is the split short exact sequence of the total
object's biproduct/complement decomposition
`0 → ⨁_{p ≥ m+1} → ⨁_{p ≥ m} → (p = m summand) → 0`:
the inclusion `colTruncInclTot` is the coproduct injection of the columns
`p ≥ m+1`, and `colTruncQuotientMap` is the complementary projection onto the
`p = m` column, so the middle homology vanishes.

Proof deferred to child
`foundations-8-3-4-1-3-3-1-2-3-1-1-1-1-3-2-1-1-2-1-2-3-1`. -/
-- acyclic assembly infra (column filtration)
lemma colTruncSES_map_eval_exact (m n : ℕ) :
    ((colTruncSES B m).map
      (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) n)).Exact :=
  (colTruncSESMapEvalSplitting B m n).exact

/-- **The column-filtration short complex is short exact.**
Reduced degreewise (`shortExact_of_degreewise_shortExact`) to the split
biproduct short exact sequence in each total degree: `mono f` and `epi g` are
discharged from `mono_colTruncInclTot_f` / `epi_colTruncQuotientMap_f`, and the
middle exactness is `colTruncSES_map_eval_exact`. -/
-- acyclic assembly infra (column filtration)
theorem colTruncSES_shortExact (m : ℕ) : (colTruncSES B m).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact
    { exact := colTruncSES_map_eval_exact B m n
      mono_f := by
        change Mono ((colTruncInclTot B m).f n); infer_instance
      epi_g := by
        change Epi ((colTruncQuotientMap B m).f n); infer_instance }

/-- **Acyclicity of the reindexed single-row complex.**
The reindexed single row `colTruncQuotient B m = (B.X m).extend (colEmb m)` is
acyclic whenever the row `B.X m` is acyclic.  The embedding `colEmb m` (`i ↦ i + m`)
is injective, so `extend` preserves the homology objects in the image degrees and
is zero elsewhere; acyclicity of `B.X m` therefore transports through the reindex.
Reuses Mathlib's `HomologicalComplex.extend_exactAt` /
`HomologicalComplex.extend_exactAt_iff`. -/
-- acyclic assembly infra (column filtration)
theorem colTruncQuotient_acyclic (m : ℕ) (hrow : (B.X m).Acyclic) :
    (colTruncQuotient B m).Acyclic := by
  intro n
  by_cases h : m ≤ n
  · -- `n = (n - m) + m = (colEmb m).f (n - m)` lies in the image.
    have hj' : (colEmb m).f (n - m) = n := by
      simp only [colEmb, ComplexShape.embeddingUp'Add_f]; omega
    rw [colTruncQuotient, (B.X m).extend_exactAt_iff (colEmb m) hj']
    exact hrow (n - m)
  · -- `n < m`: `n` is not in the image of `colEmb m` (`i ↦ i + m ≥ m > n`).
    apply (B.X m).extend_exactAt (colEmb m) n
    intro i hi
    simp only [colEmb, ComplexShape.embeddingUp'Add_f] at hi
    omega

/-- **Base case of the column-filtration induction.**  In total degree `n` the
total complex of `colTruncGE B m` vanishes whenever `n < m`: every contributing
`(p, q)` has `p ≤ p + q = n < m`, so the surviving column `(colTruncGE B m).X p`
is zero (`isZero_colTruncGE_X`), hence so is the summand `((·).X p).X q`. -/
-- acyclic assembly infra (column filtration)
lemma isZero_colTruncGE_total_X {m n : ℕ} (h : n < m) :
    Limits.IsZero (((colTruncGE B m).total (ComplexShape.up ℕ)).X n) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  have hpqn : p + q = n := hpq
  have hz : Limits.IsZero (((colTruncGE B m).X p).X q) :=
    (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) q).map_isZero
      (isZero_colTruncGE_X B (by omega))
  rw [Category.comp_id, Limits.comp_zero]
  exact hz.eq_of_src _ _

/-- **`colTruncGE B 0 ≅ B`.**  Truncating onto the columns `p ≥ 0` keeps every
column, so the degreewise comparison isos `colTruncGEXIso` assemble into a
bicomplex isomorphism (compatibility with the outer differential is exactly
`colTruncGE_d_eq`). -/
-- acyclic assembly infra (column filtration)
noncomputable def colTruncGEZeroIso : colTruncGE B 0 ≅ B :=
  HomologicalComplex.Hom.isoOfComponents (fun p => colTruncGEXIso B (Nat.zero_le p))
    (fun p q _ => by
      rw [colTruncGE_d_eq B (Nat.zero_le p) (Nat.zero_le q)]
      simp)

/-- **Core acyclic-assembly lemma (L3).**
A first-quadrant `(up ℕ, up ℕ)`-bicomplex `B` of `k`-modules whose every row
complex `B.X p` is acyclic (exact in every inner degree) has an acyclic total
complex.  Because the shape is `(up ℕ, up ℕ)` the bicomplex is automatically
bounded below in both directions (first quadrant), so in each total degree only
finitely many `(p, q)` contribute and the two-column spectral sequence collapses.

This is the mathematical heart of the acyclic-assembly / spectral-collapse
argument, isolated as a self-contained statement so the plumbing that reduces
`quasiIso_of_rowwise_quasiIso` to it (building the augmented bicomplex whose
rows are the homotopy cofibers of the augmentations `ν p`) can consume it.

Proof deferred to child
`foundations-8-3-4-1-3-3-1-2-3-1-1-1-1-3-2-1-1-2`. -/
theorem total_acyclic_of_rows_acyclic
    (B : HomologicalComplex₂ (ModuleCat k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [B.HasTotal (ComplexShape.up ℕ)]
    (hrows : ∀ p, (B.X p).Acyclic) :
    (B.total (ComplexShape.up ℕ)).Acyclic := by
  intro n
  -- Finite downward induction on `m` from `m = n + 2` (where the total complex
  -- vanishes in degree `n`) down to `m = 0` (where it agrees with `B`).
  have key : ∀ d : ℕ, ((colTruncGE B (n + 2 - d)).total (ComplexShape.up ℕ)).ExactAt n := by
    intro d
    induction d with
    | zero =>
      exact HomologicalComplex.ExactAt.of_isZero (isZero_colTruncGE_total_X B (by omega))
    | succ d ih =>
      by_cases hd : n + 2 - (d + 1) = n + 2 - d
      · rw [hd]; exact ih
      · set m := n + 2 - (d + 1) with hm
        have hstep : m + 1 = n + 2 - d := by omega
        have h1 : ((colTruncGE B (m + 1)).total (ComplexShape.up ℕ)).ExactAt n := by
          rw [hstep]; exact ih
        have h3 : (colTruncQuotient B m).ExactAt n :=
          colTruncQuotient_acyclic B m (hrows m) n
        exact (colTruncSES_shortExact B m).exactAt_X₂ n h1 h3
  -- Specialise to `d = n + 2`, i.e. `m = 0`, and transport along `colTruncGE B 0 ≅ B`.
  have h0 : ((colTruncGE B 0).total (ComplexShape.up ℕ)).ExactAt n := by
    have := key (n + 2); simpa using this
  exact h0.of_iso (HomologicalComplex₂.total.mapIso (colTruncGEZeroIso B) (ComplexShape.up ℕ))

/-! ### Augmented row complexes and the augmented bicomplex `D⁺`

Sound infrastructure for the endgame of `quasiIso_of_rowwise_quasiIso` (child
task `...-3-3-4-1-1`).  For each outer index `p` we build the GENUINE augmented
row complex `A_p` with `A_p.X 0 = K.X p`, `A_p.X (q+1) = (D.X p).X q`, whose
first differential is the augmentation `ν p` and whose higher differentials are
those of the row `D.X p`.  No degree is amputated (unlike a mapping cone over
`up ℕ`), so `A_p` is acyclic iff `ν p` is a quasi-iso.  The rows are assembled
into a first-quadrant bicomplex `D⁺` whose outer differentials come from `K.d`
in degree 0 and from `D`'s outer differentials in degrees `≥ 1`; assembling the
outer differentials needs the coherence squares
`ν p ≫ D.d p (p+1) = (single 0).map (K.d p (p+1)) ≫ ν (p+1)`, taken as an
explicit hypothesis `hcoh` (a faithful strengthening of the helper lemma — the
cochains-resolution augmentation IS a bicomplex morphism, so it holds in the
application).
-/

section Augmented

-- Pin the module-object universe to an explicit parameter `v` so the
-- `Limits.kernel`/`Abelian`-flavoured definitions below (notably
-- `augmentedTotalSES`) stay universe-polymorphic instead of being silently
-- specialised to universe `0` by eager instance-universe unification.
variable
  (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
  (K : CochainComplex (ModuleCat.{v} k) ℕ)

/-- Objects of the augmented row `A_p`: `K.X p` in degree `0`, and `(D.X p).X q`
in degree `q+1`. -/
-- augmented-row infra (endgame of `quasiIso_of_rowwise_quasiIso`)
@[implicit_reducible] def augmentedRowX (p : ℕ) : ℕ → ModuleCat k
  | 0 => K.X p
  | (q + 1) => (D.X p).X q

/-- Differentials of the augmented row `A_p`: the augmentation `ν p` in degree
`0 ⟶ 1`, and the row differential `(D.X p).d q (q+1)` in degree `q+1 ⟶ q+2`. -/
-- augmented-row infra (endgame of `quasiIso_of_rowwise_quasiIso`)
@[implicit_reducible] noncomputable def augmentedRowd (p : ℕ)
    (νp : (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶ D.X p) :
    (n : ℕ) → augmentedRowX D K p n ⟶ augmentedRowX D K p (n + 1)
  | 0 => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X p)).inv ≫ νp.f 0
  | (q + 1) => (D.X p).d q (q + 1)

/-- The augmented row differentials square to zero: from `d_comp_d` of the row
`D.X p` in positive degrees, and from `ν p` being a chain map out of
`single 0` (whose own differential vanishes) in degree `0`. -/
-- augmented-row infra (endgame of `quasiIso_of_rowwise_quasiIso`)
lemma augmentedRowd_comp (p : ℕ)
    (νp : (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶ D.X p) :
    ∀ n, augmentedRowd D K p νp n ≫ augmentedRowd D K p νp (n + 1) = 0 := by
  rintro (_ | q)
  · change ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X p)).inv ≫ νp.f 0) ≫
        (D.X p).d 0 1 = 0
    rw [Category.assoc, νp.comm 0 1, HomologicalComplex.single_obj_d,
      Limits.zero_comp, Limits.comp_zero]
  · change (D.X p).d q (q + 1) ≫ (D.X p).d (q + 1) (q + 2) = 0
    exact (D.X p).d_comp_d q (q + 1) (q + 2)

/-- **Augmented row complex `A_p`.**  `A_p.X 0 = K.X p`,
`A_p.X (q+1) = (D.X p).X q`, with the augmentation `ν p` as first differential
and the row's own differentials thereafter. -/
-- augmented-row infra (endgame of `quasiIso_of_rowwise_quasiIso`)
@[implicit_reducible] noncomputable def augmentedRow (p : ℕ)
    (νp : (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶ D.X p) :
    CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (augmentedRowX D K p) (augmentedRowd D K p νp) (augmentedRowd_comp D K p νp)

@[simp] lemma augmentedRow_X (p : ℕ) (νp) (n : ℕ) :
    (augmentedRow D K p νp).X n = augmentedRowX D K p n := rfl

lemma augmentedRow_d_succ (p : ℕ) (νp) (n : ℕ) :
    (augmentedRow D K p νp).d n (n + 1) = augmentedRowd D K p νp n :=
  CochainComplex.of_d _ _ n

/-! ### Acyclicity of the augmented row `A_p`

The augmented row `A_p : K.X p → D^{p,0} → D^{p,1} → ⋯` is a resolution of
`K.X p` exactly when the augmentation `ν p` is a quasi-isomorphism.  Concretely
(no degree amputation), `A_p` is exact at every degree iff `ν p` is a
quasi-iso, which we verify degreewise:

* degree `0`: `H⁰(A_p) = ker(augmentation) = 0`, i.e. injectivity of `ν p` on
  `H⁰` (the augmentation is mono onto cycles);
* degree `1`: `im(augmentation) = ker((D.X p).d 0 1) = H⁰(D.X p)`, i.e. `ν p`
  is surjective on `H⁰`;
* degree `q+2`: `H^{q+2}(A_p) = H^{q+1}(D.X p) = 0`, i.e. `D.X p` is acyclic in
  positive degrees.

The forward direction (`QuasiIso (ν p) ⇒ Acyclic`) is the one consumed by the
parent endgame `quasiIso_of_rowwise_quasiIso`.  It is reduced here to the three
strictly-smaller degreewise exactness obligations. -/

/-- Degree-0 exactness of the augmented row: the augmentation is a monomorphism
onto cycles (`H⁰(A_p) = 0`), a consequence of `ν p` being a quasi-iso. -/
-- blueprint.tex foundations (augmented-row resolution, endgame of
-- `quasiIso_of_rowwise_quasiIso`); degreewise sub-obligation
lemma augmentedRow_exactAt_zero (p : ℕ)
    (νp : (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶ D.X p)
    [QuasiIso νp] :
    (augmentedRow D K p νp).ExactAt 0 := by
  -- Grab the (always-mono) cycles inclusion of `D.X p` up front: later local
  -- `haveI`s in this proof perturb `HasHomology` instance resolution, so we
  -- capture this instance before introducing them.
  have hiCyc : Mono ((D.X p).iCycles 0) := inferInstance
  -- `ExactAt 0` for a `up ℕ`-complex reduces to `Mono (d 0 1)`: at degree `0`
  -- there is no incoming differential (`d 0 0 = 0`), so the homology at `0` is
  -- the kernel of the outgoing differential `d 0 1 = augmentation`.
  rw [(augmentedRow D K p νp).exactAt_iff' 0 0 1 (by simp) (by simp),
    ShortComplex.exact_iff_mono _ (by
      simp only [HomologicalComplex.shortComplexFunctor'_obj_f]
      exact (augmentedRow D K p νp).shape 0 0 (by simp))]
  -- `sc'.g = d 0 1`; rewrite the goal to `Mono` of the augmentation differential.
  change Mono ((augmentedRow D K p νp).d 0 1)
  -- The augmentation differential factors as an iso, then `cyclesMap νp 0`,
  -- then the (mono) cycles inclusion of `D.X p`.
  have hd : (augmentedRow D K p νp).d 0 1 =
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 (K.X p)).inv ≫
        HomologicalComplex.cyclesMap νp 0 ≫ (D.X p).iCycles 0 := by
    rw [HomologicalComplex.cyclesMap_i,
      HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc,
      augmentedRow_d_succ]
    rfl
  rw [hd]
  -- `cyclesMap νp 0` is mono because `homologyMap νp 0` is iso (`QuasiIso`) and
  -- both `homologyπ`'s are iso (no incoming differentials at degree `0`).
  have hπL : IsIso ((D.X p).homologyπ 0) := (D.X p).isIso_homologyπ 0 0 (by simp) (by simp)
  have hhom : IsIso (HomologicalComplex.homologyMap νp 0) := inferInstance
  have hmono : Mono (HomologicalComplex.cyclesMap νp 0) := by
    have hnat := HomologicalComplex.homologyπ_naturality νp 0
    have : Mono (HomologicalComplex.cyclesMap νp 0 ≫ (D.X p).homologyπ 0) := by
      rw [← hnat]; infer_instance
    exact mono_of_mono _ ((D.X p).homologyπ 0)
  exact mono_comp' inferInstance (mono_comp' hmono hiCyc)

/-- Degree-1 exactness of the augmented row: `im(augmentation) = ker((D.X p).d 0 1)`,
i.e. the augmentation surjects onto `H⁰(D.X p)`, a consequence of `ν p` being a
quasi-iso. -/
-- blueprint.tex foundations (augmented-row resolution, endgame of
-- `quasiIso_of_rowwise_quasiIso`); degreewise sub-obligation
lemma augmentedRow_exactAt_one (p : ℕ)
    (νp : (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶ D.X p)
    [QuasiIso νp] :
    (augmentedRow D K p νp).ExactAt 1 := by
  -- The augmentation `ν p`, viewed as a "cycle" of `D.X p` in inner-degree `0`.
  set φ : (K.X p) ⟶ (D.X p).X 0 :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X p)).inv ≫ νp.f 0
    with hφ_def
  have hφ : φ ≫ (D.X p).d 0 1 = 0 := augmentedRowd_comp D K p νp 0
  -- `homologyMap νp 0` is an iso by `QuasiIso`.
  have hhom : IsIso (HomologicalComplex.homologyMap νp 0) := by
    rw [← quasiIsoAt_iff_isIso_homologyMap]; infer_instance
  -- Hence `cyclesMap νp 0` is an iso: at degree `0` of a `ℕ`-cochain complex the
  -- canonical map `homologyπ` is an iso (no incoming differential).
  have hcyc : IsIso (HomologicalComplex.cyclesMap νp 0) := by
    have h := CochainComplex.isoHomologyπ₀_inv_naturality (φ := νp)
    have key :
        (CochainComplex.isoHomologyπ₀
          ((HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj (K.X p))).hom ≫
            HomologicalComplex.homologyMap νp 0 ≫
              (CochainComplex.isoHomologyπ₀ (D.X p)).inv
          = HomologicalComplex.cyclesMap νp 0 := by
      rw [h, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rw [← key]; infer_instance
  -- So `liftCycles φ` is an iso, since it equals `singleObjCyclesSelfIso.inv ≫ cyclesMap νp 0`.
  have hlift : (D.X p).liftCycles φ 1 (by simp) hφ =
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 (K.X p)).inv ≫
        HomologicalComplex.cyclesMap νp 0 := by
    apply (cancel_mono ((D.X p).iCycles 0)).1
    rw [HomologicalComplex.liftCycles_i, Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc]
  have hiso : IsIso ((D.X p).liftCycles φ 1 (by simp) hφ) := by
    rw [hlift]; infer_instance
  -- `isIso_liftCycles_iff` yields exactness of `K.X p → (D.X p).X 0 → (D.X p).X 1`.
  have hExact : (ShortComplex.mk φ ((D.X p).d 0 1) hφ).Exact :=
    ((CochainComplex.isIso_liftCycles_iff (D.X p) φ hφ).mp hiso).1
  -- Transport across the (identity) iso of short complexes to `A_p.sc' 0 1 2`.
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
  refine ShortComplex.exact_of_iso ?_ hExact
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · change φ ≫ 𝟙 _ = (augmentedRow D K p νp).d 0 1 ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id, augmentedRow_d_succ, hφ_def]
    rfl
  · change (D.X p).d 0 1 ≫ 𝟙 _ = (augmentedRow D K p νp).d 1 2 ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id, augmentedRow_d_succ]
    rfl

/-- Positive-degree (`≥ 2`) exactness of the augmented row: `H^{q+2}(A_p) =
H^{q+1}(D.X p) = 0`, i.e. `D.X p` is acyclic in positive inner degrees, a
consequence of `ν p` being a quasi-iso. -/
-- blueprint.tex foundations (augmented-row resolution, endgame of
-- `quasiIso_of_rowwise_quasiIso`); degreewise sub-obligation
lemma augmentedRow_exactAt_add_two (p : ℕ)
    (νp : (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶ D.X p)
    [QuasiIso νp] (q : ℕ) :
    (augmentedRow D K p νp).ExactAt (q + 2) := by
  -- `A_p.ExactAt (q+2)` is the exactness of the short complex
  -- `(D.X p).X q → (D.X p).X (q+1) → (D.X p).X (q+2)`, which is exactly the
  -- short complex of `D.X p` at inner degree `q+1`.
  have hDX : (D.X p).ExactAt (q + 1) := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    -- `QuasiIso νp` ⇒ `homologyMap νp (q+1)` is an iso.
    have hiso : IsIso (HomologicalComplex.homologyMap νp (q + 1)) := by
      have h := (inferInstance : QuasiIsoAt νp (q + 1))
      rwa [quasiIsoAt_iff_isIso_homologyMap] at h
    -- the domain `single 0` has zero homology in degrees `≥ 1`.
    have hsrc :
        IsZero (((HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj
          (K.X p)).homology (q + 1)) :=
      HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℕ) 0 (K.X p) (q + 1)
        (by simp)
    exact hsrc.of_iso (asIso (HomologicalComplex.homologyMap νp (q + 1))).symm
  -- transfer exactness via the tautological short-complex iso on the reindex.
  rw [HomologicalComplex.exactAt_iff' _ (q + 1) (q + 2) (q + 3) (by simp) (by simp)]
  rw [HomologicalComplex.exactAt_iff' _ q (q + 1) (q + 2) (by simp) (by simp)] at hDX
  have e : (D.X p).sc' q (q + 1) (q + 2) ≅
      (augmentedRow D K p νp).sc' (q + 1) (q + 2) (q + 3) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        simp only [Iso.refl_hom]
        exact augmentedRow_d_succ D K p νp (q + 1))
      (by
        simp only [Iso.refl_hom]
        exact augmentedRow_d_succ D K p νp (q + 2))
  exact ShortComplex.exact_of_iso e hDX

/-- **Acyclicity of the augmented row `A_p` from a quasi-iso augmentation.**
If the augmentation `ν p : (single 0).obj (K.X p) ⟶ D.X p` is a quasi-iso, then
the genuine augmented row `A_p` (with `K.X p` in the extra degree `0`, so no
cone amputation) is acyclic.  This is the direction consumed by the endgame of
`quasiIso_of_rowwise_quasiIso`.  Reduced degreewise to the three exactness
lemmas above. -/
-- blueprint.tex foundations (augmented-row resolution, endgame of
-- `quasiIso_of_rowwise_quasiIso`)
lemma augmentedRow_acyclic_of_quasiIso (p : ℕ)
    (νp : (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶ D.X p)
    [QuasiIso νp] :
    (augmentedRow D K p νp).Acyclic := by
  rw [HomologicalComplex.acyclic_iff]
  rintro (_ | _ | q)
  · exact augmentedRow_exactAt_zero D K p νp
  · exact augmentedRow_exactAt_one D K p νp
  · exact augmentedRow_exactAt_add_two D K p νp q

variable
  (νp : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
    D.X p)

/-- Degreewise components of the outer differential `A_p ⟶ A_{p+1}` of `D⁺`:
`K.d p (p+1)` in degree `0`, and `(D.d p (p+1)).f q` in degree `q+1`. -/
-- augmented-row infra (endgame of `quasiIso_of_rowwise_quasiIso`)
@[implicit_reducible] noncomputable def augmentedBicomplexf (p : ℕ) :
    (n : ℕ) → augmentedRowX D K p n ⟶ augmentedRowX D K (p + 1) n
  | 0 => K.d p (p + 1)
  | (q + 1) => (D.d p (p + 1)).f q

/-- The outer-differential components commute with the augmented-row
differentials.  In degree `0` this is the coherence square `hcoh`; in positive
degrees it is the chain-map naturality of the outer differential `D.d p (p+1)`. -/
-- augmented-row infra (endgame of `quasiIso_of_rowwise_quasiIso`)
lemma augmentedBicomplexf_comm
    (hcoh : ∀ p, νp p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        νp (p + 1)) (p : ℕ) :
    ∀ i, augmentedBicomplexf D K p i ≫ (augmentedRow D K (p + 1) (νp (p + 1))).d i (i + 1) =
      (augmentedRow D K p (νp p)).d i (i + 1) ≫ augmentedBicomplexf D K p (i + 1) := by
  rintro (_ | q)
  · -- degree 0 : coherence square
    rw [augmentedRow_d_succ, augmentedRow_d_succ]
    change K.d p (p + 1) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X (p + 1))).inv ≫
          (νp (p + 1)).f 0 =
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X p)).inv ≫ (νp p).f 0) ≫
        (D.d p (p + 1)).f 0
    have hc := congrArg
      (fun φ : (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
          D.X (p + 1) => HomologicalComplex.Hom.f φ 0) (hcoh p)
    simp only [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self] at hc
    rw [Category.assoc, hc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · -- positive degree : naturality of `D.d p (p+1)`
    rw [augmentedRow_d_succ, augmentedRow_d_succ]
    dsimp only [augmentedRow_X, augmentedRowX, augmentedRowd, augmentedBicomplexf]
    exact (D.d p (p + 1)).comm q (q + 1)

/-- The outer differential `A_p ⟶ A_{p+1}` of the augmented bicomplex `D⁺`. -/
-- augmented-row infra (endgame of `quasiIso_of_rowwise_quasiIso`)
@[implicit_reducible] noncomputable def augmentedBicomplexHom
    (hcoh : ∀ p, νp p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        νp (p + 1)) (p : ℕ) :
    augmentedRow D K p (νp p) ⟶ augmentedRow D K (p + 1) (νp (p + 1)) where
  -- v4.37.0-rc1 bump: mathlib made `CochainComplex.ofHom` a `to_dual`-generated dual of
  -- `ChainComplex.ofHom`, which flips the direction convention of its component function; build
  -- the cochain map directly from the structure instead (convention-proof, `.f n` stays `rfl`).
  f := augmentedBicomplexf D K p
  comm' := by
    rintro i j (rfl : i + 1 = j)
    exact augmentedBicomplexf_comm D K νp hcoh p i

@[simp] lemma augmentedBicomplexHom_f
    (hcoh : ∀ p, νp p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        νp (p + 1)) (p n : ℕ) :
    (augmentedBicomplexHom D K νp hcoh p).f n = augmentedBicomplexf D K p n := rfl

/-- The outer differentials of `D⁺` compose to zero (checked degreewise from
`K.d_comp_d` in degree `0` and `(D.d _ _).f`-naturality / `D.d_comp_d` in
positive degrees). -/
-- augmented-row infra (endgame of `quasiIso_of_rowwise_quasiIso`)
lemma augmentedBicomplex_dcomp
    (hcoh : ∀ p, νp p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        νp (p + 1)) (p : ℕ) :
    augmentedBicomplexHom D K νp hcoh p ≫ augmentedBicomplexHom D K νp hcoh (p + 1) = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, augmentedBicomplexHom_f, augmentedBicomplexHom_f,
    HomologicalComplex.zero_f]
  cases n with
  | zero =>
    change K.d p (p + 1) ≫ K.d (p + 1) (p + 2) = 0
    exact K.d_comp_d p (p + 1) (p + 2)
  | succ q =>
    change (D.d p (p + 1)).f q ≫ (D.d (p + 1) (p + 2)).f q = 0
    rw [← HomologicalComplex.comp_f, D.d_comp_d p (p + 1) (p + 2), HomologicalComplex.zero_f]

/-- **Augmented bicomplex `D⁺`.**  A first-quadrant `(up ℕ, up ℕ)`-bicomplex
whose row `D⁺.X p` is the augmented row complex `A_p`, with outer differentials
assembled from `K.d` (degree 0) and `D`'s outer differentials (degrees `≥ 1`)
via the coherence squares `hcoh`. -/
-- augmented-row infra (endgame of `quasiIso_of_rowwise_quasiIso`)
@[implicit_reducible] noncomputable def augmentedBicomplex
    (hcoh : ∀ p, νp p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        νp (p + 1)) :
    HomologicalComplex₂ (ModuleCat k) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  CochainComplex.of (fun p => augmentedRow D K p (νp p))
    (fun p => augmentedBicomplexHom D K νp hcoh p)
    (fun p => augmentedBicomplex_dcomp D K νp hcoh p)

@[simp] lemma augmentedBicomplex_X (hcoh) (p : ℕ) :
    (augmentedBicomplex D K νp hcoh).X p = augmentedRow D K p (νp p) := rfl

/-- `HasTotal (up ℕ)` for `D⁺`.  As `D⁺` is a `(up ℕ, up ℕ)`-bicomplex of
`k`-modules (a cocomplete abelian category), every total degree's coproduct
exists (mirrors the `colTruncGE` `HasTotal` instance above). -/
-- augmented-row infra (endgame of `quasiIso_of_rowwise_quasiIso`)
instance (hcoh) : (augmentedBicomplex D K νp hcoh).HasTotal (ComplexShape.up ℕ) :=
  fun _ => inferInstance

/-! ### Degreewise summand structure of the augmented total complex

The augmented row `A_p = augmentedRow D K p (νp p)` has `A_p.X 0 = K.X p` and
`A_p.X (q+1) = (D.X p).X q`.  Hence in total degree `n`, the coproduct
`((augmentedBicomplex D K νp hcoh).total (up ℕ)).X n = ⨁_{p+i=n} A_p.X i`
splits into:

* the `i = 0` slots, which force `p = n`, contributing exactly `K.X n`; and
* the `i = q+1` slots with `p + q = n - 1`, contributing `(D.X p).X q`, i.e. the
  summands of `(D.total (up ℕ)).X (n-1)`.

Thus `D⁺.total` places `K` in the *same* total degrees as `D.total` (no
amputation): in positive degree `n = m+1` we get
`(D⁺.total).X (m+1) ≅ K.X (m+1) ⊞ (D.total).X m`, and in degree `0` the boundary
case `(D⁺.total).X 0 ≅ K.X 0` (there being no `i = q+1` slot with `p + q = -1`).

These isos are the degreewise input to the complex-level identification child
(`...-4-2`), which glues them into `D⁺.total ≅ cone(e)`-style comparison.
-/

/-- **Degreewise summand iso for the augmented total, positive degree.**
In total degree `m+1`, the augmented total complex splits as the augmentation
object `K.X (m+1)` (the `i = 0`, `p = m+1` slot) biproduct the corresponding
degree of `D.total` (the `i = q+1`, `p + q = m` slots).  Directly consumable by
the complex-level identification child. -/
-- blueprint.tex foundations (augmented-row resolution, endgame of
-- `quasiIso_of_rowwise_quasiIso`); degreewise summand structure of `D⁺.total`
noncomputable def augmentedTotalXIsoSucc [D.HasTotal (ComplexShape.up ℕ)]
    (hcoh : ∀ p, νp p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        νp (p + 1))
    (m : ℕ) :
    ((augmentedBicomplex D K νp hcoh).total (ComplexShape.up ℕ)).X (m + 1) ≅
      K.X (m + 1) ⊞ (D.total (ComplexShape.up ℕ)).X m where
  hom := (augmentedBicomplex D K νp hcoh).totalDesc (i₁₂ := m + 1)
    (fun p i => match i with
      | 0 => fun (_ : p + 0 = m + 1) =>
          eqToHom (show ((augmentedBicomplex D K νp hcoh).X p).X 0 = K.X (m + 1) by
            obtain rfl : p = m + 1 := by omega
            rfl) ≫ Limits.biprod.inl
      | (q + 1) => fun (hpi : p + (q + 1) = m + 1) =>
          eqToHom (show ((augmentedBicomplex D K νp hcoh).X p).X (q + 1) = (D.X p).X q from rfl) ≫
            D.ιTotal (ComplexShape.up ℕ) p q m (by
              have h : p + (q + 1) = m + 1 := hpi; change p + q = m; omega) ≫
            Limits.biprod.inr)
  inv := Limits.biprod.desc
    (eqToHom (show K.X (m + 1) = ((augmentedBicomplex D K νp hcoh).X (m + 1)).X 0 from rfl) ≫
      (augmentedBicomplex D K νp hcoh).ιTotal (ComplexShape.up ℕ) (m + 1) 0 (m + 1)
        (by change (m + 1) + 0 = m + 1; rfl))
    (D.totalDesc (i₁₂ := m) (fun p q (hpq : p + q = m) =>
      eqToHom (show (D.X p).X q = ((augmentedBicomplex D K νp hcoh).X p).X (q + 1) from rfl) ≫
      (augmentedBicomplex D K νp hcoh).ιTotal (ComplexShape.up ℕ) p (q + 1) (m + 1)
        (by have h : p + q = m := hpq; change p + (q + 1) = m + 1; omega)))
  hom_inv_id := by
    apply HomologicalComplex₂.total.hom_ext
    rintro p (_ | q) hpi
    · obtain rfl : p = m + 1 := by simpa using hpi
      simp only [HomologicalComplex₂.ι_totalDesc_assoc,
        Limits.biprod.inl_desc, Category.comp_id,
        eqToHom_refl, Category.id_comp]
    · have hpq : p + q = m := by have h : p + (q + 1) = m + 1 := hpi; omega
      simp only [Category.assoc, HomologicalComplex₂.ι_totalDesc_assoc,
        Limits.biprod.inr_desc, Category.comp_id,
        HomologicalComplex₂.ι_totalDesc, eqToHom_refl, Category.id_comp,
        ]
  inv_hom_id := by
    apply Limits.biprod.hom_ext'
    · simp only [Limits.biprod.inl_desc_assoc,
        HomologicalComplex₂.ι_totalDesc, Category.comp_id, eqToHom_refl,
        Category.id_comp]
    · apply HomologicalComplex₂.total.hom_ext
      intro p q hpq
      simp only [Limits.biprod.inr_desc_assoc,
        HomologicalComplex₂.ι_totalDesc_assoc, HomologicalComplex₂.ι_totalDesc,
        Category.comp_id, eqToHom_refl, Category.id_comp]

/-- Read-off of the `D`-summand inclusion of `augmentedTotalXIsoSucc`: the composite
`biprod.inr ≫ inv` is the `totalDesc` of the `i = q + 1` slot inclusions. -/
lemma augmentedTotalXIsoSucc_inr_inv [D.HasTotal (ComplexShape.up ℕ)]
    (hcoh : ∀ p, νp p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        νp (p + 1))
    (m : ℕ) :
    Limits.biprod.inr ≫ (augmentedTotalXIsoSucc D K νp hcoh m).inv =
      D.totalDesc (i₁₂ := m) (fun p q (hpq : p + q = m) =>
        eqToHom (show (D.X p).X q = ((augmentedBicomplex D K νp hcoh).X p).X (q + 1) from rfl) ≫
        (augmentedBicomplex D K νp hcoh).ιTotal (ComplexShape.up ℕ) p (q + 1) (m + 1)
          (show p + (q + 1) = m + 1 by omega)) :=
  Limits.biprod.inr_desc _ _

/-- **Degreewise summand iso for the augmented total, boundary degree `0`.**
In total degree `0` only the `i = 0`, `p = 0` slot survives, so the augmented
total complex is just the augmentation object `K.X 0`. -/
-- blueprint.tex foundations (augmented-row resolution, endgame of
-- `quasiIso_of_rowwise_quasiIso`); degreewise summand structure of `D⁺.total`
noncomputable def augmentedTotalXIsoZero
    (hcoh : ∀ p, νp p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        νp (p + 1)) :
    ((augmentedBicomplex D K νp hcoh).total (ComplexShape.up ℕ)).X 0 ≅ K.X 0 where
  hom := (augmentedBicomplex D K νp hcoh).totalDesc (i₁₂ := 0)
    (fun p i => match i with
      | 0 => fun (_ : p + 0 = 0) =>
          eqToHom (show ((augmentedBicomplex D K νp hcoh).X p).X 0 = K.X 0 by
            obtain rfl : p = 0 := by omega
            rfl)
      | (q + 1) => fun (hpi : p + (q + 1) = 0) => absurd hpi (by omega))
  inv := eqToHom (show K.X 0 = ((augmentedBicomplex D K νp hcoh).X 0).X 0 from rfl) ≫
    (augmentedBicomplex D K νp hcoh).ιTotal (ComplexShape.up ℕ) 0 0 0
      (by change 0 + 0 = 0; rfl)
  hom_inv_id := by
    apply HomologicalComplex₂.total.hom_ext
    rintro p (_ | q) hpi
    · obtain rfl : p = 0 := by have h : p + 0 = 0 := hpi; omega
      simp only [HomologicalComplex₂.ι_totalDesc_assoc,
        Category.comp_id, eqToHom_refl,
        Category.id_comp]
    · have h : p + (q + 1) = 0 := hpi; omega
  inv_hom_id := by
    simp only [HomologicalComplex₂.ι_totalDesc, eqToHom_refl,
      Category.id_comp]
    rfl

/-! ### Complex-level identification: the augmented edge short exact sequence

The degreewise summand isos `augmentedTotalXIsoSucc`/`augmentedTotalXIsoZero`
assemble into a short exact sequence of cochain complexes.  A careful reading of
the differentials fixes the sub/quotient orientation:

* the `i ≥ 1` slots `(D.X p).X q` are **closed** under the total differential
  (vertical `(D.X p).d` and horizontal `augmentedBicomplexHom` both keep `i ≥ 1`),
  so they form a *subcomplex* — degreewise `(D.total (up ℕ)).X (n-1)`, i.e. the
  suspension `(D.total (up ℕ))⟦1⟧`;
* the `i = 0` slot `K.X n` is **not** a subcomplex (its differential has the
  augmentation component `νp` landing in the `i = 1` slot), but it *is* the
  *quotient*: the projection onto the `i = 0` slots commutes with the
  differential (the augmentation component is killed).

Hence the faithful edge sequence is
  `0 → (D.total (up ℕ))⟦1⟧ → (D⁺.total) → K → 0`,
with `K` as the quotient (not, as a naive left-to-right reading of the cone
might suggest, the sub).  This is the genuine (non-amputated) edge cone of `e`,
and the connecting map of its homology long exact sequence is `H(e)` — the
identification consumed by the cone/LES criterion child (`...-4-3`).

We present it via the projection `augmentedTotalπK : D⁺.total ⟶ K` and the
kernel-based short complex `augmentedTotalSES`, whose `ShortExact` reduces to
`augmentedTotalπK` being an epimorphism. -/

/-- **Edge projection `D⁺.total ⟶ K`.**
Degreewise the projection onto the augmentation (`i = 0`) slot: in degree `0`
it is the iso `augmentedTotalXIsoZero`, and in degree `m+1` it is
`augmentedTotalXIsoSucc` followed by the biproduct projection `biprod.fst` onto
the `K.X (m+1)` summand.  This commutes with the differentials because the only
component of the total differential that leaves the `K`-slots (the augmentation
`νp`) lands in the `D`-part, which the projection kills. -/
-- blueprint.tex foundations (augmented-row resolution, endgame of
-- `quasiIso_of_rowwise_quasiIso`); quotient edge map of `D⁺.total`
@[implicit_reducible] noncomputable def augmentedTotalπK [D.HasTotal (ComplexShape.up ℕ)]
    (hcoh : ∀ p, νp p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        νp (p + 1)) :
    (augmentedBicomplex D K νp hcoh).total (ComplexShape.up ℕ) ⟶ K where
  f := fun n => match n with
    | 0 => (augmentedTotalXIsoZero D K νp hcoh).hom
    | (m + 1) => (augmentedTotalXIsoSucc D K νp hcoh m).hom ≫ Limits.biprod.fst
  comm' := fun i j hij => by
    have hij' : i + 1 = j := hij
    subst hij'
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    have hpq' : p + q = i := hpq
    -- Expand the total differential into horizontal (`D₁`) and vertical (`D₂`)
    -- pieces, then unfold both via their `d₁_eq`/`d₂_eq` summand formulae.
    rw [HomologicalComplex₂.total_d]
    simp only [Preadditive.add_comp, Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc]
    rw [(augmentedBicomplex D K νp hcoh).d₁_eq (ComplexShape.up ℕ)
        (show (ComplexShape.up ℕ).Rel p (p + 1) from rfl) q (i + 1)
        (show p + 1 + q = i + 1 by omega),
      (augmentedBicomplex D K νp hcoh).d₂_eq (ComplexShape.up ℕ) p
        (show (ComplexShape.up ℕ).Rel q (q + 1) from rfl) (i + 1)
        (show p + (q + 1) = i + 1 by omega)]
    have hε : ∀ x : ℕ × ℕ,
        (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) x)
          = 1 := fun _ => rfl
    have hbf : ∀ m, ((augmentedBicomplex D K νp hcoh).d m (m + 1)).f 0 = K.d m (m + 1) := by
      intro m
      simp only [augmentedBicomplex, CochainComplex.of_d, augmentedBicomplexHom_f]
      rfl
    rcases q with _ | q
    · -- vertical index `q = 0`, so `p = i`: only the horizontal (`d₁`) piece into
      -- the `K`-slot survives; the vertical piece hits the `D`-summand and dies.
      obtain rfl : p = i := by omega
      cases p with
      | zero =>
        simp only [augmentedTotalXIsoSucc, augmentedTotalXIsoZero,
          HomologicalComplex₂.ι_totalDesc_assoc,
          Linear.units_smul_comp, hε, one_smul,
          Category.assoc, Limits.biprod.inl_fst,
          Limits.biprod.inr_fst,
          Category.comp_id, comp_zero, smul_zero,
          add_zero]
        rfl
      | succ n =>
        simp only [augmentedTotalXIsoSucc,
          HomologicalComplex₂.ι_totalDesc_assoc,
          Linear.units_smul_comp, hε, one_smul,
          Category.assoc, Limits.biprod.inl_fst, Limits.biprod.inl_fst_assoc,
          Limits.biprod.inr_fst,
          Category.comp_id, comp_zero, smul_zero,
          add_zero]
        rw [hbf (n + 1)]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    · -- vertical index `q+1 ≥ 1`: both differential pieces land in the
      -- `D`-summand (`biprod.inr`), which `biprod.fst` kills, so both sides are `0`.
      obtain rfl : i = p + q + 1 := by omega
      simp only [augmentedTotalXIsoSucc,
        HomologicalComplex₂.ι_totalDesc_assoc,
        Linear.units_smul_comp, hε, one_smul,
        Category.assoc, Limits.biprod.inr_fst, Limits.biprod.inr_fst_assoc,
        eqToHom_refl,
        Category.id_comp, comp_zero, smul_zero, zero_comp, add_zero]

/-- **Augmented edge short complex.**
The short complex `(D.total)⟦1⟧ ≅ ker(πK) → D⁺.total → K` built from the edge
projection and its kernel inclusion.  Its `ShortExact` witness is
`augmentedTotalSES_shortExact`. -/
-- blueprint.tex foundations (augmented-row resolution, endgame of
-- `quasiIso_of_rowwise_quasiIso`); edge short exact sequence of `D⁺.total`
@[implicit_reducible] noncomputable def augmentedTotalSES [D.HasTotal (ComplexShape.up ℕ)]
    (hcoh : ∀ p, νp p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        νp (p + 1)) :
    CategoryTheory.ShortComplex (CochainComplex (ModuleCat k) ℕ) :=
  CategoryTheory.ShortComplex.mk
    (Limits.kernel.ι (augmentedTotalπK D K νp hcoh))
    (augmentedTotalπK D K νp hcoh)
    (Limits.kernel.condition _)

/-- **The augmented edge sequence is short exact.**
`0 → (D.total)⟦1⟧ → D⁺.total → K → 0`.  Mono of the kernel inclusion and
exactness at the middle are automatic; the content is that the edge projection
`augmentedTotalπK` is an epimorphism (degreewise a split epi via the summand
isos).  This is the object consumed by the cone/LES criterion child
(`...-4-3`), whose connecting map on homology is `H(e)`. -/
-- blueprint.tex foundations (augmented-row resolution, endgame of
-- `quasiIso_of_rowwise_quasiIso`); short-exactness of the edge sequence
lemma augmentedTotalSES_shortExact [D.HasTotal (ComplexShape.up ℕ)]
    (hcoh : ∀ p, νp p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        νp (p + 1)) :
    (augmentedTotalSES D K νp hcoh).ShortExact := by
  -- `augmentedTotalSES` is the kernel sequence of the edge projection `πK`, hence
  -- exact with mono left leg automatically; the content is that `πK` is epi.
  have hepi : Epi (augmentedTotalπK D K νp hcoh) := by
    apply HomologicalComplex.epi_of_epi_f
    intro n
    cases n with
    | zero =>
      change Epi (augmentedTotalXIsoZero D K νp hcoh).hom
      infer_instance
    | succ m =>
      change Epi ((augmentedTotalXIsoSucc D K νp hcoh m).hom ≫ Limits.biprod.fst)
      -- `biprod.fst` is a split epi (section `biprod.inl`), and the iso is epi.
      have : IsSplitEpi (Limits.biprod.fst :
          K.X (m + 1) ⊞ (D.total (ComplexShape.up ℕ)).X m ⟶ K.X (m + 1)) :=
        ⟨⟨⟨Limits.biprod.inl, Limits.biprod.inl_fst⟩⟩⟩
      infer_instance
  exact CategoryTheory.ShortComplex.ShortExact.mk'
    (CategoryTheory.ShortComplex.kernelSequence_exact _)
    (inferInstanceAs (Mono (Limits.kernel.ι (augmentedTotalπK D K νp hcoh)))) hepi

end Augmented

/-!
### Note on the endgame (redesign, task `...-3-3-4`)

An earlier draft reduced `quasiIso_of_rowwise_quasiIso` through
`HomologicalComplex.homotopyCofiber` over `ComplexShape.up ℕ`.  That framing is
**unsound**: for `up ℕ` one has `(homotopyCofiber f).X i ≅ F.X (i+1) ⊞ G.X i`, so
`F.X 0` and the augmentation are amputated.  Consequently both auxiliary lemmas
that draft introduced were *false as stated over `up ℕ`* and have been removed:

* "the `homotopyCofiber` of a `QuasiIso` is `Acyclic`" — false
  (`cone(𝟙) ≅ single 0 M`, whose `H⁰ = M ≠ 0`);
* "`(homotopyCofiber f).Acyclic ⇒ QuasiIso f`" — false (it forces `H⁰(G)=0` and
  says nothing about `H⁰ f`).

The correct endgame builds the genuine **augmented row complexes** (placing the
augmentation object `K.X p` in an extra degree so it is never dropped) and feeds
`total_acyclic_of_rows_acyclic` (L3).  See child
`foundations-8-3-4-1-3-3-1-2-3-1-1-1-1-3-2-1-1-3-3-4-1`.
-/

/-- **Coherence squares for the augmentation `ν`.**
The squares `ν p ≫ D.d p (p+1) = (single 0).map (K.d p (p+1)) ≫ ν (p+1)` needed
to assemble the augmented bicomplex `D⁺` are *not* an extra hypothesis: they are
forced by `e` being an honest chain map together with the edge factorisation
`hedge`.  A morphism out of `single 0 _` is determined by its degree-`0`
component (all other components are the unique map out of a zero object), and
that degree-`0` component of the square is exactly the `(p+1, 0)`-component of
the chain-map identity `e.f p ≫ (D.total).d p (p+1) = K.d p (p+1) ≫ e.f (p+1)`
after substituting `hedge`.  Hence no faithful strengthening of the statement is
required.

Proof deferred to child
`foundations-8-3-4-1-3-3-1-2-3-1-1-1-1-3-2-1-1-3-3-4-1-3`. -/
-- augmented-row infra (endgame of `quasiIso_of_rowwise_quasiIso`)
lemma rowwise_coherence
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (e : K ⟶ D.total (ComplexShape.up ℕ))
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hedge : ∀ p, e.f p =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X p)).inv ≫
        (ν p).f 0 ≫ D.ιTotal (ComplexShape.up ℕ) p 0 p (by simp)) :
    ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1) := by
  intro p
  -- Total-degree bookkeeping for `up ℕ` (`π (i₁,i₂) = i₁ + i₂`).
  have hp0 : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (p, 0) = p := by simp
  have hp10 : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (p + 1, 0) = p + 1 := by simp
  have hp01 : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (p, 1) = p + 1 := by simp
  -- Both sides are morphisms out of `single 0 (K.X p)`; determined by `.f 0`.
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self]
  -- Explicit retraction `r` of the total complex onto the `(p+1,0)` summand:
  -- `𝟙` on that summand, `0` on every other summand of total degree `p+1`.
  let r : (D.total (ComplexShape.up ℕ)).X (p + 1) ⟶ (D.X (p + 1)).X 0 :=
    D.totalDesc (fun i₁ i₂ hi =>
      if h : i₂ = 0 then
        eqToHom (by
          obtain rfl := h
          have hi₁ : i₁ = p + 1 := by simpa using hi
          obtain rfl := hi₁
          rfl)
      else 0)
  have hr10 : D.ιTotal (ComplexShape.up ℕ) (p + 1) 0 (p + 1) hp10 ≫ r = 𝟙 _ := by
    simp [r]
  have hr01 : D.ιTotal (ComplexShape.up ℕ) p 1 (p + 1) hp01 ≫ r = 0 := by
    simp [r]
  -- Sign for the outer differential is `+1` (`up ℕ` total-complex convention).
  have hε1 : ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (p, 0) = 1 := rfl
  -- `ιTotal ≫ total.d = d₁ + d₂`, then post-compose with `r`.
  have hι : D.ιTotal (ComplexShape.up ℕ) p 0 p hp0 ≫ (D.total (ComplexShape.up ℕ)).d p (p + 1)
      = D.d₁ (ComplexShape.up ℕ) p 0 (p + 1) + D.d₂ (ComplexShape.up ℕ) p 0 (p + 1) :=
    calc D.ιTotal (ComplexShape.up ℕ) p 0 p hp0 ≫ (D.total (ComplexShape.up ℕ)).d p (p + 1)
        = D.ιTotal (ComplexShape.up ℕ) p 0 p hp0 ≫
            (D.D₁ (ComplexShape.up ℕ) p (p + 1) + D.D₂ (ComplexShape.up ℕ) p (p + 1)) :=
          congrArg (D.ιTotal (ComplexShape.up ℕ) p 0 p hp0 ≫ ·)
            (HomologicalComplex₂.total_d D (ComplexShape.up ℕ) p (p + 1))
      _ = D.ιTotal (ComplexShape.up ℕ) p 0 p hp0 ≫ D.D₁ (ComplexShape.up ℕ) p (p + 1)
            + D.ιTotal (ComplexShape.up ℕ) p 0 p hp0 ≫ D.D₂ (ComplexShape.up ℕ) p (p + 1) :=
          Preadditive.comp_add _ _ _ _ _ _
      _ = D.d₁ (ComplexShape.up ℕ) p 0 (p + 1) + D.d₂ (ComplexShape.up ℕ) p 0 (p + 1) := by
          simp only [HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  have hrel1 : (ComplexShape.up ℕ).Rel p (p + 1) := rfl
  have hd1e : D.d₁ (ComplexShape.up ℕ) p 0 (p + 1)
      = (D.d p (p + 1)).f 0 ≫ D.ιTotal (ComplexShape.up ℕ) (p + 1) 0 (p + 1) hp10 := by
    rw [D.d₁_eq (ComplexShape.up ℕ) hrel1 0 (p + 1) hp10, hε1, one_smul]
  have hd1r : D.d₁ (ComplexShape.up ℕ) p 0 (p + 1) ≫ r = (D.d p (p + 1)).f 0 :=
    calc D.d₁ (ComplexShape.up ℕ) p 0 (p + 1) ≫ r
        = ((D.d p (p + 1)).f 0 ≫ D.ιTotal (ComplexShape.up ℕ) (p + 1) 0 (p + 1) hp10) ≫ r :=
          congrArg (· ≫ r) hd1e
      _ = (D.d p (p + 1)).f 0 ≫ (D.ιTotal (ComplexShape.up ℕ) (p + 1) 0 (p + 1) hp10 ≫ r) :=
          Category.assoc _ _ _
      _ = (D.d p (p + 1)).f 0 ≫ 𝟙 _ := by rw [hr10]
      _ = (D.d p (p + 1)).f 0 := Category.comp_id _
  have hd2r : D.d₂ (ComplexShape.up ℕ) p 0 (p + 1) ≫ r = 0 :=
    calc D.d₂ (ComplexShape.up ℕ) p 0 (p + 1) ≫ r
        = (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) (p, 0) •
            ((D.X p).d 0 1 ≫ D.ιTotal (ComplexShape.up ℕ) p 1 (p + 1) hp01)) ≫ r :=
          congrArg (· ≫ r)
            (D.d₂_eq (ComplexShape.up ℕ) p (show (ComplexShape.up ℕ).Rel 0 1 from rfl) (p + 1) hp01)
      _ = ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) (p, 0) •
            (((D.X p).d 0 1 ≫ D.ιTotal (ComplexShape.up ℕ) p 1 (p + 1) hp01) ≫ r) :=
          Linear.units_smul_comp _ _ _
      _ = ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) (p, 0) •
            ((D.X p).d 0 1 ≫ D.ιTotal (ComplexShape.up ℕ) p 1 (p + 1) hp01 ≫ r) :=
          congrArg
            (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) (p, 0) • ·)
            (Category.assoc _ _ _)
      _ = 0 := by rw [hr01, Limits.comp_zero, smul_zero]
  have hadd : (D.d₁ (ComplexShape.up ℕ) p 0 (p + 1) + D.d₂ (ComplexShape.up ℕ) p 0 (p + 1)) ≫ r
      = D.d₁ (ComplexShape.up ℕ) p 0 (p + 1) ≫ r + D.d₂ (ComplexShape.up ℕ) p 0 (p + 1) ≫ r := by
    simp only [Preadditive.add_comp]
  have hdr : D.ιTotal (ComplexShape.up ℕ) p 0 p hp0 ≫
      (D.total (ComplexShape.up ℕ)).d p (p + 1) ≫ r = (D.d p (p + 1)).f 0 :=
    calc D.ιTotal (ComplexShape.up ℕ) p 0 p hp0 ≫
          (D.total (ComplexShape.up ℕ)).d p (p + 1) ≫ r
        = (D.ιTotal (ComplexShape.up ℕ) p 0 p hp0 ≫
            (D.total (ComplexShape.up ℕ)).d p (p + 1)) ≫ r := (Category.assoc _ _ _).symm
      _ = (D.d₁ (ComplexShape.up ℕ) p 0 (p + 1)
            + D.d₂ (ComplexShape.up ℕ) p 0 (p + 1)) ≫ r := congrArg (· ≫ r) hι
      _ = D.d₁ (ComplexShape.up ℕ) p 0 (p + 1) ≫ r
            + D.d₂ (ComplexShape.up ℕ) p 0 (p + 1) ≫ r := hadd
      _ = (D.d p (p + 1)).f 0 := by rw [hd1r, hd2r, add_zero]
  -- Post-compose `e`'s chain-map identity with `r` and substitute `hedge`.
  have h := congrArg (fun m => m ≫ r) (e.comm p (p + 1))
  simp only [Category.assoc] at h
  rw [hedge p, hedge (p + 1)] at h
  -- collapse `e.f (p+1) ≫ … ≫ r` via `hr10` and `e.f p ≫ total.d ≫ r` via `hdr`
  simp only [Category.assoc, hdr, hr10, Category.comp_id] at h
  -- `h : sₚ.inv ≫ (ν p).f 0 ≫ (D.d p (p+1)).f 0
  --       = K.d p (p+1) ≫ sₚ₊₁.inv ≫ (ν (p+1)).f 0`; peel the leading iso.
  have key := congrArg (fun m => (HomologicalComplex.singleObjXSelf
    (ComplexShape.up ℕ) 0 (K.X p)).hom ≫ m) h
  simp only [Iso.hom_inv_id_assoc] at key
  simpa only [Category.assoc] using key

/-- The degree-shift embedding `up ℕ ↪ up ℕ`, `i ↦ i + 1`.  Extending a complex
along it places a zero object in degree `0` and reindexes the original complex
into degrees `≥ 1` — exactly the (amputated) suspension `(-)⟦1⟧` on `ℕ`. -/
-- reuse: ComplexShape.embeddingUp'Add (Mathlib.Algebra.Homology.Embedding.Basic)
@[implicit_reducible] noncomputable def natShiftEmbedding :
    ComplexShape.Embedding (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  ComplexShape.embeddingUp'Add 1 1

@[simp] lemma natShiftEmbedding_f (n : ℕ) : natShiftEmbedding.f n = n + 1 := rfl

/-- The kernel of a binary biproduct projection `biprod.fst : A ⊞ B ⟶ A` is the
complementary summand `B` (via `biprod.snd`/`biprod.inr`). -/
@[simps] private noncomputable def kernelBiprodFstIso {A B : ModuleCat k} :
    Limits.kernel (Limits.biprod.fst : A ⊞ B ⟶ A) ≅ B where
  hom := Limits.kernel.ι _ ≫ Limits.biprod.snd
  inv := Limits.kernel.lift _ Limits.biprod.inr (by simp)
  hom_inv_id := by
    apply Limits.equalizer.hom_ext
    simp only [Category.assoc, Limits.kernel.lift_ι, Category.id_comp]
    have hc : Limits.kernel.ι (Limits.biprod.fst : A ⊞ B ⟶ A) ≫ Limits.biprod.fst = 0 :=
      Limits.kernel.condition _
    have hsi : (Limits.biprod.snd ≫ Limits.biprod.inr : A ⊞ B ⟶ A ⊞ B)
        = 𝟙 (A ⊞ B) - Limits.biprod.fst ≫ Limits.biprod.inl := by
      rw [eq_sub_iff_add_eq, add_comm, Limits.biprod.total]
    rw [hsi, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hc,
      zero_comp, sub_zero]
  inv_hom_id := by
    rw [← Category.assoc, Limits.kernel.lift_ι, Limits.biprod.inr_snd]

/-- The kernel subcomplex `ker(πK)` is a zero object in degree `0`. -/
lemma isZero_augmentedTotalSES_X₁_zero
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1)) :
    Limits.IsZero ((augmentedTotalSES D K ν hcoh).X₁.X 0) := by
  have : IsIso ((augmentedTotalπK D K ν hcoh).f 0) := by
    change IsIso (augmentedTotalXIsoZero D K ν hcoh).hom
    infer_instance
  exact (Limits.isZero_kernel_of_mono ((augmentedTotalπK D K ν hcoh).f 0)).of_iso
    (Limits.PreservesKernel.iso
      (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) 0)
      (augmentedTotalπK D K ν hcoh))

/-- **Degreewise identification** of the kernel subcomplex `ker(πK)` with the
extension `(D.total)⟦1⟧`: a zero object in degree `0`, and in degree `m+1` the
kernel of `πK.f (m+1) = augmentedTotalXIsoSucc ≫ biprod.fst`, i.e. the
`(D.total).X m` summand (`biprod.inr`), matched with `extendXIso`. -/
@[irreducible] noncomputable def augmentedTotalSES_X₁_extendComponentIso
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1)) :
    ∀ n, (augmentedTotalSES D K ν hcoh).X₁.X n ≅
      ((D.total (ComplexShape.up ℕ)).extend natShiftEmbedding).X n
  | 0 =>
      (isZero_augmentedTotalSES_X₁_zero D K ν hcoh).iso
        (HomologicalComplex.isZero_extend_X (D.total (ComplexShape.up ℕ)) natShiftEmbedding 0
          (by intro i; simp))
  | (m + 1) =>
      (Limits.PreservesKernel.iso
          (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (m + 1))
          (augmentedTotalπK D K ν hcoh)) ≪≫
        (Limits.kernelIsIsoComp (augmentedTotalXIsoSucc D K ν hcoh m).hom Limits.biprod.fst) ≪≫
        kernelBiprodFstIso ≪≫
        ((D.total (ComplexShape.up ℕ)).extendXIso natShiftEmbedding
          (show natShiftEmbedding.f m = m + 1 from rfl)).symm

/-- The `i ≥ 1` summand inclusion `biprod.inr ≫ (augmentedTotalXIsoSucc ·).inv` is a chain map
from the shifted `D.total` into `D⁺.total`: the vertical `(D.X p).d` and horizontal
`augmentedBicomplexHom` differentials both keep the inner index `≥ 1`, matching the `D.total`
total differential summand-for-summand.  Extracted from the body of
`augmentedTotalSES_X₁_extendComponent_comm` to keep that proof under the longDeclaration limit. -/
-- augmented-row infra (endgame of `quasiIso_of_rowwise_quasiIso`)
lemma augmentedTotalSES_X₁_extendComponent_comm_aux
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1)) (m : ℕ) :
    (D.total (ComplexShape.up ℕ)).d m (m + 1) ≫
          (Limits.biprod.inr ≫ (augmentedTotalXIsoSucc D K ν hcoh (m + 1)).inv)
      = (Limits.biprod.inr ≫ (augmentedTotalXIsoSucc D K ν hcoh m).inv) ≫
        ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).d (m + 1) (m + 1 + 1) := by
  -- The `i ≥ 1` summand inclusion `biprod.inr ≫ (isoSucc ·).inv` is a chain map from the
  -- shifted `D.total` into `D⁺.total`: the vertical `(D.X p).d` and horizontal
  -- `augmentedBicomplexHom` differentials both keep the inner index `≥ 1`, matching the
  -- `D.total` total differential summand-for-summand (all `ε₁ = 1`, and `ε₂` depends only
  -- on the first index).  Pure `totalDesc`/`d₁_eq`/`d₂_eq` summand bookkeeping, mirroring
  -- the projection case `augmentedTotalπK.comm'`.
  have hε1 : ∀ x : ℕ × ℕ,
      (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) x)
        = 1 := fun _ => rfl
  -- horizontal differential match: `(D⁺.d p (p+1)).f (q+1) = (D.d p (p+1)).f q`.
  have hAd : ∀ p q : ℕ,
      ((augmentedBicomplex D K ν hcoh).d p (p + 1)).f (q + 1) = (D.d p (p + 1)).f q := by
    intro p q
    simp only [augmentedBicomplex, CochainComplex.of_d, augmentedBicomplexHom_f]
    rfl
  -- vertical differential match: `((D⁺.X p)).d (q+1) (q+2) = (D.X p).d q (q+1)`.
  have hAv : ∀ p q : ℕ,
      ((augmentedBicomplex D K ν hcoh).X p).d (q + 1) (q + 2) = (D.X p).d q (q + 1) := by
    intro p q
    simp only [augmentedBicomplex_X, augmentedRow_d_succ]
    rfl
  -- Unfold the two `i ≥ 1` section inclusions `jm(n) = biprod.inr ≫ (isoSucc n).inv`.
  simp only [augmentedTotalXIsoSucc_inr_inv]
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  have hpq' : p + q = m := hpq
  rw [HomologicalComplex₂.total_d, HomologicalComplex₂.total_d]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
    HomologicalComplex₂.ι_totalDesc_assoc,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  rw [D.d₁_eq (ComplexShape.up ℕ) (show (ComplexShape.up ℕ).Rel p (p + 1) from rfl) q (m + 1)
        (show p + 1 + q = m + 1 by omega),
      D.d₂_eq (ComplexShape.up ℕ) p (show (ComplexShape.up ℕ).Rel q (q + 1) from rfl) (m + 1)
        (show p + (q + 1) = m + 1 by omega),
      (augmentedBicomplex D K ν hcoh).d₁_eq (ComplexShape.up ℕ)
        (show (ComplexShape.up ℕ).Rel p (p + 1) from rfl) (q + 1) (m + 1 + 1)
        (show p + 1 + (q + 1) = m + 1 + 1 by omega),
      (augmentedBicomplex D K ν hcoh).d₂_eq (ComplexShape.up ℕ) p
        (show (ComplexShape.up ℕ).Rel (q + 1) (q + 2) from rfl) (m + 1 + 1)
        (show p + (q + 1 + 1) = m + 1 + 1 by omega)]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, hε1, one_smul,
    Category.assoc, HomologicalComplex₂.ι_totalDesc, eqToHom_refl, Category.id_comp,
    hAd, hAv]
  -- Both sides are now `d ≫ (eqToHom ≫ ιTotal)` vs `eqToHom ≫ (d ≫ ιTotal)` with matching
  -- differentials; the `eqToHom` casts are along defeq types (identities).
  congr 1

-- Mechanism note: the body of the irreducible `augmentedTotalSES_X₁_extendComponentIso`
-- composes `PreservesKernel.iso` (codomain `kernel ((eval _ _ (m+1)).map πK)`) with
-- `kernelIsIsoComp` (domain `kernel (augmentedTotalXIsoSucc.hom ≫ biprod.fst)`), which agree
-- only after unfolding the match in `augmentedTotalπK`'s `f`. That defeq is now cleared by the
-- `@[implicit_reducible]` tag on `augmentedTotalπK` plus the read-off lemma
-- `augmentedTotalXIsoSucc_inr_inv`; the proof carries no transparency flag and its remaining
-- `.implicit` residue is Mathlib-only (see the `::upstream::` key in `dashboard/annotations.json`).
/-- **Differential compatibility** of the degreewise identification
`augmentedTotalSES_X₁_extendComponentIso`: the `i ≥ 1` summands of `D⁺.total` are
closed under the total differential (vertical `(D.X p).d` and horizontal
`augmentedBicomplexHom` keep `i ≥ 1`), which is exactly the differential of
`(D.total).extend natShiftEmbedding`. -/
lemma augmentedTotalSES_X₁_extendComponent_comm
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1)) :
    ∀ i j, (ComplexShape.up ℕ).Rel i j →
      (augmentedTotalSES_X₁_extendComponentIso D K ν hcoh i).hom ≫
          ((D.total (ComplexShape.up ℕ)).extend natShiftEmbedding).d i j =
        (augmentedTotalSES D K ν hcoh).X₁.d i j ≫
          (augmentedTotalSES_X₁_extendComponentIso D K ν hcoh j).hom := by
  intro i j hij
  obtain rfl : i + 1 = j := hij
  cases i with
  | zero =>
    apply (isZero_augmentedTotalSES_X₁_zero D K ν hcoh).eq_of_src
  | succ m =>
    have hfm : natShiftEmbedding.f m = m + 1 := rfl
    have hfm1 : natShiftEmbedding.f (m + 1) = m + 2 := rfl
    rw [HomologicalComplex.extend_d_eq (D.total (ComplexShape.up ℕ)) natShiftEmbedding hfm hfm1]
    rw [augmentedTotalSES_X₁_extendComponentIso, augmentedTotalSES_X₁_extendComponentIso]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    -- The core identity, after cancelling the trailing `extendXIso`.
    have core :
        (Limits.PreservesKernel.iso
              (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (m + 1))
              (augmentedTotalπK D K ν hcoh)).hom ≫
            (Limits.kernelIsIsoComp (augmentedTotalXIsoSucc D K ν hcoh m).hom
                Limits.biprod.fst).hom ≫
              kernelBiprodFstIso.hom ≫ (D.total (ComplexShape.up ℕ)).d m (m + 1)
          = (augmentedTotalSES D K ν hcoh).X₁.d (m + 1) (m + 1 + 1) ≫
            (Limits.PreservesKernel.iso
                (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (m + 1 + 1))
                (augmentedTotalπK D K ν hcoh)).hom ≫
              (Limits.kernelIsIsoComp (augmentedTotalXIsoSucc D K ν hcoh (m + 1)).hom
                  Limits.biprod.fst).hom ≫
                kernelBiprodFstIso.hom := by
      -- The section inclusion of the `i ≥ 1` summands `(D.total).X n → (D⁺.total).X (n+1)`.
      -- `PreservesKernel.iso.hom ≫ kernel.ι = (kernel.ι πK).f`.
      have hPKι : ∀ n : ℕ,
          (Limits.PreservesKernel.iso
              (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) n)
              (augmentedTotalπK D K ν hcoh)).hom ≫
            Limits.kernel.ι ((augmentedTotalπK D K ν hcoh).f n)
              = (Limits.kernel.ι (augmentedTotalπK D K ν hcoh)).f n := by
        intro n
        rw [Limits.PreservesKernel.iso_hom]
        exact Limits.kernelComparison_comp_ι (augmentedTotalπK D K ν hcoh)
          (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) n)
      -- The `i ≥ 1` projection endomorphism `s.hom ≫ snd ≫ inr ≫ s.inv` acts as the
      -- identity after the kernel inclusion `kernel.ι (s.hom ≫ biprod.fst)`.
      have hmid : ∀ n : ℕ,
          Limits.kernel.ι ((augmentedTotalXIsoSucc D K ν hcoh n).hom ≫ Limits.biprod.fst) ≫
              (augmentedTotalXIsoSucc D K ν hcoh n).hom ≫ Limits.biprod.snd ≫
                Limits.biprod.inr ≫ (augmentedTotalXIsoSucc D K ν hcoh n).inv
            = Limits.kernel.ι
                ((augmentedTotalXIsoSucc D K ν hcoh n).hom ≫ Limits.biprod.fst) := by
        intro n
        set s := augmentedTotalXIsoSucc D K ν hcoh n with hs
        have hsi : (Limits.biprod.snd ≫ Limits.biprod.inr :
            K.X (n + 1) ⊞ (D.total (ComplexShape.up ℕ)).X n ⟶ _)
            = 𝟙 _ - Limits.biprod.fst ≫ Limits.biprod.inl := by
          rw [eq_sub_iff_add_eq']; exact Limits.biprod.total
        have hz : Limits.kernel.ι (s.hom ≫ Limits.biprod.fst) ≫ s.hom ≫
            (Limits.biprod.fst ≫ Limits.biprod.inl) ≫ s.inv = 0 := by
          rw [show s.hom ≫ (Limits.biprod.fst ≫ Limits.biprod.inl) ≫ s.inv
              = (s.hom ≫ Limits.biprod.fst) ≫ Limits.biprod.inl ≫ s.inv by
                simp only [Category.assoc],
            ← Category.assoc, Limits.kernel.condition, zero_comp]
        calc Limits.kernel.ι (s.hom ≫ Limits.biprod.fst) ≫ s.hom ≫ Limits.biprod.snd ≫
              Limits.biprod.inr ≫ s.inv
            = Limits.kernel.ι (s.hom ≫ Limits.biprod.fst) ≫ s.hom ≫
                (𝟙 _ - Limits.biprod.fst ≫ Limits.biprod.inl) ≫ s.inv := by
              rw [show Limits.biprod.snd ≫ Limits.biprod.inr ≫ s.inv
                = (Limits.biprod.snd ≫ Limits.biprod.inr) ≫ s.inv by simp only [Category.assoc],
                hsi]
          _ = Limits.kernel.ι (s.hom ≫ Limits.biprod.fst) ≫ s.hom ≫ s.inv
                - Limits.kernel.ι (s.hom ≫ Limits.biprod.fst) ≫ s.hom ≫
                  (Limits.biprod.fst ≫ Limits.biprod.inl) ≫ s.inv := by
              rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub,
                Preadditive.comp_sub]
          _ = Limits.kernel.ι (s.hom ≫ Limits.biprod.fst) := by
              rw [hz, sub_zero, Iso.hom_inv_id, Category.comp_id]
      -- The section identity: `g(n+1).hom ≫ jm = (kernel.ι πK).f (n+1)`.
      have sec : ∀ n : ℕ,
          (Limits.PreservesKernel.iso
                (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (n + 1))
                (augmentedTotalπK D K ν hcoh)).hom ≫
              (Limits.kernelIsIsoComp (augmentedTotalXIsoSucc D K ν hcoh n).hom
                  Limits.biprod.fst).hom ≫
                kernelBiprodFstIso.hom ≫ Limits.biprod.inr ≫
                  (augmentedTotalXIsoSucc D K ν hcoh n).inv
            = (Limits.kernel.ι (augmentedTotalπK D K ν hcoh)).f (n + 1) := by
        intro n
        have h1 : (Limits.kernelIsIsoComp (augmentedTotalXIsoSucc D K ν hcoh n).hom
                Limits.biprod.fst).hom ≫ kernelBiprodFstIso.hom ≫
              Limits.biprod.inr ≫ (augmentedTotalXIsoSucc D K ν hcoh n).inv
            = Limits.kernel.ι
                ((augmentedTotalXIsoSucc D K ν hcoh n).hom ≫ Limits.biprod.fst) := by
          rw [kernelBiprodFstIso_hom, Limits.kernelIsIsoComp_hom, Category.assoc,
            Limits.kernel.lift_ι_assoc]
          exact hmid n
        have h2 := congrArg
          (fun x => (Limits.PreservesKernel.iso
            (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (n + 1))
            (augmentedTotalπK D K ν hcoh)).hom ≫ x) h1
        exact h2.trans (hPKι (n + 1))
      -- The inclusion is a chain map from `D.total` (shifted) into `D⁺.total`.
      have hj := augmentedTotalSES_X₁_extendComponent_comm_aux D K ν hcoh m
      -- Chain-map property of the kernel inclusion.
      have hcomm : (Limits.kernel.ι (augmentedTotalπK D K ν hcoh)).f (m + 1) ≫
            ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).d (m + 1) (m + 1 + 1)
          = (augmentedTotalSES D K ν hcoh).X₁.d (m + 1) (m + 1 + 1) ≫
            (Limits.kernel.ι (augmentedTotalπK D K ν hcoh)).f (m + 1 + 1) :=
        (Limits.kernel.ι (augmentedTotalπK D K ν hcoh)).comm (m + 1) (m + 1 + 1)
      -- The crux: fold the two section identities and the chain-map property together,
      -- keeping the `PreservesKernel.iso` object representation uniform on both sides.
      have keyeq :
          ((Limits.PreservesKernel.iso
                (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (m + 1))
                (augmentedTotalπK D K ν hcoh)).hom ≫
              (Limits.kernelIsIsoComp (augmentedTotalXIsoSucc D K ν hcoh m).hom
                  Limits.biprod.fst).hom ≫
                kernelBiprodFstIso.hom ≫ Limits.biprod.inr ≫
                  (augmentedTotalXIsoSucc D K ν hcoh m).inv) ≫
              ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).d (m + 1) (m + 1 + 1)
            = (augmentedTotalSES D K ν hcoh).X₁.d (m + 1) (m + 1 + 1) ≫
              (Limits.PreservesKernel.iso
                  (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (m + 1 + 1))
                  (augmentedTotalπK D K ν hcoh)).hom ≫
                (Limits.kernelIsIsoComp (augmentedTotalXIsoSucc D K ν hcoh (m + 1)).hom
                    Limits.biprod.fst).hom ≫
                  kernelBiprodFstIso.hom ≫ Limits.biprod.inr ≫
                    (augmentedTotalXIsoSucc D K ν hcoh (m + 1)).inv :=
        (congrArg (fun x => x ≫ ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).d
            (m + 1) (m + 1 + 1)) (sec m)).trans
          (hcomm.trans
            (congrArg (fun x => (augmentedTotalSES D K ν hcoh).X₁.d (m + 1) (m + 1 + 1) ≫ x)
              (sec (m + 1))).symm)
      rw [← cancel_mono (Limits.biprod.inr ≫
        (augmentedTotalXIsoSucc D K ν hcoh (m + 1)).inv)]
      calc ((Limits.PreservesKernel.iso
                (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (m + 1))
                (augmentedTotalπK D K ν hcoh)).hom ≫
              (Limits.kernelIsIsoComp (augmentedTotalXIsoSucc D K ν hcoh m).hom
                  Limits.biprod.fst).hom ≫
                kernelBiprodFstIso.hom ≫ (D.total (ComplexShape.up ℕ)).d m (m + 1)) ≫
              (Limits.biprod.inr ≫ (augmentedTotalXIsoSucc D K ν hcoh (m + 1)).inv)
            = (Limits.PreservesKernel.iso
                  (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (m + 1))
                  (augmentedTotalπK D K ν hcoh)).hom ≫
                (Limits.kernelIsIsoComp (augmentedTotalXIsoSucc D K ν hcoh m).hom
                    Limits.biprod.fst).hom ≫
                  kernelBiprodFstIso.hom ≫
                    ((D.total (ComplexShape.up ℕ)).d m (m + 1) ≫
                      (Limits.biprod.inr ≫ (augmentedTotalXIsoSucc D K ν hcoh (m + 1)).inv)) := by
              simp only [Category.assoc]
        _ = (Limits.PreservesKernel.iso
                  (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (m + 1))
                  (augmentedTotalπK D K ν hcoh)).hom ≫
                (Limits.kernelIsIsoComp (augmentedTotalXIsoSucc D K ν hcoh m).hom
                    Limits.biprod.fst).hom ≫
                  kernelBiprodFstIso.hom ≫
                    ((Limits.biprod.inr ≫ (augmentedTotalXIsoSucc D K ν hcoh m).inv) ≫
                      ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).d (m + 1)
                        (m + 1 + 1)) := by rw [hj]
        -- (associativity regroup)
        _ = ((Limits.PreservesKernel.iso
                  (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (m + 1))
                  (augmentedTotalπK D K ν hcoh)).hom ≫
                (Limits.kernelIsIsoComp (augmentedTotalXIsoSucc D K ν hcoh m).hom
                    Limits.biprod.fst).hom ≫
                  kernelBiprodFstIso.hom ≫ Limits.biprod.inr ≫
                    (augmentedTotalXIsoSucc D K ν hcoh m).inv) ≫
                ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).d (m + 1)
                  (m + 1 + 1) := by simp only [Category.assoc]
        _ = (augmentedTotalSES D K ν hcoh).X₁.d (m + 1) (m + 1 + 1) ≫
                ((Limits.PreservesKernel.iso
                    (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (m + 1 + 1))
                    (augmentedTotalπK D K ν hcoh)).hom ≫
                  (Limits.kernelIsIsoComp (augmentedTotalXIsoSucc D K ν hcoh (m + 1)).hom
                      Limits.biprod.fst).hom ≫
                    kernelBiprodFstIso.hom ≫ Limits.biprod.inr ≫
                      (augmentedTotalXIsoSucc D K ν hcoh (m + 1)).inv) := keyeq
        _ = ((augmentedTotalSES D K ν hcoh).X₁.d (m + 1) (m + 1 + 1) ≫
                (Limits.PreservesKernel.iso
                    (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (m + 1 + 1))
                    (augmentedTotalπK D K ν hcoh)).hom ≫
                  (Limits.kernelIsIsoComp (augmentedTotalXIsoSucc D K ν hcoh (m + 1)).hom
                      Limits.biprod.fst).hom ≫
                    kernelBiprodFstIso.hom) ≫
                (Limits.biprod.inr ≫ (augmentedTotalXIsoSucc D K ν hcoh (m + 1)).inv) := by
              simp only [Category.assoc]
    exact (reassoc_of% core) _

/-- **Complex-level suspension identification** for the edge-cone kernel
subcomplex.  The kernel subcomplex `ker(πK)` of the edge SES
`0 → ker → D⁺.total → K → 0` is (degreewise) the suspension of `D.total`,
realised as its extension along `natShiftEmbedding`: a zero object in degree `0`
and `(D.total).X m` in degree `m+1` (the `i ≥ 1` summands of `D⁺.total`),
matching the differentials.

Proof deferred to child
`foundations-8-3-4-1-3-3-1-2-3-1-1-1-1-3-2-1-1-3-3-4-1-4-3-1-1-1`. -/
-- blueprint.tex foundations (edge cone / suspension; endgame of
-- `quasiIso_of_rowwise_quasiIso`)
@[irreducible] noncomputable def augmentedTotalSES_X₁_isoExtend
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1)) :
    (augmentedTotalSES D K ν hcoh).X₁ ≅
      (D.total (ComplexShape.up ℕ)).extend natShiftEmbedding :=
  HomologicalComplex.Hom.isoOfComponents
    (augmentedTotalSES_X₁_extendComponentIso D K ν hcoh)
    (augmentedTotalSES_X₁_extendComponent_comm D K ν hcoh)

/-- **Sealed total-homology object.**  A single named term for the homology
object `H_n(D.total)`, used as the shared codomain of the suspension iso
(`augmentedTotalSES_X₁_suspensionIso`) and of the `∃`-pairing in
`homologyMap_e_eq_augmentedTotalδ_comp`.  Marking it `@[irreducible]` stops
`isDefEq` from unfolding the total-complex graded-object tower at the pairing
site: because both occurrences are literally `totalHomologyObj D n`, the
defeq check matches their heads/arguments syntactically (`f a =?= f a`) and
never unfolds to `(D.total).homology n`, so it does not structurally compare
two independently-elaborated copies of that object through
`GradedObject.mapObjFun`/`getColimitCocone` (the source of the unbounded `whnf`
blow-up — see the `…-perf` task notes).  Tagged `@[implicit_reducible]` (a pure alias of
`(D.total).homology n`) so the definitional bridge `totalHomologyObj_eq` and the
surrounding iso/eq statements typecheck at `.implicit` transparency; sealing it
`@[irreducible]` instead blocks those bridges. -/
-- blueprint.tex foundations (edge cone / suspension; endgame of
-- `quasiIso_of_rowwise_quasiIso`) — perf layer, no new math
@[implicit_reducible] noncomputable def totalHomologyObj
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (n : ℕ) : ModuleCat.{v} k :=
  (D.total (ComplexShape.up ℕ)).homology n

/-- `totalHomologyObj D n` is definitionally `H_n(D.total)`; this bridge lets
consumers transport along the sealed boundary when they genuinely need the
unfolded object. -/
theorem totalHomologyObj_eq
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (n : ℕ) :
    totalHomologyObj D n = (D.total (ComplexShape.up ℕ)).homology n := rfl

/-! ### Sealed edge-cone layer (perf scaffolding for the `∃`-pairing)

The declarations below are the *sealed layer* requested by the `…-perf-3`
performance task: named wrappers (with `rfl`-bridges) for the edge-SES
connecting map `δ`, the kernel-subcomplex homology object `H_{n+1}(ker πK)`,
and the edge homology map `H_n(e)`, plus a generic `exists_iso_factor`
packager.  They are consumed by the `∃`-pairing
`homologyMap_e_eq_augmentedTotalδ_comp`; see that lemma and the task notes for
the elaboration status.  They introduce **no new mathematics** (each is
definitionally its raw counterpart, witnessed by the `…_eq` bridge). -/

/-- **Sealed kernel-subcomplex homology object** `H_{n+1}(ker πK)` — the domain
of the suspension iso and the codomain of the edge-SES connecting map.  Kept a
plain (semireducible) `def` so its module universe stays inferable. -/
-- blueprint.tex foundations (edge cone / suspension) — perf layer, no new math
noncomputable def augmentedTotalSESKerHomology
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (n : ℕ) : ModuleCat.{v} k :=
  (augmentedTotalSES D K ν hcoh).X₁.homology (n + 1)

/-- Bridge: `augmentedTotalSESKerHomology` is definitionally `H_{n+1}(ker πK)`. -/
theorem augmentedTotalSESKerHomology_eq
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (n : ℕ) :
    augmentedTotalSESKerHomology D K ν hcoh n =
      (augmentedTotalSES D K ν hcoh).X₁.homology (n + 1) := rfl

/-- **Sealed edge homology map** `H_n(e)` with sealed codomain `totalHomologyObj`.
Raw `HomologicalComplex.homologyMap e n` has codomain `(D.total).homology n`;
naming it fixes the codomain to `totalHomologyObj D n`, removing the one object
mismatch that otherwise forces `isDefEq` out of its syntactic fast path. -/
-- blueprint.tex foundations (edge cone / H(e)) — perf layer, no new math
noncomputable def augmentedEdgeHomologyMap
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (e : K ⟶ D.total (ComplexShape.up ℕ))
    (n : ℕ) :
    K.homology n ⟶ totalHomologyObj D n :=
  HomologicalComplex.homologyMap e n

/-- Bridge: `augmentedEdgeHomologyMap` is definitionally `H_n(e)`. -/
theorem augmentedEdgeHomologyMap_eq
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (e : K ⟶ D.total (ComplexShape.up ℕ))
    (n : ℕ) :
    augmentedEdgeHomologyMap D K e n = HomologicalComplex.homologyMap e n := rfl

/-- **Sealed edge-SES connecting map** `δ : H_n(K) ⟶ H_{n+1}(ker πK)`.
The raw term is built via `Exists.choose` over the `ComplexShape.up ℕ`-`Rel`
decidability tower and the total differential; naming it lets the pairing site
compare it by a syntactic head match once it is sealed `@[irreducible]`. -/
-- blueprint.tex foundations (edge cone / connecting map) — perf layer, no new math
noncomputable def augmentedTotalSESδ
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (n : ℕ) :
    K.homology n ⟶ augmentedTotalSESKerHomology D K ν hcoh n :=
  (augmentedTotalSES_shortExact D K ν hcoh).δ n (n + 1)
    (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)

/-- Bridge: `augmentedTotalSESδ` is definitionally the raw SES connecting map. -/
theorem augmentedTotalSESδ_eq
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (n : ℕ) :
    augmentedTotalSESδ D K ν hcoh n =
      (augmentedTotalSES_shortExact D K ν hcoh).δ n (n + 1)
        (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl) := rfl

/-- Generic packaging of a factorisation `f = δ ≫ iso.hom` into `∃`-form.
Stated abstractly so its body carries no total-complex machinery. -/
theorem exists_iso_factor {C : Type*} [CategoryTheory.Category C]
    {A B E : C} (f : A ⟶ E) (δ : A ⟶ B) (iso : B ≅ E) (h : f = δ ≫ iso.hom) :
    ∃ φ : B ≅ E, f = δ ≫ φ.hom :=
  ⟨iso, h⟩

/-- **Suspension identification** for the edge-cone kernel subcomplex.
The kernel subcomplex `ker(πK)` of the edge SES `0 → ker → D⁺.total → K → 0`
is degreewise `(D.total)⟦1⟧` (amputated at `0` on `ℕ`: `ker(πK).X (m+1) ≅
(D.total).X m` on the `i ≥ 1` summands and `ker(πK).X 0 ≅ 0`), matching the
differentials, so its homology is that of `D.total` shifted by one:
`H_{n+1}(ker(πK)) ≅ H_n(D.total)`.

Construction deferred to child
`foundations-8-3-4-1-3-3-1-2-3-1-1-1-1-3-2-1-1-3-3-4-1-4-3-1-1`. -/
-- blueprint.tex foundations (edge cone / suspension; endgame of
-- `quasiIso_of_rowwise_quasiIso`)
@[irreducible] noncomputable def augmentedTotalSES_X₁_suspensionIso
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (n : ℕ) :
    (augmentedTotalSES D K ν hcoh).X₁.homology (n + 1) ≅
      totalHomologyObj D n :=
  -- Machine-checked reduction: transport homology along the complex-level
  -- suspension iso (`augmentedTotalSES_X₁_isoExtend`, child `…-1`), then apply
  -- the Mathlib extend-homology iso, which supplies the degree-shift
  -- `(D.total).extend e).homology (n+1) ≅ (D.total).homology n` for free.
  (HomologicalComplex.homologyFunctor (ModuleCat.{v} k) (ComplexShape.up ℕ) (n + 1)).mapIso
      (augmentedTotalSES_X₁_isoExtend D K ν hcoh) ≪≫
    HomologicalComplex.extendHomologyIso (D.total (ComplexShape.up ℕ)) natShiftEmbedding
      (j := n) (j' := n + 1) rfl

/-- **Degreewise section of the edge projection `augmentedTotalπK`.**
In degree `0` it is the inverse of the summand iso `augmentedTotalXIsoZero`; in
degree `m+1` it is the biproduct inclusion `biprod.inl` of the `K.X (m+1)`
summand followed by the inverse of `augmentedTotalXIsoSucc`.  This is a purely
degreewise (NOT a chain-map) fact used to supply the middle-object lift required
by `ShortComplex.ShortExact.δ_eq` in the snake proof. -/
-- blueprint.tex foundations (augmented-row resolution, endgame of
-- `quasiIso_of_rowwise_quasiIso`); degreewise splitting of the quotient edge map
noncomputable def augmentedTotalπKSection
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (n : ℕ) :
    K.X n ⟶ ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).X n :=
  match n with
  | 0 => (augmentedTotalXIsoZero D K ν hcoh).inv
  | (m + 1) => Limits.biprod.inl ≫ (augmentedTotalXIsoSucc D K ν hcoh m).inv

/-- The degreewise section property: `augmentedTotalπKSection` is a right inverse
of `augmentedTotalπK` in each degree. -/
-- blueprint.tex foundations (augmented-row resolution, endgame of
-- `quasiIso_of_rowwise_quasiIso`)
@[simp] lemma augmentedTotalπKSection_comp
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (n : ℕ) :
    augmentedTotalπKSection D K ν hcoh n ≫ (augmentedTotalπK D K ν hcoh).f n
      = 𝟙 (K.X n) := by
  cases n with
  | zero =>
    dsimp only [augmentedTotalπKSection, augmentedTotalπK]
    exact (augmentedTotalXIsoZero D K ν hcoh).inv_hom_id
  | succ m =>
    change (Limits.biprod.inl ≫ (augmentedTotalXIsoSucc D K ν hcoh m).inv) ≫
        ((augmentedTotalXIsoSucc D K ν hcoh m).hom ≫ Limits.biprod.fst) = 𝟙 (K.X (m + 1))
    rw [Category.assoc, Iso.inv_hom_id_assoc, Limits.biprod.inl_fst]

/-- **Edge-map component of `section ≫ total d`.**

The degreewise section `augmentedTotalπKSection` lands in the `K.X n` summand of
the augmented total complex (the inner-degree-`0` slot of row `n`).  Applying the
total differential and reading off the `D`-part of the summand splitting
`augmentedTotalXIsoSucc` recovers the edge map `e.f n`, up to the total-complex
Koszul sign `ε₂⟨n,0⟩ = (up ℕ).ε n = (-1)^n` of the vertical (augmentation)
differential.

Only the vertical piece `d₂` survives `biprod.snd`: the horizontal piece `d₁`
(the row differential `K.d n (n+1)`) lands in the `K`-summand and is killed by
`biprod.snd`; the vertical piece is the augmentation `(ν n).f 0`, matched via
`hedge`.  This is a purely degreewise (NON-homological) identity supplying the
boundary lift `x₁` for `ShortComplex.ShortExact.δ_eq` in the snake proof. -/
-- blueprint.tex foundations (augmented-row resolution, endgame of
-- `quasiIso_of_rowwise_quasiIso`); D-part of `section ≫ total d = e up to sign`
lemma augmentedTotalπKSection_comp_total_d_snd
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (e : K ⟶ D.total (ComplexShape.up ℕ))
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (hedge : ∀ p, e.f p =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X p)).inv ≫
        (ν p).f 0 ≫ D.ιTotal (ComplexShape.up ℕ) p 0 p (by simp))
    (n : ℕ) :
    augmentedTotalπKSection D K ν hcoh n
        ≫ ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).d n (n + 1)
        ≫ (augmentedTotalXIsoSucc D K ν hcoh n).hom ≫ Limits.biprod.snd
      = (ComplexShape.up ℕ).ε n • e.f n := by
  -- The section is the `K`-slot inclusion `ιTotal n 0 n` (both `n = 0` and
  -- `n = m+1` cases collapse to it via `biprod.inl_desc` / `Iso.inv`).
  have hsec : augmentedTotalπKSection D K ν hcoh n =
      (augmentedBicomplex D K ν hcoh).ιTotal (ComplexShape.up ℕ) n 0 n (by simp) := by
    cases n with
    | zero => rfl
    | succ m =>
      change Limits.biprod.inl ≫ (augmentedTotalXIsoSucc D K ν hcoh m).inv = _
      simp only [augmentedTotalXIsoSucc, Limits.biprod.inl_desc]
      exact rfl
  have relq : (ComplexShape.up ℕ).Rel 0 1 := rfl
  have relp : (ComplexShape.up ℕ).Rel n (n + 1) := rfl
  have hε1 : (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      ⟨n, 0⟩) = 1 := rfl
  -- The surviving vertical piece is `augmentedRowd n (ν n) 0 = ν`-augmentation.
  have hrow : ((augmentedBicomplex D K ν hcoh).X n).d 0 1 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X n)).inv ≫ (ν n).f 0 := by
    change (augmentedRow D K n (ν n)).d 0 1 = _
    rw [augmentedRow_d_succ]
    rfl
  -- Core computation, stated on the genuinely-typed `ιTotal` (domain
  -- `(D⁺.X n).X 0`) so the `ι_D₁`/`ι_D₂` summand rewrites match syntactically;
  -- `hsec` transports it back to the section (domain `K.X n`) up to defeq.
  have hkey : (augmentedBicomplex D K ν hcoh).ιTotal (ComplexShape.up ℕ) n 0 n (by simp)
        ≫ ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).d n (n + 1)
        ≫ (augmentedTotalXIsoSucc D K ν hcoh n).hom ≫ Limits.biprod.snd
      = (ComplexShape.up ℕ).ε n • e.f n := by
    -- Expand `total d` into `D₁ + D₂` and read off the summand formulae (mirrors
    -- `augmentedTotalπK.comm'`).
    have hd : (augmentedBicomplex D K ν hcoh).ιTotal (ComplexShape.up ℕ) n 0 n (by simp) ≫
          ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).d n (n + 1) =
        (augmentedBicomplex D K ν hcoh).d₁ (ComplexShape.up ℕ) n 0 (n + 1) +
          (augmentedBicomplex D K ν hcoh).d₂ (ComplexShape.up ℕ) n 0 (n + 1) := by
      dsimp only [HomologicalComplex₂.total]
      rw [Preadditive.comp_add]
      rw [HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
    rw [← Category.assoc, hd]
    rw [Preadditive.add_comp]
    rw [(augmentedBicomplex D K ν hcoh).d₁_eq (ComplexShape.up ℕ) relp 0 (n + 1)
        (show n + 1 + 0 = n + 1 by omega),
      (augmentedBicomplex D K ν hcoh).d₂_eq (ComplexShape.up ℕ) n relq (n + 1)
        (show n + (0 + 1) = n + 1 by omega)]
    -- Distribute the scalars (mirrors `outerTrunc1` chain-map reduction in
    -- `TotalComplexQuasiIso`).
    simp only [Linear.units_smul_comp, Category.assoc]
    -- The horizontal `d₁` piece hits the `K`-summand (`biprod.inl`) and is killed
    -- by `biprod.snd`; the vertical `d₂` piece hits the `D`-summand (`biprod.inr`)
    -- and survives, giving `D.ιTotal n 0 n`.
    have hA : (augmentedBicomplex D K ν hcoh).ιTotal (ComplexShape.up ℕ) (n + 1) 0 (n + 1)
            (by simp)
          ≫ (augmentedTotalXIsoSucc D K ν hcoh n).hom ≫ Limits.biprod.snd = 0 := by
      simp only [augmentedTotalXIsoSucc, HomologicalComplex₂.ι_totalDesc_assoc,
        Category.assoc, Limits.biprod.inl_snd, comp_zero]
    have hB : (augmentedBicomplex D K ν hcoh).ιTotal (ComplexShape.up ℕ) n 1 (n + 1)
            (by simp)
          ≫ (augmentedTotalXIsoSucc D K ν hcoh n).hom ≫ Limits.biprod.snd =
        D.ιTotal (ComplexShape.up ℕ) n 0 n (by simp) := by
      simp only [augmentedTotalXIsoSucc, HomologicalComplex₂.ι_totalDesc_assoc,
        Category.assoc, Limits.biprod.inr_snd, Category.comp_id]
      exact rfl
    simp only [hA, hB, hε1, comp_zero, smul_zero, zero_add]
    rw [hrow, hedge n]
    have hε2 : (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        ⟨n, 0⟩) = (ComplexShape.up ℕ).ε n := rfl
    rw [hε2]
    congr 1
  rw [hsec]
  exact hkey

/-- **Boundary lift `x₁` for the augmented edge snake.**

The unique lift through the degreewise mono `f.f (n+1) = (kernel.ι πK).f (n+1)`
of the middle-object boundary `x₂ ≫ (D⁺.total).d n (n+1)`, where
`x₂ := K.iCycles n ≫ augmentedTotalπKSection …`.  It is built via the degreewise
kernel API: evaluation at `n+1` preserves the kernel defining `X₁`, so the lift
is `kernel.lift` of the boundary followed by `PreservesKernel.iso.inv`.  This is
the `x₁` witness fed to `ShortComplex.ShortExact.δ_eq` in the snake proof. -/
-- blueprint.tex foundations (augmented-row resolution, endgame of
-- `quasiIso_of_rowwise_quasiIso`); boundary lift for the snake `δ_eq`
@[implicit_reducible] noncomputable def augmentedEdgeBoundaryLift
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (n : ℕ) :
    K.cycles n ⟶ (augmentedTotalSES D K ν hcoh).X₁.X (n + 1) := by
  exact Limits.kernel.lift
      ((HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (n + 1)).map
        (augmentedTotalπK D K ν hcoh))
      (K.iCycles n ≫ augmentedTotalπKSection D K ν hcoh n ≫
        ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).d n (n + 1))
      (by
        -- `x₂ ≫ d ≫ πK.f (n+1) = x₂ ≫ πK.f n ≫ K.d = iCycles ≫ K.d = 0`.
        change (K.iCycles n ≫ augmentedTotalπKSection D K ν hcoh n ≫
            ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).d n (n + 1)) ≫
            (augmentedTotalπK D K ν hcoh).f (n + 1) = 0
        rw [Category.assoc, Category.assoc,
          ← (augmentedTotalπK D K ν hcoh).comm n (n + 1),
          ← Category.assoc (augmentedTotalπKSection D K ν hcoh n),
          augmentedTotalπKSection_comp, Category.id_comp, K.iCycles_d n (n + 1)]) ≫
    (Limits.PreservesKernel.iso
      (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (n + 1))
      (augmentedTotalπK D K ν hcoh)).inv

/-- The defining equation of `augmentedEdgeBoundaryLift`: composed with the
degreewise mono `f.f (n+1)` it recovers the middle-object boundary. -/
-- blueprint.tex foundations (augmented-row resolution, endgame of
-- `quasiIso_of_rowwise_quasiIso`)
lemma augmentedEdgeBoundaryLift_comp_f
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (n : ℕ) :
    augmentedEdgeBoundaryLift D K ν hcoh n ≫
        (Limits.kernel.ι (augmentedTotalπK D K ν hcoh)).f (n + 1)
      = K.iCycles n ≫ augmentedTotalπKSection D K ν hcoh n ≫
          ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).d n (n + 1) := by
  unfold augmentedEdgeBoundaryLift
  rw [show (Limits.kernel.ι (augmentedTotalπK D K ν hcoh)).f (n + 1)
        = (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (n + 1)).map
            (Limits.kernel.ι (augmentedTotalπK D K ν hcoh)) from rfl,
    Category.assoc, Limits.PreservesKernel.iso_inv_ι, Limits.kernel.lift_ι]

/-- **Cycle reduction `δ_eq` for the augmented edge SES.**
Applying `ShortComplex.ShortExact.δ_eq` at `(i,j,k) = (n, n+1, n+2)` with
`x₃ = K.iCycles n`, `x₂ = K.iCycles n ≫ section` and `x₁ = augmentedEdgeBoundaryLift`,
then cancelling the leading `K.liftCycles (K.iCycles n) … = 𝟙`, expresses the
composite `K.homologyπ ≫ δ` as a `liftCycles`/`homologyπ` of the boundary lift. -/
-- blueprint.tex foundations (augmented-row resolution, endgame of
-- `quasiIso_of_rowwise_quasiIso`); first half of the snake glue
lemma augmentedTotalSES_homologyπ_comp_δ
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (n : ℕ) :
    K.homologyπ n ≫ (augmentedTotalSES_shortExact D K ν hcoh).δ n (n + 1) rfl
      = (augmentedTotalSES D K ν hcoh).X₁.liftCycles
          (augmentedEdgeBoundaryLift D K ν hcoh n) (n + 2)
            ((ComplexShape.up ℕ).next_eq' (rfl : (ComplexShape.up ℕ).Rel (n + 1) (n + 2)))
            (by
              have : Mono ((augmentedTotalSES D K ν hcoh).f.f (n + 2)) := by
                have heq : (augmentedTotalSES D K ν hcoh).f.f (n + 2)
                    = (Limits.PreservesKernel.iso
                        (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (n + 2))
                        (augmentedTotalπK D K ν hcoh)).hom ≫
                      Limits.kernel.ι ((augmentedTotalπK D K ν hcoh).f (n + 2)) := by
                  rw [Limits.PreservesKernel.iso_hom]
                  exact (Limits.kernelComparison_comp_ι (augmentedTotalπK D K ν hcoh)
                    (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (n + 2))).symm
                rw [heq]; infer_instance
              apply (cancel_mono ((augmentedTotalSES D K ν hcoh).f.f (n + 2))).1
              rw [zero_comp, Category.assoc,
                ← (augmentedTotalSES D K ν hcoh).f.comm (n + 1) (n + 2)]
              change augmentedEdgeBoundaryLift D K ν hcoh n
                  ≫ ((Limits.kernel.ι (augmentedTotalπK D K ν hcoh)).f (n + 1)
                    ≫ ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).d
                        (n + 1) (n + 2)) = 0
              rw [← Category.assoc, augmentedEdgeBoundaryLift_comp_f, Category.assoc,
                Category.assoc, HomologicalComplex.d_comp_d, comp_zero, comp_zero])
        ≫ (augmentedTotalSES D K ν hcoh).X₁.homologyπ (n + 1) := by
  have hδ := (augmentedTotalSES_shortExact D K ν hcoh).δ_eq n (n + 1) rfl
    (K.iCycles n) (K.iCycles_d n (n + 1))
    (K.iCycles n ≫ augmentedTotalπKSection D K ν hcoh n)
    (by
      change K.iCycles n ≫ augmentedTotalπKSection D K ν hcoh n ≫
          (augmentedTotalπK D K ν hcoh).f n = K.iCycles n
      rw [augmentedTotalπKSection_comp, Category.comp_id])
    (augmentedEdgeBoundaryLift D K ν hcoh n)
    (by
      change augmentedEdgeBoundaryLift D K ν hcoh n
          ≫ (Limits.kernel.ι (augmentedTotalπK D K ν hcoh)).f (n + 1)
        = K.iCycles n ≫ augmentedTotalπKSection D K ν hcoh n
          ≫ ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).d n (n + 1)
      rw [augmentedEdgeBoundaryLift_comp_f])
    (n + 2) ((ComplexShape.up ℕ).next_eq' (rfl : (ComplexShape.up ℕ).Rel (n + 1) (n + 2)))
  have heq : (augmentedTotalSES D K ν hcoh).X₃.liftCycles (K.iCycles n) (n + 1)
        ((ComplexShape.up ℕ).next_eq' (rfl : (ComplexShape.up ℕ).Rel n (n + 1)))
        (K.iCycles_d n (n + 1))
      = 𝟙 ((augmentedTotalSES D K ν hcoh).X₃.cycles n) := by
    change (augmentedTotalSES D K ν hcoh).X₃.liftCycles
        ((augmentedTotalSES D K ν hcoh).X₃.iCycles n) (n + 1) _ _ = 𝟙 _
    refine (cancel_mono ((augmentedTotalSES D K ν hcoh).X₃.iCycles n)).1 ?_
    rw [Category.id_comp, HomologicalComplex.liftCycles_i]
  simp only [heq] at hδ
  exact hδ

/-- **D-component of the suspension component iso.**  Composing the degree-`n+1`
component iso `augmentedTotalSES_X₁_extendComponentIso` with the extension summand
iso `extendXIso` (which identifies `((D.total).extend natShiftEmbedding).X (n+1)`
with `(D.total).X n`) reads off the `D`-summand of the kernel subcomplex: it is
the kernel inclusion `(kernel.ι πK).f (n+1)` followed by the summand projection
`augmentedTotalXIsoSucc ≫ biprod.snd`.  This is the Step-E bridge between the
abstract suspension identification and the concrete boundary computation. -/
private lemma augmentedTotalSES_X₁_extendComponentIso_succ_comp_extendXIso
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (n : ℕ) :
    (augmentedTotalSES_X₁_extendComponentIso D K ν hcoh (n + 1)).hom ≫
        ((D.total (ComplexShape.up ℕ)).extendXIso natShiftEmbedding
          (show natShiftEmbedding.f n = n + 1 from rfl)).hom
      = (Limits.kernel.ι (augmentedTotalπK D K ν hcoh)).f (n + 1) ≫
          (augmentedTotalXIsoSucc D K ν hcoh n).hom ≫ Limits.biprod.snd := by
  rw [augmentedTotalSES_X₁_extendComponentIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- Goal: `PKiso.hom ≫ kernelIsIsoComp.hom ≫ kernelBiprodFstIso.hom = RHS`.
  have hcmp : Limits.kernelComparison (augmentedTotalπK D K ν hcoh)
        (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (n + 1))
      ≫ Limits.kernel.ι ((augmentedTotalXIsoSucc D K ν hcoh n).hom ≫ Limits.biprod.fst)
    = (Limits.kernel.ι (augmentedTotalπK D K ν hcoh)).f (n + 1) :=
    Limits.kernelComparison_comp_ι (augmentedTotalπK D K ν hcoh)
      (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (n + 1))
  -- `erw` (defeq up to default transparency) rather than `rw` (syntactic): under
  -- `@[expose] public section` the instance arguments of `kernelBiprodFstIso` synthesized inside
  -- the now-exposed surrounding defs differ from the lemma's canonical instances, so the folded
  -- `@[simps!]` lemma LHS no longer unifies at `rw`'s reducible transparency.
  erw [kernelBiprodFstIso_hom]
  rw [Limits.kernelIsIsoComp_hom, Limits.kernel.lift_ι_assoc,
    Limits.PreservesKernel.iso_hom]
  simp only [← Category.assoc]
  rw [hcmp]

/-- The boundary lift `augmentedEdgeBoundaryLift` is a cycle: composed with the
next differential of the kernel subcomplex `X₁` it vanishes.  This is the
well-definedness obligation for lifting it to `X₁.cycles (n+1)`.  Extracted as a
named lemma so consumers can pass it as the `liftCycles` witness without
re-running the `Mono`-synthesis. -/
-- blueprint.tex foundations (edge cone; boundary lift is a cycle)
lemma augmentedEdgeBoundaryLift_comp_d
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (n : ℕ) :
    augmentedEdgeBoundaryLift D K ν hcoh n
        ≫ (augmentedTotalSES D K ν hcoh).X₁.d (n + 1) (n + 2) = 0 := by
  have : Mono ((augmentedTotalSES D K ν hcoh).f.f (n + 2)) := by
    have heq : (augmentedTotalSES D K ν hcoh).f.f (n + 2)
        = (Limits.PreservesKernel.iso
            (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (n + 2))
            (augmentedTotalπK D K ν hcoh)).hom ≫
          Limits.kernel.ι ((augmentedTotalπK D K ν hcoh).f (n + 2)) := by
      rw [Limits.PreservesKernel.iso_hom]
      exact (Limits.kernelComparison_comp_ι (augmentedTotalπK D K ν hcoh)
        (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) (n + 2))).symm
    rw [heq]; infer_instance
  apply (cancel_mono ((augmentedTotalSES D K ν hcoh).f.f (n + 2))).1
  rw [zero_comp, Category.assoc,
    ← (augmentedTotalSES D K ν hcoh).f.comm (n + 1) (n + 2)]
  change augmentedEdgeBoundaryLift D K ν hcoh n
      ≫ ((Limits.kernel.ι (augmentedTotalπK D K ν hcoh)).f (n + 1)
        ≫ ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).d
            (n + 1) (n + 2)) = 0
  rw [← Category.assoc, augmentedEdgeBoundaryLift_comp_f, Category.assoc,
    Category.assoc, HomologicalComplex.d_comp_d, comp_zero, comp_zero]

/-- **Cycle-level matching identity** underlying Step E.  For any lift `L` of the
boundary lift `augmentedEdgeBoundaryLift` to `X₁`-cycles, transporting it through
the suspension identification on cycles (`cyclesMap isoExtend ≫ extendCyclesIso`)
recovers the Koszul-signed edge cycles map `ε n • cyclesMap e`.  Proved by
cancelling the mono `iCycles` and reducing to the degreewise computation
`augmentedTotalπKSection_comp_total_d_snd`.  Kept separate so the `X₁`/kernel
rewrites do not share elaboration with the suspension-iso proof term. -/
-- blueprint.tex foundations (edge cone; Step E cycle-level core)
private lemma augmentedTotalSES_cycleRep_matching
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (e : K ⟶ D.total (ComplexShape.up ℕ))
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (hedge : ∀ p, e.f p =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X p)).inv ≫
        (ν p).f 0 ≫ D.ιTotal (ComplexShape.up ℕ) p 0 p (by simp))
    (n : ℕ)
    (L : K.cycles n ⟶ (augmentedTotalSES D K ν hcoh).X₁.cycles (n + 1))
    (hL : L ≫ (augmentedTotalSES D K ν hcoh).X₁.iCycles (n + 1)
      = augmentedEdgeBoundaryLift D K ν hcoh n) :
    L ≫ HomologicalComplex.cyclesMap (augmentedTotalSES_X₁_isoExtend D K ν hcoh).hom (n + 1)
        ≫ ((D.total (ComplexShape.up ℕ)).extendCyclesIso natShiftEmbedding
            (natShiftEmbedding_f n)).hom
      = (ComplexShape.up ℕ).ε n • HomologicalComplex.cyclesMap e n := by
  refine (cancel_mono ((D.total (ComplexShape.up ℕ)).iCycles n)).1 ?_
  rw [Category.assoc, Category.assoc,
    HomologicalComplex.extendCyclesIso_hom_iCycles,
    ← Category.assoc (HomologicalComplex.cyclesMap _ _),
    HomologicalComplex.cyclesMap_i, Category.assoc,
    ← Category.assoc L, hL]
  -- `isoExtend.hom.f (n+1)` is the component iso; use its `D`-summand read-off.
  rw [show (augmentedTotalSES_X₁_isoExtend D K ν hcoh).hom.f (n + 1)
        = (augmentedTotalSES_X₁_extendComponentIso D K ν hcoh (n + 1)).hom from by
          rw [augmentedTotalSES_X₁_isoExtend]; rfl,
    augmentedTotalSES_X₁_extendComponentIso_succ_comp_extendXIso]
  simp only [← Category.assoc]
  rw [augmentedEdgeBoundaryLift_comp_f]
  rw [Linear.units_smul_comp, HomologicalComplex.cyclesMap_i]
  rw [Category.assoc, Category.assoc, Category.assoc,
    augmentedTotalπKSection_comp_total_d_snd D K e ν hcoh hedge n,
    Linear.comp_units_smul]

/-- **Step-E cycle-representative matching through the suspension iso.**

The cycle representative of the connecting map (the boundary lift
`augmentedEdgeBoundaryLift`, lifted to cycles and passed to homology), read
through the concrete suspension iso `augmentedTotalSES_X₁_suspensionIso`, equals
the Koszul-signed edge homology class `ε n • (cyclesMap e ≫ homologyπ)`.  This is
the second half of the snake glue for `augmentedTotalSES_δ_eq_homologyMap_e_aux`.

Proof: push `homologyπ` through the suspension iso via `homologyπ_naturality`
and `homologyπ_extendHomologyIso_hom`, reducing to a cycle-level identity that
(after cancelling the mono `iCycles`) is exactly the degreewise computation
`augmentedTotalπKSection_comp_total_d_snd` (which carries the `ε n` sign). -/
-- blueprint.tex foundations (edge cone / connecting map = H(e); endgame of
-- `quasiIso_of_rowwise_quasiIso`); Step E of the snake glue
lemma augmentedTotalSES_cycleRep_comp_suspensionIso
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (e : K ⟶ D.total (ComplexShape.up ℕ))
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (hedge : ∀ p, e.f p =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X p)).inv ≫
        (ν p).f 0 ≫ D.ιTotal (ComplexShape.up ℕ) p 0 p (by simp))
    (n : ℕ) :
    ((augmentedTotalSES D K ν hcoh).X₁.liftCycles
        (augmentedEdgeBoundaryLift D K ν hcoh n) (n + 2)
          ((ComplexShape.up ℕ).next_eq' (rfl : (ComplexShape.up ℕ).Rel (n + 1) (n + 2)))
          (augmentedEdgeBoundaryLift_comp_d D K ν hcoh n)
      ≫ (augmentedTotalSES D K ν hcoh).X₁.homologyπ (n + 1))
      ≫ (augmentedTotalSES_X₁_suspensionIso D K ν hcoh n).hom
    = (ComplexShape.up ℕ).ε n •
        (HomologicalComplex.cyclesMap e n ≫ (D.total (ComplexShape.up ℕ)).homologyπ n) := by
  -- Abbreviations.
  set LC := (augmentedTotalSES D K ν hcoh).X₁.liftCycles
      (augmentedEdgeBoundaryLift D K ν hcoh n) (n + 2)
        ((ComplexShape.up ℕ).next_eq' (rfl : (ComplexShape.up ℕ).Rel (n + 1) (n + 2)))
        (augmentedEdgeBoundaryLift_comp_d D K ν hcoh n) with hLC
  -- Unfold the sealed homology object so the goal's equation type is the raw
  -- `(D.total).homology n` (otherwise `totalHomologyObj` blocks `rw` motives).
  simp only [totalHomologyObj]
  -- Unfold the suspension iso to a clean `homologyMap ≫ extendHomologyIso` form
  -- (definitional, but with our own `rfl` proof term for the degree shift so the
  -- downstream `extendCyclesIso` matches `hcyc`).
  have hsusp : (augmentedTotalSES_X₁_suspensionIso D K ν hcoh n).hom
      = HomologicalComplex.homologyMap (augmentedTotalSES_X₁_isoExtend D K ν hcoh).hom (n + 1)
        ≫ ((D.total (ComplexShape.up ℕ)).extendHomologyIso natShiftEmbedding
            (natShiftEmbedding_f n)).hom := by
    rw [augmentedTotalSES_X₁_suspensionIso]; rfl
  rw [hsusp, Category.assoc, HomologicalComplex.homologyπ_naturality_assoc]
  rw [HomologicalComplex.homologyπ_extendHomologyIso_hom]
  -- Cycle-level identity (extracted lemma), matched after cancelling `iCycles`.
  have hcyc := augmentedTotalSES_cycleRep_matching D K e ν hcoh hedge n LC
    (by rw [hLC, HomologicalComplex.liftCycles_i])
  rw [← Category.assoc (HomologicalComplex.cyclesMap _ _),
    ← Category.assoc LC, hcyc, Linear.units_smul_comp]

/-- **Standalone compatibility equality** (the mathematical core of
`augmentedTotalSES_δ_eq_homologyMap_e`).

This states the snake identity `H(e) = δ ≫ φ.hom` directly against the concrete
witness `φ := augmentedTotalSES_X₁_suspensionIso …`, i.e. *without* the outer
`∃` and the anonymous-constructor pairing.  The point (per session-2 recon in
the task notes) is that the `∃`-packaging with `refine ⟨witness, ?_⟩` triggers a
deterministic-timeout `isDefEq` blow-up as unification whnf-unfolds the augmented
bicomplex; giving the equality a declared type up front means the elaborator
never has to synthesise the pair's motive from the `∃`.

The remaining obligation is the pure snake computation (`δ_eq`/`liftCycles` API
plus the `hedge` edge factorisation), deferred to the proof child. -/
lemma augmentedTotalSES_δ_eq_homologyMap_e_aux
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (e : K ⟶ D.total (ComplexShape.up ℕ))
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (hedge : ∀ p, e.f p =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X p)).inv ≫
        (ν p).f 0 ≫ D.ιTotal (ComplexShape.up ℕ) p 0 p (by simp))
    (n : ℕ) :
    (HomologicalComplex.homologyMap e n : K.homology n ⟶ totalHomologyObj D n) =
      (ComplexShape.up ℕ).ε n •
        ((augmentedTotalSES_shortExact D K ν hcoh).δ n (n + 1)
          (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl) ≫
        (augmentedTotalSES_X₁_suspensionIso D K ν hcoh n).hom) := by
  -- Establish the two composite identities in their own (uniformly typed) `have`s
  -- so that the whole-goal `rw` never has to abstract a motive across the sealed
  -- `totalHomologyObj`/`(D.total).homology` type gap.
  -- Step B: naturality of `homologyπ` on the LHS.
  have h1 : K.homologyπ n ≫ HomologicalComplex.homologyMap e n
      = HomologicalComplex.cyclesMap e n ≫ (D.total (ComplexShape.up ℕ)).homologyπ n :=
    HomologicalComplex.homologyπ_naturality e n
  -- Steps C–E on the RHS composite `(homologyπ ≫ δ) ≫ suspensionIso.hom`:
  --   * rewrite `homologyπ ≫ δ` by the δ_eq reduction (child `…-1-4`);
  --   * match the cycle representative through the suspension iso (child `…-1-5`),
  --     contributing a second `ε n`.
  have h2 : (K.homologyπ n ≫ (augmentedTotalSES_shortExact D K ν hcoh).δ n (n + 1)
        (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl))
      ≫ (augmentedTotalSES_X₁_suspensionIso D K ν hcoh n).hom
      = (ComplexShape.up ℕ).ε n •
          (HomologicalComplex.cyclesMap e n ≫ (D.total (ComplexShape.up ℕ)).homologyπ n) := by
    rw [augmentedTotalSES_homologyπ_comp_δ,
      augmentedTotalSES_cycleRep_comp_suspensionIso D K e ν hcoh hedge n]
  -- Step A: cancel the epi `homologyπ` and combine.  `ε n • ε n = 1`.
  rw [← cancel_epi (K.homologyπ n), h1, Linear.comp_units_smul, ← Category.assoc, h2,
    smul_smul, Int.units_mul_self, one_smul]

section AugmentedTotalSESPackaging

-- Seal the concrete augmented-bicomplex/total/kernel construction while
-- elaborating the `∃`-packaging below.  Unification only ever needs the
-- *declared types* to match, but the default transparency lets `isDefEq`
-- whnf-unfold `augmentedRowX`/`augmentedRow`/`augmentedBicomplex`,
-- `HomologicalComplex₂.total` (→ `GradedObject.mapObj`/`colimit`) and
-- `augmentedTotalπK` (→ `kernel`), which diverges deterministically even at
-- 1e6 heartbeats (task notes, sessions 2–3).  With the snake helpers now
-- object-universe-polymorphic (prerequisite `…-2-1`), the sealed
-- anonymous-constructor pairing elaborates fast without pinning `obj = 0`.
attribute [local irreducible] augmentedRowX augmentedRow augmentedBicomplex
  HomologicalComplex₂.total augmentedTotalπK

/-- **Compatibility square** for the edge-cone connecting map.
Under the suspension identification `augmentedTotalSES_X₁_suspensionIso`, the
LES connecting homomorphism `δ` of the augmented edge SES (read from `K` to the
kernel subcomplex) equals the homology map induced by the edge map `e`.

Stated in `∃`-packaged form (with the suspension iso as the intended witness) so
that the downstream consumer `homologyMap_e_eq_augmentedTotalδ_comp` reduces to a
syntactic `exact`, avoiding the anonymous-constructor defeq blow-up.

The `∃`-pairing (packaging the standalone equality `augmentedTotalSES_δ_eq_
homologyMap_e_aux` above together with the concrete witness iso) is itself a
performance blocker: the anonymous-constructor `isDefEq` whnf-unfolds the
augmented bicomplex and hits a deterministic timeout even at 1e6 heartbeats and
with `augmentedRowX`/`augmentedRow`/`augmentedBicomplex` `local irreducible`
(confirmed session 3).  So the packaging is deferred to a dedicated perf child
`…-4-3-1-2-2`, and the snake math to `…-4-3-1-2-1`.

Proof deferred to child
`foundations-8-3-4-1-3-3-1-2-3-1-1-1-1-3-2-1-1-3-3-4-1-4-3-1-2`. -/
-- blueprint.tex foundations (edge cone / connecting map = H(e); endgame of
-- `quasiIso_of_rowwise_quasiIso`)
lemma augmentedTotalSES_δ_eq_homologyMap_e
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (e : K ⟶ D.total (ComplexShape.up ℕ))
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (hedge : ∀ p, e.f p =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X p)).inv ≫
        (ν p).f 0 ≫ D.ιTotal (ComplexShape.up ℕ) p 0 p (by simp))
    (n : ℕ) :
    ∃ φ : (augmentedTotalSES D K ν hcoh).X₁.homology (n + 1) ≅
        totalHomologyObj D n,
      (HomologicalComplex.homologyMap e n : K.homology n ⟶ totalHomologyObj D n) =
        (ComplexShape.up ℕ).ε n •
          ((augmentedTotalSES_shortExact D K ν hcoh).δ n (n + 1)
          (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl) ≫ φ.hom) :=
  -- The intended witness is `augmentedTotalSES_X₁_suspensionIso D K ν hcoh n`;
  -- the second component is the standalone snake identity
  -- `augmentedTotalSES_δ_eq_homologyMap_e_aux` (child `…-4-3-1-2-1`).  The
  -- `∃`-pairing is elaborated under the `local irreducible` seals of the
  -- enclosing `section AugmentedTotalSESPackaging`, which stop the total-complex
  -- `whnf`/`isDefEq` blow-up; with the snake helpers now
  -- object-universe-polymorphic (prerequisite `…-2-1`) there is no `obj = 0`
  -- pinning and the pairing elaborates fast.
  ⟨augmentedTotalSES_X₁_suspensionIso D K ν hcoh n,
    augmentedTotalSES_δ_eq_homologyMap_e_aux D K e ν hcoh hedge n⟩

end AugmentedTotalSESPackaging

/-- **Edge-cone connecting map identifies with `H(e)`.**
The connecting homomorphism of the augmented edge short exact sequence
`0 → ker(πK) → D⁺.total → K → 0` (`augmentedTotalSES`), read from `K` to the
kernel subcomplex `ker(πK) ≅ (D.total)⟦1⟧`, agrees — after the degreewise
suspension identification `H_{n+1}(ker(πK)) ≅ H_n(D.total)` — with the map on
homology induced by the edge map `e`.

This is the mapping-cone characterisation: `D⁺.total` is the (non-amputated)
edge cone of `e`, so the LES connecting map is `H(e)`.  The construction of the
suspension iso `φ` and the compatibility square is deferred to the proof child.

Proof deferred to child
`foundations-8-3-4-1-3-3-1-2-3-1-1-1-1-3-2-1-1-3-3-4-1-4-3-1`. -/
-- augmented-row infra (endgame of `quasiIso_of_rowwise_quasiIso`)
lemma homologyMap_e_eq_augmentedTotalδ_comp
    (D : HomologicalComplex₂ (ModuleCat.{v} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat.{v} k) ℕ)
    (e : K ⟶ D.total (ComplexShape.up ℕ))
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat.{v} k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (hedge : ∀ p, e.f p =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X p)).inv ≫
        (ν p).f 0 ≫ D.ιTotal (ComplexShape.up ℕ) p 0 p (by simp))
    (n : ℕ) :
    ∃ φ : (augmentedTotalSES D K ν hcoh).X₁.homology (n + 1) ≅
        totalHomologyObj D n,
      (HomologicalComplex.homologyMap e n : K.homology n ⟶ totalHomologyObj D n) =
        (ComplexShape.up ℕ).ε n •
          ((augmentedTotalSES_shortExact D K ν hcoh).δ n (n + 1)
          (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl) ≫ φ.hom) :=
  -- The `∃`-pairing is packaged *inside* `augmentedTotalSES_δ_eq_homologyMap_e`
  -- (whose conclusion is now this exact `∃`), so we discharge the goal with a
  -- single syntactic `exact`.  No anonymous constructor is elaborated here, so
  -- the total-complex `whnf`/`isDefEq` blow-up (see the `…-perf` task notes)
  -- never fires: the two statements are literally the same term.
  augmentedTotalSES_δ_eq_homologyMap_e D K e ν hcoh hedge n

/-- Scaling a morphism by a unit scalar preserves `IsIso` (inverse `u⁻¹ • inv f`). -/
private lemma isIso_units_smul {X Y : ModuleCat k} (u : ℤˣ) (f : X ⟶ Y) [IsIso f] :
    IsIso (u • f) :=
  ⟨⟨u⁻¹ • inv f, by
      rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, mul_inv_cancel,
        one_smul, IsIso.hom_inv_id], by
      rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, inv_mul_cancel,
        one_smul, IsIso.inv_hom_id]⟩⟩

/-- **Identification of the augmented total with the edge cone.**
Given the acyclicity of the total complex of the augmented bicomplex `D⁺`
(obtained from `total_acyclic_of_rows_acyclic` applied to the rowwise resolutions),
the edge map `e` is a quasi-isomorphism.  Mathematically `D⁺.total` places `K`
in the same total degrees as `D.total` (no amputation), so it is the genuine
edge cone of `e`; its acyclicity is the long-exact-sequence criterion for
`QuasiIso e`.

The LES criterion: acyclicity of the middle term `D⁺.total` makes the
connecting homomorphism `δ` of the augmented edge SES an isomorphism
(`ShortComplex.ShortExact.isIso_δ`); composing with the suspension
identification of `homologyMap_e_eq_augmentedTotalδ_comp` shows every
`homologyMap e n` is an isomorphism, i.e. `QuasiIso e`. -/
-- augmented-row infra (endgame of `quasiIso_of_rowwise_quasiIso`)
lemma quasiIso_of_augmentedBicomplex_total_acyclic
    (D : HomologicalComplex₂ (ModuleCat k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat k) ℕ)
    (e : K ⟶ D.total (ComplexShape.up ℕ))
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    (hcoh : ∀ p, ν p ≫ D.d p (p + 1) =
      (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).map (K.d p (p + 1)) ≫
        ν (p + 1))
    (hedge : ∀ p, e.f p =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X p)).inv ≫
        (ν p).f 0 ≫ D.ιTotal (ComplexShape.up ℕ) p 0 p (by simp))
    (hac : ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).Acyclic) :
    QuasiIso e := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  -- Factor `H(e)` through the SES connecting map `δ` and the suspension iso.
  obtain ⟨φ, hφ⟩ := @homologyMap_e_eq_augmentedTotalδ_comp k _ D _ K e ν hcoh hedge n
  rw [hφ]
  -- Acyclicity of the middle term `D⁺.total = augmentedTotalSES.X₂` makes `δ` iso.
  have hSE := augmentedTotalSES_shortExact D K ν hcoh
  have h1 : Limits.IsZero ((augmentedTotalSES D K ν hcoh).X₂.homology n) :=
    (hac n).isZero_homology
  have h2 : Limits.IsZero ((augmentedTotalSES D K ν hcoh).X₂.homology (n + 1)) :=
    (hac (n + 1)).isZero_homology
  have hδ : IsIso ((augmentedTotalSES_shortExact D K ν hcoh).δ n (n + 1)
      (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)) :=
    hSE.isIso_δ n (n + 1) _ h1 h2
  -- `H(e) n = ε n • (δ ≫ φ.hom)`; `δ ≫ φ.hom` is iso and scaling by the unit
  -- `ε n : ℤˣ` preserves `IsIso`.
  have : IsIso ((augmentedTotalSES_shortExact D K ν hcoh).δ n (n + 1)
      (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl) ≫ φ.hom) :=
    IsIso.comp_isIso' hδ inferInstance
  exact isIso_units_smul ((ComplexShape.up ℕ).ε n)
    ((augmentedTotalSES_shortExact D K ν hcoh).δ n (n + 1)
      (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl) ≫ φ.hom)

/-- **Acyclic assembly (rowwise).**
Let `D` be a first-quadrant `(up ℕ, up ℕ)`-bicomplex of `k`-modules, `K` an
augmenting cochain complex, and `e : K ⟶ D.total (up ℕ)` an edge chain map.
Suppose that for each outer index `p` the augmented row
`K.X p → D^{p,0} → D^{p,1} → ⋯` is a resolution, expressed as a `QuasiIso`
augmentation chain map `ν p : (single 0).obj (K.X p) ⟶ D.X p`, and that `e`
factors degreewise through the `q = 0` column via `ν` and `ιTotal`.
Then `e` is a quasi-isomorphism.

This is the two-column spectral-sequence collapse: with exact rows, the total
complex computes the homology of the augmenting complex `K`.

Proof deferred to child `foundations-8-3-4-1-3-3-1-2-3-1-1-1-1-3-2-1-1`. -/
theorem quasiIso_of_rowwise_quasiIso
    (D : HomologicalComplex₂ (ModuleCat k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat k) ℕ)
    (e : K ⟶ D.total (ComplexShape.up ℕ))
    (ν : ∀ p, (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj (K.X p) ⟶
      D.X p)
    [∀ p, QuasiIso (ν p)]
    (hedge : ∀ p, e.f p =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X p)).inv ≫
        (ν p).f 0 ≫ D.ιTotal (ComplexShape.up ℕ) p 0 p (by simp)) :
    QuasiIso e := by
  -- Sound assembly via the augmented-row-complex route (NOT mapping cones over
  -- `up ℕ`, which amputate degree 0 — see the section note above).  The
  -- coherence squares are forced (`rowwise_coherence`), so we may build the
  -- genuine augmented bicomplex `D⁺`, whose rows `A_p` are acyclic since each
  -- `ν p` is a `QuasiIso` (`augmentedRow_acyclic_of_quasiIso`).  Feeding these
  -- rows to `total_acyclic_of_rows_acyclic` (L3) yields `(D⁺.total).Acyclic`,
  -- and identifying `D⁺.total` with the edge cone of `e`
  -- (`quasiIso_of_augmentedBicomplex_total_acyclic`) concludes `QuasiIso e`.
  have hcoh := rowwise_coherence D K e ν hedge
  have hac : ((augmentedBicomplex D K ν hcoh).total (ComplexShape.up ℕ)).Acyclic :=
    total_acyclic_of_rows_acyclic _ (fun p => by
      rw [augmentedBicomplex_X]
      exact augmentedRow_acyclic_of_quasiIso D K p (ν p))
  exact quasiIso_of_augmentedBicomplex_total_acyclic D K e ν hcoh hedge hac

set_option backward.isDefEq.respectTransparency false in
/-- **Acyclic assembly (columnwise).**
The transpose of `quasiIso_of_rowwise_quasiIso`: if for each inner index `q` the
augmented column `K.X q → D^{0,q} → D^{1,q} → ⋯` (i.e. the `q`-th row of the
flipped bicomplex `D.flip`) is a resolution, and `e` factors degreewise through
the `p = 0` row via `ν` and `ιTotal`, then `e` is a quasi-isomorphism.

Obtained from the rowwise version applied to `D.flip` together with the flip
symmetry `HomologicalComplex₂.totalFlipIso` (whose sign `σ 0 p = (-1)^{0·p} = 1`
vanishes on the augmentation edge). -/
theorem quasiIso_of_columnwise_quasiIso
    (D : HomologicalComplex₂ (ModuleCat k) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (K : CochainComplex (ModuleCat k) ℕ)
    (e : K ⟶ D.total (ComplexShape.up ℕ))
    (ν : ∀ q, (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj (K.X q) ⟶
      D.flip.X q)
    [∀ q, QuasiIso (ν q)]
    (hedge : ∀ q, e.f q =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X q)).inv ≫
        (ν q).f 0 ≫ D.ιTotal (ComplexShape.up ℕ) 0 q q (by simp)) :
    QuasiIso e := by
  -- Transpose to the flipped bicomplex `D.flip`, whose rows are the columns of `D`.
  -- `e'` is `e` transported through the flip symmetry into `D.flip.total (up ℕ)`.
  have hrow : QuasiIso (e ≫ (D.totalFlipIso (ComplexShape.up ℕ)).inv) := by
    -- The rowwise assembly lemma applied to `D.flip`.
    apply quasiIso_of_rowwise_quasiIso D.flip K _ ν
    intro p
    rw [HomologicalComplex.comp_f, hedge p]
    -- The symmetry sign `σ 0 p = (-1)^{0·p} = 1`.
    have hσ : ComplexShape.σ (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) (0 : ℕ) p = 1 := by
      change ((0 * p : ℕ) : ℤ).negOnePow = 1
      simp
    have key := D.ιTotal_totalFlipIso_f_inv (ComplexShape.up ℕ) 0 p p (by simp)
    rw [hσ, one_smul] at key
    rw [Category.assoc, Category.assoc, ← key]
      -- Now `e = e' ≫ (D.totalFlipIso _).hom`, a quasi-iso composed with an iso.
  have hcomp : e = (e ≫ (D.totalFlipIso (ComplexShape.up ℕ)).inv) ≫
      (D.totalFlipIso (ComplexShape.up ℕ)).hom := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hcomp]
  infer_instance

end TateCohomology
