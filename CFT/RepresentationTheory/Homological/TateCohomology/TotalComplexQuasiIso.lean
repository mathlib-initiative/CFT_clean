/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.CategoryTheory.Abelian.Basic
public import CFT.RepresentationTheory.Homological.TateCohomology.TotalComplexAssembly


/-!
# Reusable infrastructure: column-acyclic bicomplex ⇒ total-complex quasi-iso

This module provides the general homological-algebra principle behind the two
edge quasi-isomorphisms of the acyclic-resolution comparison
(`fixedPointsToTotal_quasiIso` and `cochainsToTotal_quasiIso` in
`CFT/Foundations/AcyclicResolution.lean`), which Mathlib does not currently
package as a single lemma.

The statement is the standard "acyclic assembly / edge-quasi-iso" principle: if
`D` is a first-quadrant `(up ℕ, up ℕ)`-bicomplex with a total complex, and a
cochain complex `E` maps into `D.total` degreewise through the bottom row
`p = 0` (an *edge* map) in such a way that, for every fixed `q`, the augmented
column
`E.X q → D.X 0 q → D.X 1 q → ⋯`
is a resolution of `E.X q` (i.e. the augmentation `single₀ (E.X q) ⟶ column D q`
is a quasi-isomorphism), then the edge map `E ⟶ D.total` is itself a
quasi-isomorphism.

This is proved by the mapping-cone/spectral-sequence-collapse induction; the
proof is deferred to a follow-up task.  Reuse for the *row* direction
(`cochainsToTotal`, row `= Hom_G(P_p, Y•)`) goes through the same lemma applied
to the transposed bicomplex (`HomologicalComplex₂.flip` /
`TotalComplexSymmetry`); a `column`-direction corollary and the transpose
bridge are provided below.
-/

@[expose] public section

universe v u

namespace TateCohomology.TotalComplexQuasiIso

open CategoryTheory Limits HomologicalComplex Category

variable {C : Type u} [Category.{v} C] [Abelian C]

-- The `TensorSigns (ComplexShape.up ℕ)` instance is provided by
-- `TateCohomology.TotalComplexAssembly`, imported above.

/-- The `q`-th **column** of a `(up ℕ, up ℕ)`-bicomplex `D`: the cochain complex
`p ↦ (D.X p).X q` in the outer (`p`) direction, with differential the `q`-component
of the outer differential of `D`.  Obtained by pushing `D` through the evaluation
functor `eval C (up ℕ) q` in the inner direction. -/
noncomputable def column
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (q : ℕ) :
    CochainComplex C ℕ :=
  ((HomologicalComplex.eval C (ComplexShape.up ℕ) q).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj D

-- `column` is a transparent wrapper (a functor composite applied to `D`), so it is tagged
-- `implicit_reducible`: proofs that need it to unfold are then seam-free
-- (`dashboard/definitions/TateCohomology.TotalComplexQuasiIso.column.json`).
attribute [implicit_reducible] column

/-! **Column-acyclic assembly principle** (the fact `fixedPointsToTotal_quasiIso`
and `cochainsToTotal_quasiIso` need but Mathlib does not provide).

Let `D` be a first-quadrant `(up ℕ, up ℕ)`-bicomplex with a total complex, `E` a
cochain complex, and `φ : E ⟶ D.total (up ℕ)` an *edge* map: degreewise `φ.f q`
factors through the bottom row `p = 0` via `ιTotal 0 q q`, with row-`0` component
`e q : E.X q ⟶ (D.X 0).X q`.  If, for every fixed `q`, the augmented column
`E.X q → (D.X 0).X q → (D.X 1).X q → ⋯` is a resolution of `E.X q` — encoded by an
augmentation chain map `augCol q : (single 0).obj (E.X q) ⟶ column D q` that is a
quasi-isomorphism and whose degree-`0` component is `e q` — then `φ` is a
quasi-isomorphism.

This is the mapping-cone / spectral-sequence-collapse induction. -/
-- blueprint.tex foundations:acyclic-resolution (reusable HA principle for the edge quasi-isos)
-- NOTE: the statement `quasiIso_of_columns_resolution` is defined at the END of
-- this file, since its (now-completed) proof consumes the bridge lemmas
-- `isZero_homology_total_augBicplx` and `quasiIso_of_total_augBicplx_acyclic`
-- built below.


/-! ### Edge chain map and edge cocycle (`augBicplx` prerequisites)

Derivations feeding the construction of `augBicplx` (task
`foundations-8-3-4-1-3-3-1-2-3-1-1-1-1-3-1-1-1-2`).  Working with the exact
binders of `quasiIso_of_columns_resolution`, we show that the row-`0` components
`e q : E.X q ⟶ (D.X 0).X q` assemble into an inner chain map `E ⟶ D.X 0`, and
that they satisfy the edge-cocycle relation `e q ≫ (D.d 0 1).f q = 0`.  Both
facts are *derived* (not assumed): the chain-map square from `φ` being a chain
map, the cocycle from `augCol q` being a chain map out of a `single`. -/
-- blueprint.tex foundations:acyclic-resolution (edge chain map / edge cocycle)

section Edge

variable
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (E : CochainComplex C ℕ)
    (e : ∀ q, E.X q ⟶ (D.X 0).X q)

/-- The inner chain-map square for the edge components `e`: `e` commutes with the
inner differentials of `E` and `D.X 0`.  Derived by projecting the total
chain-map identity `φ.comm q (q+1)` onto the row-`0` (`i₁ = 0`) summand of the
total complex: the `d₁` (outer) contribution lands in the `i₁ = 1` summand and is
killed by the projection, leaving exactly the `d₂` (inner) contribution, whose
sign `ε₂ (0, q) = (up ℕ).ε 0 = 1` is trivial. -/
lemma edge_comm (φ : E ⟶ D.total (ComplexShape.up ℕ))
    (hφ : ∀ q, φ.f q = e q ≫ D.ιTotal (ComplexShape.up ℕ) 0 q q (by simp)) (q : ℕ) :
    e q ≫ (D.X 0).d q (q + 1) = E.d q (q + 1) ≫ e (q + 1) := by
  -- Projection of the total complex in degree `q+1` onto the `i₁ = 0` summand.
  let proj : (D.total (ComplexShape.up ℕ)).X (q + 1) ⟶ (D.X 0).X (q + 1) :=
    D.totalDesc (i₁₂ := q + 1) (fun i₁ i₂ hi =>
      if h0 : i₁ = 0 then eqToHom (by
        subst h0
        obtain rfl : i₂ = q + 1 := by simpa using hi
        rfl) else 0)
  have hp0 : D.ιTotal (ComplexShape.up ℕ) 0 (q + 1) (q + 1) (by simp) ≫ proj
      = 𝟙 _ := by
    simp [proj, HomologicalComplex₂.ι_totalDesc]
  have hp1 :
      D.ιTotal (ComplexShape.up ℕ) 1 q (q + 1) (by change (1:ℕ)+q=q+1; omega) ≫ proj = 0 := by
    simp [proj, HomologicalComplex₂.ι_totalDesc]
  -- The `d₁` (outer) contribution is killed by `proj` (lands in the `i₁ = 1` summand).
  have e1 : D.ιTotal (ComplexShape.up ℕ) 0 q q (by simp) ≫
      (D.D₁ (ComplexShape.up ℕ) q (q + 1) ≫ proj) = 0 := by
    rw [← Category.assoc, HomologicalComplex₂.ι_D₁,
      D.d₁_eq (ComplexShape.up ℕ) (show (ComplexShape.up ℕ).Rel 0 1 from rfl) q (q + 1)
        (by change (1:ℕ) + q = q + 1; omega)]
    simp only [show (ComplexShape.up ℕ).ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (0, q) = 1
        from rfl, one_smul, Category.assoc, hp1, comp_zero]
  -- The `d₂` (inner) contribution survives with trivial sign `ε₂ (0, q) = 1`.
  have e2 : D.ιTotal (ComplexShape.up ℕ) 0 q q (by simp) ≫
      (D.D₂ (ComplexShape.up ℕ) q (q + 1) ≫ proj) = (D.X 0).d q (q + 1) := by
    rw [← Category.assoc, HomologicalComplex₂.ι_D₂,
      D.d₂_eq (ComplexShape.up ℕ) 0 (show (ComplexShape.up ℕ).Rel q (q + 1) from rfl)
        (q + 1) (by simp)]
    have hε : (ComplexShape.up ℕ).ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (0, q) = 1 := by
      simp
    simp only [hε, one_smul, Category.assoc, hp0, Category.comp_id]
  -- Total chain-map identity, post-composed with `proj`, then use `e1`, `e2`, `hp0`.
  have key := φ.comm q (q + 1)
  rw [hφ q, hφ (q + 1)] at key
  have key2 := key
  apply_fun (· ≫ proj) at key2
  simp only [Category.assoc] at key2
  rw [HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add,
    e1, e2, zero_add, hp0, Category.comp_id] at key2
  exact key2

/-- The edge components `e` assembled into an inner chain map `E ⟶ D.X 0`, with
`(edgeChainMap …).f q = e q`.  The chain-map squares are `edge_comm`. -/
noncomputable def edgeChainMap
    (φ : E ⟶ D.total (ComplexShape.up ℕ))
    (hφ : ∀ q, φ.f q = e q ≫ D.ιTotal (ComplexShape.up ℕ) 0 q q (by simp)) :
    E ⟶ D.X 0 where
  f q := e q
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    exact edge_comm D E e φ hφ i

@[simp]
lemma edgeChainMap_f
    (φ : E ⟶ D.total (ComplexShape.up ℕ))
    (hφ : ∀ q, φ.f q = e q ≫ D.ιTotal (ComplexShape.up ℕ) 0 q q (by simp)) (q : ℕ) :
    (edgeChainMap D E e φ hφ).f q = e q := rfl

omit [D.HasTotal (ComplexShape.up ℕ)] in
/-- **Edge cocycle condition.**  `e q ≫ (D.d 0 1).f q = 0`, equivalently
`e q ≫ (column D q).d 0 1 = 0`.  Derived from `augCol q` being a chain map out of
`(single 0).obj (E.X q)`: the source `single` complex has zero differential in
degree `0 → 1`, so the chain-map square of `augCol q` there gives the cocycle,
and `haug q` identifies `e q` with `(augCol q).f 0` up to the `single` iso. -/
lemma edge_cocycle
    (augCol : ∀ q,
      ((HomologicalComplex.single C (ComplexShape.up ℕ) 0).obj (E.X q)) ⟶ column D q)
    (haug : ∀ q,
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.X q)).inv ≫
        (augCol q).f 0 = e q)
    (q : ℕ) :
    e q ≫ (D.d 0 1).f q = 0 := by
  -- The chain-map square of `augCol q` at `0 → 1`; the `single` source has zero
  -- differential there, so the column cocycle holds.
  have hc : (augCol q).f 0 ≫ (column D q).d 0 1 = 0 := by
    rw [(augCol q).comm 0 1, HomologicalComplex.single_obj_d, zero_comp]
  have key : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.X q)).inv ≫
      ((augCol q).f 0 ≫ (column D q).d 0 1) = 0 := by rw [hc, comp_zero]
  rw [← Category.assoc, haug q] at key
  -- `(D.d 0 1).f q` is definitionally the outer differential of `column D q`.
  exact key

end Edge


/-! ### Inner (`q`-direction) stupid truncation `truncLE D N`

Sub-lemma (a) of the acyclic-assembly proof.  For a `(up ℕ, up ℕ)`-bicomplex
`D` and a bound `N : ℕ`, `truncLE D N` is the bicomplex agreeing with `D` in
inner degrees `q ≤ N` and vanishing for `q > N` (stupid/brutal truncation in the
inner direction).  It is obtained by applying Mathlib's inner stupid-truncation
functor `stupidTruncFunctor` along a finite-initial-segment embedding
`embLE N : (finShapeLE N).Embedding (up ℕ)` (image `{0, …, N}`), lifted to
bicomplexes through `mapHomologicalComplex`.
-/

-- blueprint.tex foundations:acyclic-resolution (inner stupid truncation, filtration step)

/-- The cohomological complex shape on the finite index set `Fin (N+1)`:
`Rel i j ↔ (j : ℕ) = i + 1`.  Its embedding into `up ℕ` (below) has image the
initial segment `{0, …, N}`, so stupid-truncating along it keeps exactly the
inner degrees `≤ N`. -/
def finShapeLE (N : ℕ) : ComplexShape (Fin (N + 1)) where
  Rel i j := (i : ℕ) + 1 = (j : ℕ)
  next_eq h h' := Fin.ext (h.symm.trans h')
  prev_eq h h' := Fin.ext (by omega)

attribute [implicit_reducible] finShapeLE

/-- The embedding of `finShapeLE N` into `up ℕ` given by `Fin.val`; its image is
the initial segment `{0, …, N} ⊆ ℕ`. -/
def embLE (N : ℕ) : (finShapeLE N).Embedding (ComplexShape.up ℕ) :=
  ComplexShape.Embedding.mk' _ _ (Fin.val) Fin.val_injective
    (fun _ _ => Iff.rfl)

attribute [implicit_reducible] embLE

instance (N : ℕ) : (embLE N).IsRelIff where
  rel' i j h := by simpa [embLE, finShapeLE, ComplexShape.Embedding.mk'] using h

/-- The underlying index map of `embLE N` is `Fin.val`. -/
@[simp] lemma embLE_f (N : ℕ) (i : Fin (N + 1)) : (embLE N).f i = i := rfl

/-- The inner stupid-truncation functor keeping degrees `≤ N`, packaged as the
composition of `restrictionFunctor` and `extendFunctor` (each `Additive`, hence
`PreservesZeroMorphisms`) so that it lifts through `mapHomologicalComplex`.
Objectwise it equals `K ↦ K.stupidTrunc (embLE N)`. -/
noncomputable def innerTruncFunctor (N : ℕ) :
    HomologicalComplex C (ComplexShape.up ℕ) ⥤ HomologicalComplex C (ComplexShape.up ℕ) :=
  (embLE N).stupidTruncFunctor C

attribute [implicit_reducible] innerTruncFunctor

instance (N : ℕ) : (innerTruncFunctor (C := C) N).PreservesZeroMorphisms where
  map_zero X Y := by
    change ((embLE N).extendFunctor C).map
      (((embLE N).restrictionFunctor C).map (0 : X ⟶ Y)) = 0
    rw [Functor.map_zero, Functor.map_zero]

/-- **Inner stupid truncation** of a `(up ℕ, up ℕ)`-bicomplex `D` at inner
degree `N`: agrees with `D` for `q ≤ N`, zero for `q > N`. -/
noncomputable def truncLE
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N : ℕ) :
    HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  ((innerTruncFunctor N).mapHomologicalComplex (ComplexShape.up ℕ)).obj D

attribute [implicit_reducible] truncLE

/-- Objectwise: `(truncLE D N).X p` is the inner stupid truncation of `D.X p`. -/
lemma truncLE_X_eq
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N p : ℕ) :
    (truncLE D N).X p = (D.X p).stupidTrunc (embLE N) := rfl

/-- For `q ≤ N`, the inner degree-`q` object of `truncLE D N` at outer degree `p`
agrees with that of `D`. -/
noncomputable def truncLEXIso
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    {N q : ℕ} (hq : q ≤ N) (p : ℕ) :
    ((truncLE D N).X p).X q ≅ (D.X p).X q :=
  (D.X p).stupidTruncXIso (embLE N) (i := ⟨q, by omega⟩) (i' := q) (embLE_f _ _)

/-- For `q > N`, the inner degree-`q` object of `truncLE D N` vanishes. -/
lemma isZero_truncLE_X
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    {N q : ℕ} (hq : N < q) (p : ℕ) :
    IsZero (((truncLE D N).X p).X q) :=
  (D.X p).isZero_stupidTrunc_X (embLE N) q (by
    intro i hi
    simp only [embLE] at hi
    have : (i : ℕ) = q := hi
    omega)

/-- **First-quadrant column agreement.** For `q ≤ N`, the `q`-th column of
`truncLE D N` is isomorphic to that of `D` (so acyclicity of `D`'s columns
transports to the truncation). -/
noncomputable def columnTruncLEIso
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    {N q : ℕ} (hq : q ≤ N) :
    column (truncLE D N) q ≅ column D q :=
  HomologicalComplex.Hom.isoOfComponents (fun p => truncLEXIso D hq p) (by
    intro p p' _
    exact (HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom
      (D.d p p') (embLE N) (i := ⟨q, by omega⟩) (i' := q) (embLE_f _ _)).symm)

/-- For `q > N` the `q`-th column of `truncLE D N` is the zero complex. -/
lemma isZero_columnTruncLE
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    {N q : ℕ} (hq : N < q) :
    IsZero (column (truncLE D N) q) := by
  rw [IsZero.iff_id_eq_zero]
  ext p
  exact (isZero_truncLE_X D hq p).eq_of_src _ _

/-! ### Unconditional `HasTotal` for `(up ℕ, up ℕ)`-bicomplexes

Since `π (p, q) = p + q`, each total degree `n` receives only the finitely many
bidegrees `(p, q)` with `p + q = n`.  In an abelian category (finite
coproducts) the required coproducts therefore exist, giving a `HasTotal` instance
for every such bicomplex — in particular for `truncLE D N`. -/

instance finite_total_fiber (n : ℕ) :
    Finite ↥(ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ) ⁻¹' {n}) :=
  Finite.of_injective (β := Fin (n + 1))
    (fun x => ⟨x.1.1, by
      have hx : x.1.1 + x.1.2 = n := x.2
      omega⟩)
    (by
      rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, hab'⟩ h
      simp only [Fin.mk.injEq] at h
      have h1 : a + b = n := hab
      have h2 : a' + b' = n := hab'
      subst h
      have : b = b' := by omega
      subst this
      rfl)

-- blueprint.tex foundations:acyclic-resolution (first-quadrant ⇒ HasTotal exists)
instance hasTotal_upNat
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    D.HasTotal (ComplexShape.up ℕ) := by
  intro n
  infer_instance

/-! ### The augmented bicomplex `augBicplx`

Gluing the edge chain map `E ⟶ D.X 0` onto `D` as the new outer column `0`
produces the augmented `(up ℕ, up ℕ)`-bicomplex `augBicplx` (task
`foundations-8-3-4-1-3-3-1-2-3-1-1-1-1-3-1-1-1-2-2`).  This is the analogue of
`augmentedBicomplex` in `TotalComplexAssembly.lean`, but one category up: here
the *outer* objects are inner complexes (`CochainComplex C ℕ`), the outer object
at `0` is `E`, at `p+1` is `D.X p`, the outer differential `0 → 1` is the edge
chain map `E ⟶ D.X 0`, and `p+1 → p+2` is `D.d p (p+1)`. -/
-- blueprint.tex foundations:acyclic-resolution (augmented bicomplex construction)

section AugBicplx

variable
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (E : CochainComplex C ℕ)
    (e : ∀ q, E.X q ⟶ (D.X 0).X q)
    (φ : E ⟶ D.total (ComplexShape.up ℕ))
    (hφ : ∀ q, φ.f q = e q ≫ D.ιTotal (ComplexShape.up ℕ) 0 q q (by simp))

/-- Outer objects of `augBicplx`: `E` in outer degree `0`, `D.X p` in outer
degree `p+1`.  (Inner complexes in the category `CochainComplex C ℕ`.) -/
def augBicplxX : ℕ → CochainComplex C ℕ
  | 0 => E
  | (p + 1) => D.X p

attribute [implicit_reducible] augBicplxX

/-- Outer differentials of `augBicplx`: the edge chain map `E ⟶ D.X 0` in outer
degree `0 → 1`, and `D.d p (p+1)` in outer degree `p+1 → p+2`. -/
noncomputable def augBicplxd :
    (n : ℕ) → augBicplxX D E n ⟶ augBicplxX D E (n + 1)
  | 0 => edgeChainMap D E e φ hφ
  | (p + 1) => D.d p (p + 1)

attribute [implicit_reducible] augBicplxd

/-- The outer differentials of `augBicplx` compose to zero: in degree `0` from
the edge-cocycle relation (`edgeChainMap ≫ D.d 0 1 = 0`, degreewise
`edge_cocycle`), and in degrees `p+1` from `D.d_comp_d`. -/
lemma augBicplxd_comp
    (augCol : ∀ q,
      ((HomologicalComplex.single C (ComplexShape.up ℕ) 0).obj (E.X q)) ⟶ column D q)
    (haug : ∀ q,
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.X q)).inv ≫
        (augCol q).f 0 = e q) :
    ∀ n, augBicplxd D E e φ hφ n ≫ augBicplxd D E e φ hφ (n + 1) = 0 := by
  rintro (_ | p)
  · -- `edgeChainMap ≫ D.d 0 1 = 0`, checked degreewise via the edge cocycle.
    apply HomologicalComplex.hom_ext
    intro q
    change (edgeChainMap D E e φ hφ).f q ≫ (D.d 0 1).f q = 0
    rw [edgeChainMap_f]
    exact edge_cocycle D E e augCol haug q
  · change D.d p (p + 1) ≫ D.d (p + 1) (p + 2) = 0
    exact D.d_comp_d p (p + 1) (p + 2)

/-- **Augmented bicomplex `augBicplx`.**  The `(up ℕ, up ℕ)`-bicomplex whose
outer column `0` is `E` and column `p+1` is `D.X p`, glued along the edge chain
map `E ⟶ D.X 0`.  Built with `CochainComplex.of` in the additive category
`CochainComplex C ℕ` (one category up from `augmentedBicomplex`). -/
noncomputable def augBicplx
    (augCol : ∀ q,
      ((HomologicalComplex.single C (ComplexShape.up ℕ) 0).obj (E.X q)) ⟶ column D q)
    (haug : ∀ q,
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.X q)).inv ≫
        (augCol q).f 0 = e q) :
    HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  CochainComplex.of (augBicplxX D E) (augBicplxd D E e φ hφ)
    (augBicplxd_comp D E e φ hφ augCol haug)

attribute [implicit_reducible] augBicplx

@[simp] lemma augBicplx_X (augCol haug) (n : ℕ) :
    (augBicplx D E e φ hφ augCol haug).X n = augBicplxX D E n := rfl

lemma augBicplx_d_succ (augCol haug) (n : ℕ) :
    (augBicplx D E e φ hφ augCol haug).d n (n + 1) = augBicplxd D E e φ hφ n :=
  CochainComplex.of_d _ _ n

/-- `HasTotal (up ℕ)` for `augBicplx`.  First-quadrant, so it is an instance of
the unconditional `hasTotal_upNat`. -/
instance (augCol haug) : (augBicplx D E e φ hφ augCol haug).HasTotal (ComplexShape.up ℕ) :=
  hasTotal_upNat _

/-! #### Identification of the columns of `augBicplx` with augmented columns

The `q`-th column of `augBicplx …` is (up to the standard `p ↦ p+1` reindexing)
the augmented column complex `E.X q → (D.X 0).X q → (D.X 1).X q → ⋯` obtained by
prepending `E.X q` to `column D q` along the augmentation `augCol q`.  This is the
`augmentedRow` construction of `TotalComplexAssembly.lean`, transported one
category up: here the base complex is `column D q`, the augmenting object is
`E.X q`, and the augmentation is `augCol q`.  Its acyclicity — the input to the
downstream `isZero_homology_total_augBicplx` — follows exactly because `augCol q`
is a `QuasiIso` (it is the outer-direction analogue of `cone (augCol q)` being
acyclic). -/
-- blueprint.tex foundations:acyclic-resolution (augmented column = column of augBicplx)

variable
    (augCol : ∀ q,
      ((HomologicalComplex.single C (ComplexShape.up ℕ) 0).obj (E.X q)) ⟶ column D q)

/-- Objects of the augmented column: `E.X q` in degree `0`, `(column D q).X p =
`(D.X p).X q` in degree `p+1`.  Definitionally the objects of
`column (augBicplx …) q`. -/
noncomputable def augColColumnX (q : ℕ) : ℕ → C
  | 0 => E.X q
  | (p + 1) => (column D q).X p

attribute [implicit_reducible] augColColumnX

/-- Differentials of the augmented column: the augmentation `augCol q` (through
`singleObjXSelf`) in degree `0 ⟶ 1`, and the column differentials of `column D q`
thereafter. -/
noncomputable def augColColumnd (q : ℕ) :
    (n : ℕ) → augColColumnX D E q n ⟶ augColColumnX D E q (n + 1)
  | 0 => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.X q)).inv ≫ (augCol q).f 0
  | (p + 1) => (column D q).d p (p + 1)

attribute [implicit_reducible] augColColumnd

omit [D.HasTotal (ComplexShape.up ℕ)] in
/-- The augmented column differentials square to zero: from `augCol q` being a
chain map out of `single 0` (whose differential vanishes) in degree `0`, and from
`d_comp_d` of `column D q` in positive degrees. -/
lemma augColColumnd_comp (q : ℕ) :
    ∀ n, augColColumnd D E augCol q n ≫ augColColumnd D E augCol q (n + 1) = 0 := by
  rintro (_ | p)
  · change ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.X q)).inv ≫
        (augCol q).f 0) ≫ (column D q).d 0 1 = 0
    rw [Category.assoc, (augCol q).comm 0 1, HomologicalComplex.single_obj_d,
      zero_comp, comp_zero]
  · change (column D q).d p (p + 1) ≫ (column D q).d (p + 1) (p + 2) = 0
    exact (column D q).d_comp_d p (p + 1) (p + 2)

/-- **Augmented column complex.**  `E.X q → (D.X 0).X q → (D.X 1).X q → ⋯`, the
resolution of `E.X q` by the `q`-th column of `D`.  This is the `augmentedRow`
construction of `TotalComplexAssembly.lean` one category up (base `column D q`,
augmentation `augCol q`). -/
noncomputable def augColColumn (q : ℕ) : CochainComplex C ℕ :=
  CochainComplex.of (augColColumnX D E q) (augColColumnd D E augCol q)
    (augColColumnd_comp D E augCol q)

attribute [implicit_reducible] augColColumn

omit [D.HasTotal (ComplexShape.up ℕ)] in
@[simp] lemma augColColumn_X (q : ℕ) (n : ℕ) :
    (augColColumn D E augCol q).X n = augColColumnX D E q n := rfl

omit [D.HasTotal (ComplexShape.up ℕ)] in
lemma augColColumn_d_succ (q : ℕ) (n : ℕ) :
    (augColColumn D E augCol q).d n (n + 1) = augColColumnd D E augCol q n :=
  CochainComplex.of_d _ _ n

/-- **The `q`-th column of `augBicplx …` is the augmented column.**  An iso
`column (augBicplx …) q ≅ augColColumn D E augCol q`, componentwise the identity
(the objects agree definitionally), whose only non-trivial commutativity is at
degree `0`, where the edge component `e q` is identified with the augmentation
`augCol q` through `haug`. -/
noncomputable def columnAugBicplxIso
    (haug : ∀ q,
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.X q)).inv ≫
        (augCol q).f 0 = e q) (q : ℕ) :
    column (augBicplx D E e φ hφ augCol haug) q ≅ augColColumn D E augCol q :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => match i with | 0 => Iso.refl _ | (_ + 1) => Iso.refl _) (by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    -- Reduces to equality of the two differentials in degree `i ⟶ i+1`.
    have hR : (column (augBicplx D E e φ hφ augCol haug) q).d i (i + 1)
        = (augBicplxd D E e φ hφ i).f q := by
      change ((augBicplx D E e φ hφ augCol haug).d i (i + 1)).f q = _
      rw [augBicplx_d_succ]
    match i with
    | 0 =>
      have hd : (augColColumn D E augCol q).d 0 1
          = (column (augBicplx D E e φ hφ augCol haug) q).d 0 1 := by
        rw [hR, augColColumn_d_succ]
        change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.X q)).inv ≫
            (augCol q).f 0 = (edgeChainMap D E e φ hφ).f q
        rw [edgeChainMap_f]
        exact haug q
      simp only [Iso.refl_hom]
      exact (Category.id_comp _).trans (hd.trans (Category.comp_id _).symm)
    | (p + 1) =>
      have hd : (augColColumn D E augCol q).d (p + 1) (p + 2)
          = (column (augBicplx D E e φ hφ augCol haug) q).d (p + 1) (p + 2) := by
        rw [hR, augColColumn_d_succ]
        dsimp only [augColColumnd, augBicplxd, column, Functor.mapHomologicalComplex_obj_d,
          HomologicalComplex.eval_map]
      simp only [Iso.refl_hom]
      exact (Category.id_comp _).trans (hd.trans (Category.comp_id _).symm))

/-! #### Acyclicity of the augmented column from a quasi-iso augmentation

The augmented column `E.X q → (D.X 0).X q → (D.X 1).X q → ⋯` (= `augColColumn D
E augCol q`) is a resolution of `E.X q` exactly when the augmentation
`augCol q : single 0 (E.X q) ⟶ column D q` is a quasi-isomorphism.  This is the
`augmentedRow_acyclic_of_quasiIso` argument of `TotalComplexAssembly.lean`
transported one category up (base `column D q`, augmenting object `E.X q`), and
phrased for a general abelian `C` (the proofs use only general abelian homology
API: `cyclesMap`, `homologyMap`, `liftCycles`, `ShortComplex`).  It is the input
feeding column-acyclicity of `augBicplx` below. -/

omit [D.HasTotal (ComplexShape.up ℕ)] in
-- blueprint.tex foundations:acyclic-resolution (augmented column exact at degree 0)
/-- Degree-`0` exactness of the augmented column: the augmentation is a
monomorphism onto cycles (`H⁰ = 0`), from `augCol q` being a quasi-iso. -/
lemma augColColumn_exactAt_zero (q : ℕ) [QuasiIso (augCol q)] :
    (augColColumn D E augCol q).ExactAt 0 := by
  have hiCyc : Mono ((column D q).iCycles 0) := inferInstance
  rw [(augColColumn D E augCol q).exactAt_iff' 0 0 1 (by simp) (by simp),
    ShortComplex.exact_iff_mono _ (by
      simp only [HomologicalComplex.shortComplexFunctor'_obj_f]
      exact (augColColumn D E augCol q).shape 0 0 (by simp))]
  change Mono ((augColColumn D E augCol q).d 0 1)
  have hd : (augColColumn D E augCol q).d 0 1 =
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 (E.X q)).inv ≫
        HomologicalComplex.cyclesMap (augCol q) 0 ≫ (column D q).iCycles 0 := by
    rw [HomologicalComplex.cyclesMap_i,
      HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc,
      augColColumn_d_succ]
    rfl
  rw [hd]
  have hπL : IsIso ((column D q).homologyπ 0) :=
    (column D q).isIso_homologyπ 0 0 (by simp) (by simp)
  have hhom : IsIso (HomologicalComplex.homologyMap (augCol q) 0) := inferInstance
  have hmono : Mono (HomologicalComplex.cyclesMap (augCol q) 0) := by
    have hnat := HomologicalComplex.homologyπ_naturality (augCol q) 0
    have : Mono (HomologicalComplex.cyclesMap (augCol q) 0 ≫ (column D q).homologyπ 0) := by
      rw [← hnat]; infer_instance
    exact mono_of_mono _ ((column D q).homologyπ 0)
  exact mono_comp' inferInstance (mono_comp' hmono hiCyc)

omit [D.HasTotal (ComplexShape.up ℕ)] in
-- blueprint.tex foundations:acyclic-resolution (augmented column exact at degree 1)
/-- Degree-`1` exactness of the augmented column: the augmentation surjects onto
`H⁰(column D q)`, from `augCol q` being a quasi-iso. -/
lemma augColColumn_exactAt_one (q : ℕ) [QuasiIso (augCol q)] :
    (augColColumn D E augCol q).ExactAt 1 := by
  set ψ : (E.X q) ⟶ (column D q).X 0 :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.X q)).inv ≫ (augCol q).f 0
    with hψ_def
  have hψ : ψ ≫ (column D q).d 0 1 = 0 := augColColumnd_comp D E augCol q 0
  have hhom : IsIso (HomologicalComplex.homologyMap (augCol q) 0) := by
    rw [← quasiIsoAt_iff_isIso_homologyMap]; infer_instance
  have hcyc : IsIso (HomologicalComplex.cyclesMap (augCol q) 0) := by
    have h := CochainComplex.isoHomologyπ₀_inv_naturality (φ := augCol q)
    have key :
        (CochainComplex.isoHomologyπ₀
          ((HomologicalComplex.single C (ComplexShape.up ℕ) 0).obj (E.X q))).hom ≫
            HomologicalComplex.homologyMap (augCol q) 0 ≫
              (CochainComplex.isoHomologyπ₀ (column D q)).inv
          = HomologicalComplex.cyclesMap (augCol q) 0 := by
      rw [h, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rw [← key]; infer_instance
  have hlift : (column D q).liftCycles ψ 1 (by simp) hψ =
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 (E.X q)).inv ≫
        HomologicalComplex.cyclesMap (augCol q) 0 := by
    apply (cancel_mono ((column D q).iCycles 0)).1
    rw [HomologicalComplex.liftCycles_i, Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc]
  have hiso : IsIso ((column D q).liftCycles ψ 1 (by simp) hψ) := by
    rw [hlift]; infer_instance
  have hExact : (ShortComplex.mk ψ ((column D q).d 0 1) hψ).Exact :=
    ((CochainComplex.isIso_liftCycles_iff (column D q) ψ hψ).mp hiso).1
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
  refine ShortComplex.exact_of_iso ?_ hExact
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · change 𝟙 _ ≫ (augColColumn D E augCol q).d 0 1 = ψ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, augColColumn_d_succ, hψ_def]; rfl
  · change 𝟙 _ ≫ (augColColumn D E augCol q).d 1 2 = (column D q).d 0 1 ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, augColColumn_d_succ]; rfl

omit [D.HasTotal (ComplexShape.up ℕ)] in
-- blueprint.tex foundations:acyclic-resolution (augmented column exact in degrees ≥ 2)
/-- Positive-degree (`≥ 2`) exactness of the augmented column: `H^{p+2} =
H^{p+1}(column D q) = 0`, from `augCol q` being a quasi-iso (so `column D q` is
acyclic in positive degrees). -/
lemma augColColumn_exactAt_add_two (q : ℕ) [QuasiIso (augCol q)] (p : ℕ) :
    (augColColumn D E augCol q).ExactAt (p + 2) := by
  have hDX : (column D q).ExactAt (p + 1) := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    have hiso : IsIso (HomologicalComplex.homologyMap (augCol q) (p + 1)) := by
      have h := (inferInstance : QuasiIsoAt (augCol q) (p + 1))
      rwa [quasiIsoAt_iff_isIso_homologyMap] at h
    have hsrc :
        IsZero (((HomologicalComplex.single C (ComplexShape.up ℕ) 0).obj
          (E.X q)).homology (p + 1)) :=
      HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℕ) 0 (E.X q) (p + 1)
        (by simp)
    exact hsrc.of_iso (asIso (HomologicalComplex.homologyMap (augCol q) (p + 1))).symm
  rw [HomologicalComplex.exactAt_iff' _ (p + 1) (p + 2) (p + 3) (by simp) (by simp)]
  rw [HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 2) (by simp) (by simp)] at hDX
  have e' : (column D q).sc' p (p + 1) (p + 2) ≅
      (augColColumn D E augCol q).sc' (p + 1) (p + 2) (p + 3) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        change 𝟙 _ ≫ (augColColumn D E augCol q).d (p + 1) (p + 2) = (column D q).d p (p + 1) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, augColColumn_d_succ]; rfl)
      (by
        change 𝟙 _ ≫ (augColColumn D E augCol q).d (p + 2) (p + 3) =
          (column D q).d (p + 1) (p + 2) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, augColColumn_d_succ]; rfl)
  exact ShortComplex.exact_of_iso e' hDX

-- blueprint.tex foundations:acyclic-resolution
-- (augmented column acyclic from quasi-iso augmentation)
omit [D.HasTotal (ComplexShape.up ℕ)] in
/-- **Acyclicity of the augmented column from a quasi-iso augmentation.**  If
`augCol q : single 0 (E.X q) ⟶ column D q` is a quasi-iso, then the augmented
column `augColColumn D E augCol q` is acyclic.  Reduced degreewise to the three
exactness lemmas above. -/
lemma augColColumn_acyclic (q : ℕ) [QuasiIso (augCol q)] :
    (augColColumn D E augCol q).Acyclic := by
  rw [HomologicalComplex.acyclic_iff]
  rintro (_ | _ | p)
  · exact augColColumn_exactAt_zero D E augCol q
  · exact augColColumn_exactAt_one D E augCol q
  · exact augColColumn_exactAt_add_two D E augCol q p

-- blueprint.tex foundations:acyclic-resolution (column q of augBicplx is acyclic)
/-- Every column of `augBicplx …` is acyclic: via `columnAugBicplxIso`,
`column (augBicplx …) q` is isomorphic to the augmented column
`augColColumn D E augCol q`, which is acyclic (`augColColumn_acyclic`) exactly
because `augCol q` is a `QuasiIso`.  Feeds `isZero_homology_total_augBicplx`. -/
lemma isZero_homology_column_augBicplx
    (haug : ∀ q,
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.X q)).inv ≫
        (augCol q).f 0 = e q)
    [hqi : ∀ q, QuasiIso (augCol q)]
    (q p : ℕ) :
    IsZero ((column (augBicplx D E e φ hφ augCol haug) q).homology p) := by
  have hac : IsZero ((augColColumn D E augCol q).homology p) := by
    rw [← HomologicalComplex.exactAt_iff_isZero_homology]
    exact (HomologicalComplex.acyclic_iff _).1 (augColColumn_acyclic D E augCol q) p
  exact hac.of_iso
    ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) p).mapIso
      (columnAugBicplxIso D E e φ hφ augCol haug q))

end AugBicplx

/-! ### First-quadrant total-degree agreement for `truncLE`

For `n ≤ N`, the inner truncation `truncLE D N` does not change total degree `n`:
every bidegree `(p, q)` with `p + q = n` has `q ≤ n ≤ N`, so it survives the
truncation.  Assembling the summand identifications `truncLEXIso D _ p` over the
coproduct decomposition of `total.X n` gives an isomorphism of the total-degree
`n` objects. -/

-- blueprint.tex foundations:acyclic-resolution (inner truncation preserves low total degrees)
/-- **First-quadrant total-degree agreement.**  For `n ≤ N`, the total-degree `n`
object of `truncLE D N` agrees with that of `D`: only bidegrees `(p, q)` with
`p + q = n` (hence `q ≤ n ≤ N`) contribute, and the inner truncation fixes them. -/
noncomputable def truncLETotalXIso
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    {N n : ℕ} (hn : n ≤ N) :
    ((truncLE D N).total (ComplexShape.up ℕ)).X n ≅
      ((D.total (ComplexShape.up ℕ)).X n) where
  hom := (truncLE D N).totalDesc (fun p q h =>
    (truncLEXIso D (show q ≤ N by have : p + q = n := h; omega) p).hom ≫
      D.ιTotal (ComplexShape.up ℕ) p q n h)
  inv := D.totalDesc (fun p q h =>
    (truncLEXIso D (show q ≤ N by have : p + q = n := h; omega) p).inv ≫
      (truncLE D N).ιTotal (ComplexShape.up ℕ) p q n h)
  hom_inv_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    rw [HomologicalComplex₂.ι_totalDesc_assoc, Category.assoc,
      HomologicalComplex₂.ι_totalDesc, Iso.hom_inv_id_assoc, comp_id]
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    rw [HomologicalComplex₂.ι_totalDesc_assoc, Category.assoc,
      HomologicalComplex₂.ι_totalDesc, Iso.inv_hom_id_assoc, comp_id]

attribute [implicit_reducible] truncLETotalXIso

/-! ## Single-column bicomplex: total complex is a shift of the column

This section handles the base case / quotient piece of the acyclic-assembly
induction: a `(up ℕ, up ℕ)`-bicomplex `S` concentrated in a single inner degree
`q₀` (all bidegrees `(p, q)` with `q ≠ q₀` vanish).  For such an `S` the inner
differential `D₂` of the total complex is zero (it targets inner degree `q₀ ± 1`,
which is a zero object), so `S.total (up ℕ)` is nothing but the outer column
`column S q₀` shifted up in total degree by `q₀`: bidegree `(p, q₀)` sits in total
degree `p + q₀`.

The "degree-`q₀` shift" is realised by Mathlib's `HomologicalComplex.extend`
along the shift embedding `embeddingUp'Add 1 q₀ : Embedding (up ℕ) (up ℕ)`
(`f p = p + q₀`), so `column S q₀` extended along it is zero below total degree
`q₀` and equals `(column S q₀).X p` in total degree `p + q₀` — precisely the
reindexing `n ↦ n - q₀`.  The `ExtendHomology` API then transports acyclicity of
the column to acyclicity of the total complex. -/

/-- The **degree-`q₀` shift embedding** `up ℕ ↪ up ℕ`, `p ↦ p + q₀`, along which
the column of a single-column bicomplex is extended to recover its total complex.
Since `ComplexShape.up ℕ = ComplexShape.up' 1` definitionally, this is Mathlib's
`ComplexShape.Embedding.embeddingUp'Add 1 q₀`. -/
noncomputable def shiftEmb (q₀ : ℕ) :
    ComplexShape.Embedding (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  ComplexShape.embeddingUp'Add 1 q₀

attribute [implicit_reducible] shiftEmb

@[simp] lemma shiftEmb_f (q₀ p : ℕ) : (shiftEmb q₀).f p = p + q₀ := by
  simp [shiftEmb]

/- **Single-column shift isomorphism.**  If the `(up ℕ, up ℕ)`-bicomplex `S` is
concentrated in the single inner degree `q₀` (all bidegrees with `q ≠ q₀` are
zero objects), then its total complex is the degree-`q₀` shift of the column
`column S q₀`, i.e. `column S q₀` extended along `shiftEmb q₀`.

At total degree `n`: the only bidegree `(p, q)` with `p + q = n` contributing to
`(S.total (up ℕ)).X n` has `q = q₀`, `p = n - q₀` (empty when `n < q₀`), matching
the `extend` which is `(column S q₀).X (n - q₀)` for `n ≥ q₀` and `0` otherwise.
The inner total differential `D₂` vanishes (its target inner degree `q₀ ± 1` is a
zero object), so the total differential is the outer differential `D₁` — the
differential of the column, up to the reindexing.

The construction of this isomorphism (degreewise identification plus
compatibility of differentials and signs) is deferred to a follow-up proof
child. -/
-- blueprint.tex foundations:acyclic-resolution (base case: single-column total = shifted column)

/-- The degreewise comparison map from the total complex of a single-column
bicomplex to the shifted column.  In total degree `n`, it sends the summand
`(S.X i₁).X i₂` to the extended column: on the surviving summand `i₂ = q₀`
(where `i₁ + q₀ = n`) it is the canonical identification
`(S.X i₁).X q₀ = (column S q₀).X i₁ ≅ ((column S q₀).extend (shiftEmb q₀)).X n`,
and it is zero on every other (necessarily zero) summand. -/
noncomputable def singleColumnTotalHom
    (S : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [S.HasTotal (ComplexShape.up ℕ)] (q₀ : ℕ)
    (hS : ∀ p q, q ≠ q₀ → IsZero ((S.X p).X q)) :
    S.total (ComplexShape.up ℕ) ⟶ (column S q₀).extend (shiftEmb q₀) where
  f n := S.totalDesc (fun i₁ i₂ hi =>
    if hq : i₂ = q₀ then
      ((S.X i₁).XIsoOfEq hq).hom ≫
        ((column S q₀).extendXIso (shiftEmb q₀)
          (by subst hq; rw [shiftEmb_f]; exact hi)).inv
    else 0)
  comm' := by
    intro n n' hnn'
    apply HomologicalComplex₂.total.hom_ext
    intro i₁ i₂ hi
    by_cases hq : i₂ = q₀
    · -- surviving summand `i₂ = q₀`
      subst hq
      -- `i₁ + i₂ = n`  (here the surviving inner degree `i₂` plays the role of `q₀`)
      have hi' : i₁ + i₂ = n := hi
      have hn' : n + 1 = n' := hnn'
      -- the extend differential on the surviving line
      have hfi : (shiftEmb i₂).f i₁ = n := by rw [shiftEmb_f]; omega
      have hfj : (shiftEmb i₂).f (i₁ + 1) = n' := by rw [shiftEmb_f]; omega
      -- `D₂` vanishes: its target inner degree `i₂ + 1` is a zero object
      have hd₂ : S.d₂ (ComplexShape.up ℕ) i₁ i₂ n' = 0 := by
        rw [S.d₂_eq (ComplexShape.up ℕ) i₁ (ComplexShape.up_mk i₂ (i₂ + 1) rfl)
            n' (show i₁ + (i₂ + 1) = n' by omega)]
        rw [(hS i₁ (i₂ + 1) (by omega)).eq_of_tgt ((S.X i₁).d i₂ (i₂ + 1)) 0]
        rw [zero_comp, smul_zero]
      have hd₁ : S.d₁ (ComplexShape.up ℕ) i₁ i₂ n' =
          (S.d i₁ (i₁ + 1)).f i₂ ≫
            S.ιTotal (ComplexShape.up ℕ) (i₁ + 1) i₂ n' (show (i₁ + 1) + i₂ = n' by omega) := by
        rw [S.d₁_eq (ComplexShape.up ℕ) (ComplexShape.up_mk i₁ (i₁ + 1) rfl)
            i₂ n' (show (i₁ + 1) + i₂ = n' by omega)]
        simp [ComplexShape.ε₁]
      have hιd : S.ιTotal (ComplexShape.up ℕ) i₁ i₂ n hi ≫ (S.total (ComplexShape.up ℕ)).d n n' =
          S.d₁ (ComplexShape.up ℕ) i₁ i₂ n' + S.d₂ (ComplexShape.up ℕ) i₁ i₂ n' := by
        dsimp only [HomologicalComplex₂.total]
        rw [Preadditive.comp_add]
        rw [HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
      -- reindex to `i₁`
      rw [HomologicalComplex₂.ι_totalDesc_assoc,
        (column S i₂).extend_d_eq (shiftEmb i₂) hfi hfj]
      conv_rhs => rw [← assoc, hιd, hd₂, add_zero, hd₁, assoc,
        HomologicalComplex₂.ι_totalDesc]
      simp only [dite_eq_left, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, id_comp,
        Iso.inv_hom_id_assoc]
      rfl
    · -- vanishing summand: source object is zero
      exact (hS i₁ i₂ hq).eq_of_src _ _

attribute [implicit_reducible] singleColumnTotalHom

lemma isIso_singleColumnTotalHom_f
    (S : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [S.HasTotal (ComplexShape.up ℕ)] (q₀ : ℕ)
    (hS : ∀ p q, q ≠ q₀ → IsZero ((S.X p).X q)) (n : ℕ) :
    IsIso ((singleColumnTotalHom S q₀ hS).f n) := by
  by_cases h : ∃ p, p + q₀ = n
  · obtain ⟨p, rfl⟩ := h
    have hfp : (shiftEmb q₀).f p = p + q₀ := by rw [shiftEmb_f]
    refine ⟨((column S q₀).extendXIso (shiftEmb q₀) hfp).hom ≫
        S.ιTotal (ComplexShape.up ℕ) p q₀ (p + q₀) rfl, ?_, ?_⟩
    · -- `hom.f ≫ inv = 𝟙` on the total complex
      apply HomologicalComplex₂.total.hom_ext
      intro i₁ i₂ hi
      by_cases hq : i₂ = q₀
      · subst hq
        have hip : i₁ = p := by
          have : i₁ + i₂ = p + i₂ := hi
          omega
        subst hip
        simp only [singleColumnTotalHom, HomologicalComplex₂.ι_totalDesc_assoc, dite_eq_left,
          HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, id_comp, comp_id,
          Iso.inv_hom_id_assoc]
      · exact (hS i₁ i₂ hq).eq_of_src _ _
    · -- `inv ≫ hom.f = 𝟙` on the extended column
      simp only [singleColumnTotalHom, assoc, HomologicalComplex₂.ι_totalDesc, dite_eq_left,
        HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, id_comp, Iso.hom_inv_id]
  · -- both objects are zero
    have hz2 : IsZero (((column S q₀).extend (shiftEmb q₀)).X n) :=
      (column S q₀).isZero_extend_X (shiftEmb q₀) n (fun p hp => h ⟨p, by
        rw [shiftEmb_f] at hp; exact hp⟩)
    have hz1 : IsZero ((S.total (ComplexShape.up ℕ)).X n) := by
      rw [IsZero.iff_id_eq_zero]
      apply HomologicalComplex₂.total.hom_ext
      intro i₁ i₂ hi
      have hq : i₂ ≠ q₀ := fun hq => h ⟨i₁, by subst hq; exact hi⟩
      rw [comp_id, comp_zero]
      exact (hS i₁ i₂ hq).eq_of_src _ _
    exact ⟨0, hz1.eq_of_src _ _, hz2.eq_of_src _ _⟩

noncomputable def singleColumnTotalIso
    (S : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [S.HasTotal (ComplexShape.up ℕ)] (q₀ : ℕ)
    (hS : ∀ p q, q ≠ q₀ → IsZero ((S.X p).X q)) :
    S.total (ComplexShape.up ℕ) ≅ (column S q₀).extend (shiftEmb q₀) :=
  haveI : ∀ n, IsIso ((singleColumnTotalHom S q₀ hS).f n) :=
    fun n => isIso_singleColumnTotalHom_f S q₀ hS n
  HomologicalComplex.Hom.isoOfComponents
    (fun n => asIso ((singleColumnTotalHom S q₀ hS).f n))
    (fun i j _ => (singleColumnTotalHom S q₀ hS).comm i j)

/-- **Acyclicity transport for a single-column bicomplex.**  If `S` is
concentrated in inner degree `q₀` and its column `column S q₀` is acyclic, then
the total complex `S.total (up ℕ)` is acyclic in every degree.

This is the base case (`N = 0`) and the quotient piece of the acyclic-assembly
induction (`isZero_homology_total_of_columns_acyclic`).  It follows from the
single-column shift isomorphism together with the `ExtendHomology` API: in total
degree `n = p + q₀` the total homology is isomorphic to `(column S q₀).homology p`
(zero by hypothesis), and in total degrees not of that form the extended complex
is exact. -/
-- blueprint.tex foundations:acyclic-resolution (base case acyclicity transport)
theorem isZero_homology_total_of_isSingleColumn
    (S : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [S.HasTotal (ComplexShape.up ℕ)] (q₀ : ℕ)
    (hS : ∀ p q, q ≠ q₀ → IsZero ((S.X p).X q))
    (hcol : ∀ p, IsZero ((column S q₀).homology p))
    (n : ℕ) :
    IsZero ((S.total (ComplexShape.up ℕ)).homology n) := by
  -- Transport along the single-column shift iso to the extended column.
  refine IsZero.of_iso ?_
    ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) n).mapIso
      (singleColumnTotalIso S q₀ hS))
  by_cases h : ∃ p, p + q₀ = n
  · -- `n = p + q₀` is in the image of the shift: homology ≅ column homology.
    obtain ⟨p, rfl⟩ := h
    exact IsZero.of_iso (hcol p)
      ((column S q₀).extendHomologyIso (shiftEmb q₀) (shiftEmb_f q₀ p))
  · -- `n` is not in the image: the extended complex is exact there.
    have hEx : ((column S q₀).extend (shiftEmb q₀)).ExactAt n :=
      (column S q₀).extend_exactAt (shiftEmb q₀) n
        (fun p hp => h ⟨p, by simpa using hp⟩)
    rw [HomologicalComplex.exactAt_iff_isZero_homology] at hEx
    exact hEx

/-! ### Inner-truncation projection and single-column kernel `S`

Sub-lemma (c.1) of the acyclic-assembly induction.

**Correction to the originally-planned direction.**  For *cochain* complexes
(`up ℕ`, the differential raises degree) the inner *stupid* truncation keeping
inner degrees `≤ N` is a **quotient**, not a subcomplex, of the one keeping
`≤ N+1`: the differential `d^N : X_N → X_{N+1}` present in `truncLE D (N+1)` is
killed in `truncLE D N` (its target `X_{N+1}` is a zero object there), so the
identity-on-`q ≤ N` map is a chain map only in the direction
`truncLE D (N+1) ⟶ truncLE D N` (a **projection**).  Correspondingly the
single-column bicomplex `S` concentrated in inner degree `N+1` is the **kernel**
(subobject), giving the short exact sequence
`0 → S → truncLE D (N+1) → truncLE D N → 0`.  This is the mathematically correct
form of the truncation step; the induction (`isZero_homology_total_truncLE_succ`)
is unaffected, as it only needs the two outer terms of the SES to be acyclic. -/

-- blueprint.tex foundations:acyclic-resolution
-- (inner truncation step: projection + single-column kernel)

attribute [local implicit_reducible]
  HomologicalComplex.stupidTruncXIso HomologicalComplex.restrictionXIso in
/-- Differential of a stupid truncation at image degrees: at `i', j'` in the
image of `e`, `(K.stupidTrunc e).d i' j'` is `K.d i' j'` conjugated by the
truncation isomorphisms. -/
lemma stupidTrunc_d_eq {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsRelIff]
    {i j : ι} {i' j' : ι'} (hi : e.f i = i') (hj : e.f j = j') :
    (K.stupidTrunc e).d i' j' =
      (K.stupidTruncXIso e hi).hom ≫ K.d i' j' ≫ (K.stupidTruncXIso e hj).inv := by
  subst hi hj
  change ((K.restriction e).extend e).d (e.f i) (e.f j) = _
  rw [HomologicalComplex.extend_d_eq (K.restriction e) e (i := i) (j := j) rfl rfl,
    HomologicalComplex.restriction_d_eq K e (i := i) (j := j) rfl rfl]
  simp only [HomologicalComplex.stupidTruncXIso, HomologicalComplex.restrictionXIso,
    Iso.trans_hom, Iso.trans_inv, Category.assoc]

/-- The inner-truncation **projection**
`K.stupidTrunc (embLE (N+1)) ⟶ K.stupidTrunc (embLE N)`: identity on inner
degrees `q ≤ N` (via `stupidTruncXIso`), zero onto the vanishing degrees `> N`. -/
noncomputable def innerTruncProjMap (K : HomologicalComplex C (ComplexShape.up ℕ)) (N : ℕ) :
    K.stupidTrunc (embLE (N + 1)) ⟶ K.stupidTrunc (embLE N) where
  f q :=
    if hq : q ≤ N then
      (K.stupidTruncXIso (embLE (N + 1)) (i := ⟨q, by omega⟩) (i' := q) (embLE_f _ _)).hom ≫
        (K.stupidTruncXIso (embLE N) (i := ⟨q, by omega⟩) (i' := q) (embLE_f _ _)).inv
    else 0
  comm' q q' hqq' := by
    have hq' : q + 1 = q' := hqq'
    by_cases hq : q ≤ N
    · by_cases hqN : q' ≤ N
      · -- both degrees survive: identity-on-both, conjugated `K.d`
        rw [dite_eq_left hq, dite_eq_left hqN,
          stupidTrunc_d_eq K (embLE N) (i := ⟨q, by omega⟩) (j := ⟨q', by omega⟩)
            (i' := q) (j' := q') rfl rfl,
          stupidTrunc_d_eq K (embLE (N + 1)) (i := ⟨q, by omega⟩) (j := ⟨q', by omega⟩)
            (i' := q) (j' := q') rfl rfl]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      · -- q' = N+1 leaves the truncation ≤N: target zero, both sides vanish
        rw [dite_eq_right hqN]
        have hz : IsZero ((K.stupidTrunc (embLE N)).X q') :=
          K.isZero_stupidTrunc_X (embLE N) q' (by
            intro i hi
            simp only [embLE] at hi
            have : (i : ℕ) = q' := hi
            have := i.2; omega)
        rw [hz.eq_of_tgt ((K.stupidTrunc (embLE N)).d q q') 0, comp_zero, comp_zero]
    · -- q > N: source zero already at degree q
      rw [dite_eq_right hq, dite_eq_right (by omega : ¬ q' ≤ N), zero_comp, comp_zero]

/-- Naturality of the inner-truncation projection: it is a natural transformation
`innerTruncFunctor (N+1) ⟶ innerTruncFunctor N`. -/
noncomputable def innerTruncProj (N : ℕ) :
    innerTruncFunctor (C := C) (N + 1) ⟶ innerTruncFunctor N where
  app K := innerTruncProjMap K N
  naturality K L φ := by
    ext q
    change (HomologicalComplex.stupidTruncMap φ (embLE (N + 1))).f q ≫
        (innerTruncProjMap L N).f q
      = (innerTruncProjMap K N).f q ≫ (HomologicalComplex.stupidTruncMap φ (embLE N)).f q
    by_cases hq : q ≤ N
    · have keyN1 := HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom φ (embLE (N + 1))
          (i := ⟨q, by omega⟩) (i' := q) (embLE_f _ _)
      have keyN := HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom φ (embLE N)
          (i := ⟨q, by omega⟩) (i' := q) (embLE_f _ _)
      simp only [innerTruncProjMap, dite_eq_left hq]
      rw [← Category.assoc, keyN1, Category.assoc, Category.assoc]
      congr 1
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact keyN.symm
    · have hz : IsZero ((L.stupidTrunc (embLE N)).X q) :=
        L.isZero_stupidTrunc_X (embLE N) q (by
          intro i hi
          simp only [embLE] at hi
          have : (i : ℕ) = q := hi
          have := i.2; omega)
      apply hz.eq_of_tgt

attribute [implicit_reducible] innerTruncProj

/-- **Inner-truncation projection of bicomplexes** `truncLE D (N+1) ⟶ truncLE D N`.
In each outer degree `p` it is `innerTruncProjMap (D.X p) N`: identity on inner
degrees `q ≤ N`, zero onto inner degree `N+1`.  Its kernel is the single-column
bicomplex `S = singleColumnKer D (N+1)` below. -/
noncomputable def truncLEProj
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N : ℕ) :
    truncLE D (N + 1) ⟶ truncLE D N :=
  (NatTrans.mapHomologicalComplex (innerTruncProj N) (ComplexShape.up ℕ)).app D

attribute [implicit_reducible] truncLEProj

/-- **Single-column bicomplex `S`** at inner degree `q₀`: the bicomplex whose
inner complex at each outer degree `p` is `column D q₀` placed in the single inner
degree `q₀`.  Built by applying `single` (in the inner direction) to the column
`column D q₀`, so it is concentrated in inner degree `q₀` with outer differential
the differential of the column. -/
noncomputable def singleColumnKer
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (q₀ : ℕ) :
    HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  ((HomologicalComplex.single C (ComplexShape.up ℕ) q₀).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (column D q₀)

attribute [implicit_reducible] singleColumnKer

/-- `S = singleColumnKer D q₀` is concentrated in inner degree `q₀`: all
bidegrees with `q ≠ q₀` are zero objects (so the single-column API applies). -/
lemma isZero_singleColumnKer_X
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (q₀ p q : ℕ)
    (hq : q ≠ q₀) :
    IsZero (((singleColumnKer D q₀).X p).X q) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) q₀ _ q hq

/-- The `q₀`-th column of `S = singleColumnKer D q₀` is `column D q₀`, so
acyclicity of `column D q₀` transports to `column S q₀`. -/
noncomputable def columnSingleColumnKerIso
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (q₀ : ℕ) :
    column (singleColumnKer D q₀) q₀ ≅ column D q₀ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) q₀ ((column D q₀).X p))
    (by
      intro p p' _
      change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) q₀ ((column D q₀).X p)).hom ≫
          (column D q₀).d p p'
        = ((HomologicalComplex.single C (ComplexShape.up ℕ) q₀).map
            ((column D q₀).d p p')).f q₀ ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) q₀ ((column D q₀).X p')).hom
      rw [HomologicalComplex.single_map_f_self]
      simp)

omit [Abelian C] in
/-- Generic iso-cancellation used to close the kernel-inclusion differential
square.  Stated for *abstract* isos so the proof (which uses `rw`) never sees the
`stupidTruncXIso`/`instances`-transparency landmine present in the concrete
terms; the concrete instance is then supplied by `exact` (full-transparency
unification). -/
private lemma inv_comp_eq_comp_inv_of_naturality {W X Y Z : C}
    (e : W ≅ X) (e' : Y ≅ Z) (m : W ⟶ Y) (c : X ⟶ Z)
    (key : m ≫ e'.hom = e.hom ≫ c) : e.inv ≫ m = c ≫ e'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← key, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- **Kernel-inclusion mono of bicomplexes** `S ⟶ truncLE D (N+1)`, where
`S = singleColumnKer D (N+1)`.  In each outer degree `p` it is the map out of the
single inner complex `single (N+1) ((D.X p).X (N+1))` that is the identity onto
inner degree `N+1` (via `stupidTruncXIso`) and zero out of the other inner
degrees (`S` is a zero object there).  This is the subobject inclusion in the
corrected short exact sequence `0 → S → truncLE D (N+1) → truncLE D N → 0`. -/
noncomputable def singleColumnKerIncl
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N : ℕ) :
    singleColumnKer D (N + 1) ⟶ truncLE D (N + 1) where
  f p := HomologicalComplex.mkHomFromSingle
      (((D.X p).stupidTruncXIso (embLE (N + 1))
        (i := ⟨N + 1, by omega⟩) (i' := N + 1) (embLE_f _ _)).inv)
      (by
        intro k hk
        exact (isZero_truncLE_X D (by
          have : N + 1 + 1 = k := hk
          omega) p).eq_of_tgt _ _)
  comm' p p' hpp' := by
    -- Differential-compatibility square of the kernel inclusion.  Reduce to the
    -- single nonzero inner degree `N+1` via `from_single_hom_ext`; there the map
    -- out of `single` is `singleObjXSelf.hom ≫ stupidTruncXIso.inv`
    -- (`mkHomFromSingle_f`), the source differential is `single`-applied to the
    -- column differential (`single_map_f_self`), and the target differential is
    -- `stupidTruncMap (D.d p p')`.  The square then closes by the naturality
    -- lemma `stupidTruncMap_stupidTruncXIso_hom` after cancelling the
    -- `singleObjXSelf` isomorphisms.  Deferred: the `simp`-normalisation of this
    -- goal hits the `stupidTruncXIso`/`instances`-transparency landmine, so it
    -- needs a syntactic (rw/conv-only) finish.
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    rw [show (singleColumnKer D (N + 1)).d p p'
        = (HomologicalComplex.single C (ComplexShape.up ℕ) (N + 1)).map
            ((column D (N + 1)).d p p') from rfl,
      show (truncLE D (N + 1)).d p p'
        = (innerTruncFunctor (N + 1)).map (D.d p p') from rfl,
      HomologicalComplex.single_map_f_self,
      HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.mkHomFromSingle_f,
      Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    -- Remaining goal: `sHom ≫ isoXp.inv ≫ M = sHom ≫ colD ≫ isoXp'.inv`.
    -- The `singleObjXSelf` legs (`sHom`) are common; the tail is the rearranged
    -- naturality of `stupidTruncXIso` along `D.d p p'`, packaged in
    -- `inv_comp_eq_comp_inv_of_naturality` so no `rw`/`simp` ever touches the
    -- landmine-prone concrete `stupidTruncXIso` terms.
    have key := HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom
      (D.d p p') (embLE (N + 1)) (i := ⟨N + 1, by omega⟩) (i' := N + 1) (embLE_f _ _)
    exact congrArg (fun t =>
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) (N + 1)
          ((column D (N + 1)).X p)).hom ≫ t)
      (inv_comp_eq_comp_inv_of_naturality
        ((D.X p).stupidTruncXIso (embLE (N + 1))
          (i := ⟨N + 1, by omega⟩) (i' := N + 1) (embLE_f _ _))
        ((D.X p').stupidTruncXIso (embLE (N + 1))
          (i := ⟨N + 1, by omega⟩) (i' := N + 1) (embLE_f _ _))
        _ _ key)

/-! ## Truncation short exact sequence and long exact homology sequence

Sub-lemma (c) of the acyclic-assembly induction
(`isZero_homology_total_of_columns_acyclic`).  Because for cochain complexes the
inner stupid truncation `≤ N` is a QUOTIENT (not a subcomplex) of `≤ N+1` (see
the direction note at `truncLEProj`), the inner truncation `truncLE D (N+1)` fits
into a degreewise-split short exact sequence of bicomplexes
`0 → S → truncLE D (N+1) → truncLE D N → 0`
where `S = singleColumnKer D (N+1)` is concentrated in the single inner degree
`N+1`, its column `column S (N+1)` is `column D (N+1)` (via
`columnSingleColumnKerIso`), and the projection is `truncLEProj D N`.  Applying
the total-complex functor (exact, since it is a finite direct sum in each total
degree) yields a degreewise-split short exact sequence of total cochain
complexes, whose long exact homology sequence gives the induction step below:
if `truncLE D N` and the single-column sub `S` are acyclic, then so is
`truncLE D (N+1)`.

Child `-3-1` (this file) builds the projection `truncLEProj`, the single-column
kernel `S = singleColumnKer`, its zero property `isZero_singleColumnKer_X`, and
the column iso `columnSingleColumnKerIso`.  The degreewise-split total short
exact sequence is deferred to child `-3-2`, and the long exact homology
corollary below to child `-3-3`. -/

/-! ### The degreewise-split short exact sequence of total complexes

Child `-3-2`/`-3-2-2` deliverable.  The kernel-inclusion mono
`singleColumnKerIncl D N` and the projection `truncLEProj D N` assemble the
degreewise-split short exact sequence of bicomplexes
`0 → S → truncLE D (N+1) → truncLE D N → 0` (`S = singleColumnKer D (N+1)`),
packaged as `truncStepBicplxSES`.  The total-complex functor is additive
(`totalFunctor_additive`), so applying it yields the short exact sequence of
total cochain complexes `truncStepTotalSES`.  This SES is short-exact because it
is short-exact in every total degree `n` (`HomologicalComplex`'s degreewise
criterion): in degree `n` it is the coproduct over `p + q = n` of the
BIDEGREEWISE-split sequences (`truncStepBidegreeSplitting`), assembled by
`totalDesc` into a per-total-degree `Splitting` (`totalStepSC_splitting`).  Note
the SES does NOT split as a sequence of bicomplexes (a chain-map section cannot
exist once an inner differential is nonzero); only the per-degree splittings
exist, which is all the degreewise criterion needs. -/

-- blueprint.tex foundations:acyclic-resolution (total-complex functor is additive)
/-- The total-complex functor on `(up ℕ, up ℕ)`-bicomplexes is additive: on
components `total.map` is `GradedObject.mapMap`, which is additive; here proved
by the total-complex `ιTotal` extensionality. -/
lemma total_map_add
    {K L : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)} (a b : K ⟶ L) :
    HomologicalComplex₂.total.map (a + b) (ComplexShape.up ℕ) =
      HomologicalComplex₂.total.map a (ComplexShape.up ℕ) +
        HomologicalComplex₂.total.map b (ComplexShape.up ℕ) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  simp only [HomologicalComplex.add_f_apply, Preadditive.comp_add, Preadditive.add_comp,
    HomologicalComplex₂.ιTotal_map]

instance totalFunctor_additive :
    (HomologicalComplex₂.totalFunctor C (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ)).Additive where
  map_add := total_map_add _ _

-- blueprint.tex foundations:acyclic-resolution (truncation-step SES of bicomplexes)
attribute [local implicit_reducible] CategoryTheory.NatTrans.mapHomologicalComplex in
/-- The kernel-inclusion mono followed by the projection is zero: at each outer
degree `p` the composite lands (after `from_single_hom_ext`) in inner degree
`N+1`, which the projection kills (`innerTruncProjMap`, `dif_neg`). -/
lemma singleColumnKerIncl_comp_truncLEProj
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N : ℕ) :
    singleColumnKerIncl D N ≫ truncLEProj D N = 0 := by
  apply HomologicalComplex.hom_ext
  intro p
  rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
  apply HomologicalComplex.from_single_hom_ext (j := N + 1)
  rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
  change _ ≫ (innerTruncProjMap (D.X p) N).f (N + 1) = 0
  rw [innerTruncProjMap]
  dsimp only
  rw [dite_eq_right (by omega : ¬ N + 1 ≤ N), comp_zero]

/-- **Truncation-step short exact sequence of bicomplexes** `0 → S → truncLE D
(N+1) → truncLE D N → 0` with `S = singleColumnKer D (N+1)`.  Kernel inclusion
`singleColumnKerIncl D N`, projection `truncLEProj D N`. -/
noncomputable def truncStepBicplxSES
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N : ℕ) :
    ShortComplex (HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :=
  ShortComplex.mk (singleColumnKerIncl D N) (truncLEProj D N)
    (singleColumnKerIncl_comp_truncLEProj D N)

attribute [implicit_reducible] truncStepBicplxSES

-- blueprint.tex foundations:acyclic-resolution (bidegree short complex of the truncation step)
/-- **The truncation-step short complex in a single bidegree `(p, q)`**:
`S^{p,q} → truncLE(N+1)^{p,q} → truncLE(N)^{p,q}`, i.e. the inner degree-`q`
component (in outer degree `p`) of `truncStepBicplxSES`.  Its maps are
`((singleColumnKerIncl D N).f p).f q` and `((truncLEProj D N).f p).f q`;
composition is zero because it already is at the level of bicomplexes
(`singleColumnKerIncl_comp_truncLEProj`). -/
noncomputable def truncStepBidegreeSC
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N p q : ℕ) :
    ShortComplex C :=
  ShortComplex.mk (((singleColumnKerIncl D N).f p).f q) (((truncLEProj D N).f p).f q)
    (by
      rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
        singleColumnKerIncl_comp_truncLEProj, HomologicalComplex.zero_f,
        HomologicalComplex.zero_f])

set_option backward.isDefEq.respectTransparency false in
/-- **Bidegreewise splitting of the truncation-step SES.**  In each bidegree
`(p, q)` the sequence `0 → S^{p,q} → truncLE(N+1)^{p,q} → truncLE(N)^{p,q} → 0`
is split (as a sequence of objects of `C`, with NO chain-map compatibility
required — that is exactly why this splits although the bicomplex-level SES does
not): for `q ≤ N` the projection identifies the two truncations and `S` is zero,
for `q = N+1` only `S` and `truncLE(N+1)` are nonzero (identified by
`stupidTruncXIso`), and for `q > N+1` all three are zero.  Construction deferred
to child `-1`. -/
noncomputable def truncStepBidegreeSplitting
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N p q : ℕ) :
    (truncStepBidegreeSC D N p q).Splitting := by
  by_cases hqN : q ≤ N
  · -- `q ≤ N`: `S^{p,q}` is a zero object and the projection `g` is an iso.
    refine ShortComplex.Splitting.ofIsZeroOfIsIso (truncStepBidegreeSC D N p q)
      (isZero_singleColumnKer_X D (N + 1) p q (by omega)) ?_
    -- `g = (innerTruncProjMap (D.X p) N).f q`, which on `q ≤ N` is a conjugation
    -- of `stupidTruncXIso` isomorphisms (`dif_pos`), hence an isomorphism.
    have hg : (truncStepBidegreeSC D N p q).g
        = ((D.X p).stupidTruncXIso (embLE (N + 1))
            (i := ⟨q, by omega⟩) (i' := q) (embLE_f _ _)).hom ≫
          ((D.X p).stupidTruncXIso (embLE N)
            (i := ⟨q, by omega⟩) (i' := q) (embLE_f _ _)).inv := by
      change (innerTruncProjMap (D.X p) N).f q = _
      rw [innerTruncProjMap]
      dsimp only
      rw [dite_eq_left hqN]
    rw [hg]
    infer_instance
  by_cases heq : q = N + 1
  · -- `q = N+1`: `truncLE(N)^{p,q}` is a zero object and the inclusion `f` is an iso.
    subst heq
    refine ShortComplex.Splitting.ofIsIsoOfIsZero (truncStepBidegreeSC D N p (N + 1)) ?_
      (isZero_truncLE_X D (by omega) p)
    -- `f = (singleObjXSelf).hom ≫ (stupidTruncXIso).inv` (`mkHomFromSingle_f`),
    -- a composite of isomorphisms.
    have hf : (truncStepBidegreeSC D N p (N + 1)).f
        = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) (N + 1)
            ((column D (N + 1)).X p)).hom ≫
          ((D.X p).stupidTruncXIso (embLE (N + 1))
            (i := ⟨N + 1, by omega⟩) (i' := N + 1) (embLE_f _ _)).inv := by
      dsimp only [truncStepBidegreeSC, singleColumnKerIncl]
      rw [HomologicalComplex.mkHomFromSingle_f]
    rw [hf]
    infer_instance
  · -- `q > N+1`: all three objects are zero; the splitting is trivial.
    have hX1 : IsZero ((truncStepBidegreeSC D N p q).X₁) :=
      isZero_singleColumnKer_X D (N + 1) p q (by omega)
    have hX2 : IsZero ((truncStepBidegreeSC D N p q).X₂) :=
      isZero_truncLE_X D (by omega) p
    have hX3 : IsZero ((truncStepBidegreeSC D N p q).X₃) :=
      isZero_truncLE_X D (by omega) p
    exact
      { r := 0
        s := 0
        f_r := hX1.eq_of_src _ _
        s_g := hX3.eq_of_src _ _
        id := hX2.eq_of_src _ _ }

/-- Bidegree retraction, with the concrete object type fixed (elaborated once) so
that `totalDesc` and `rw` below never re-trigger the
`ShortComplex.X₂`-vs-concrete-object transparency landmine.  Stated in terms of
the short-complex `truncStepBicplxSES` projections so that everything downstream
matches the objects produced by `total.hom_ext`. -/
noncomputable def bidegR
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N p q : ℕ) :
    (((truncStepBicplxSES D N).X₂).X p).X q ⟶ (((truncStepBicplxSES D N).X₁).X p).X q :=
  (truncStepBidegreeSplitting D N p q).r

/-- Bidegree section, concrete-typed (see `bidegR`). -/
noncomputable def bidegS
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N p q : ℕ) :
    (((truncStepBicplxSES D N).X₃).X p).X q ⟶ (((truncStepBicplxSES D N).X₂).X p).X q :=
  (truncStepBidegreeSplitting D N p q).s

lemma bideg_f_r (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N p q : ℕ) :
    (((truncStepBicplxSES D N).f).f p).f q ≫ bidegR D N p q = 𝟙 _ :=
  (truncStepBidegreeSplitting D N p q).f_r

lemma bideg_s_g (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N p q : ℕ) :
    bidegS D N p q ≫ (((truncStepBicplxSES D N).g).f p).f q = 𝟙 _ :=
  (truncStepBidegreeSplitting D N p q).s_g

lemma bideg_id (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N p q : ℕ) :
    bidegR D N p q ≫ (((truncStepBicplxSES D N).f).f p).f q
      + (((truncStepBicplxSES D N).g).f p).f q ≫ bidegS D N p q = 𝟙 _ :=
  (truncStepBidegreeSplitting D N p q).id

/-- **Truncation-step short exact sequence of total complexes** in
`CochainComplex C ℕ`, obtained by applying the (additive) total-complex functor
to `truncStepBicplxSES`.  Its objects are `S.total`, `(truncLE D (N+1)).total`,
`(truncLE D N).total` and its maps are `total.map (singleColumnKerIncl D N)` and
`total.map (truncLEProj D N)`. -/
noncomputable def truncStepTotalSES
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N : ℕ) :
    ShortComplex (CochainComplex C ℕ) :=
  (truncStepBicplxSES D N).map
    (HomologicalComplex₂.totalFunctor C (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ))

attribute [implicit_reducible] truncStepTotalSES

-- blueprint.tex foundations:acyclic-resolution (truncation-step total SES in a fixed total degree)
/-- **The truncation-step total SES evaluated in total degree `n`.**  Same maps
as `(truncStepTotalSES D N).map (eval n)`, but stated with the objects written
syntactically as `(·).total.X n` (rather than through `totalFunctor.obj`), so
that `ιTotal`/`totalDesc`/`ιTotal_map` apply without hitting the total-complex
transparency landmine.  It is definitionally equal to that evaluated short
complex. -/
@[reducible]
noncomputable def totalStepSC
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N n : ℕ) :
    ShortComplex C :=
  ShortComplex.mk
    ((HomologicalComplex₂.total.map (truncStepBicplxSES D N).f (ComplexShape.up ℕ)).f n)
    ((HomologicalComplex₂.total.map (truncStepBicplxSES D N).g (ComplexShape.up ℕ)).f n)
    ((truncStepTotalSES D N).map (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).zero

-- blueprint.tex foundations:acyclic-resolution
-- (truncation-step total SES splits in each total degree)
/-- **Per-total-degree splitting of the truncation-step total SES.**  In total
degree `n` the three total objects are the coproducts `⨁_{p+q=n} (·)^{p,q}`, and
`total.map` acts summandwise (`ιTotal_map`).  So the bidegreewise splittings
(`truncStepBidegreeSplitting`) assemble, via `totalDesc`, into a splitting of the
total-degree-`n` short complex: the retraction and section are the coproducts of
the bidegree retractions/sections.  (This is what replaces the nonexistent
bicomplex-level `Splitting`: no inner-differential compatibility is imposed on a
single degree, so the assembly goes through.) -/
noncomputable def totalStepSC_splitting
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N n : ℕ) :
    (totalStepSC D N n).Splitting where
  r := (truncStepBicplxSES D N).X₂.totalDesc
    (fun p q h => bidegR D N p q ≫
      (truncStepBicplxSES D N).X₁.ιTotal (ComplexShape.up ℕ) p q n h)
  s := (truncStepBicplxSES D N).X₃.totalDesc
    (fun p q h => bidegS D N p q ≫
      (truncStepBicplxSES D N).X₂.ιTotal (ComplexShape.up ℕ) p q n h)
  f_r := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    rw [comp_id, ← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc,
      HomologicalComplex₂.ι_totalDesc, ← Category.assoc, bideg_f_r, Category.id_comp]
  s_g := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    rw [comp_id, ← Category.assoc, HomologicalComplex₂.ι_totalDesc, Category.assoc,
      HomologicalComplex₂.ιTotal_map, ← Category.assoc, bideg_s_g, Category.id_comp]
  id := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    rw [comp_id, Preadditive.comp_add,
      HomologicalComplex₂.ι_totalDesc_assoc, Category.assoc, HomologicalComplex₂.ιTotal_map,
      ← Category.assoc ((truncStepBicplxSES D N).X₂.ιTotal (ComplexShape.up ℕ) p q n h),
      HomologicalComplex₂.ιTotal_map, Category.assoc, HomologicalComplex₂.ι_totalDesc,
      ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, bideg_id,
      Category.id_comp]

-- blueprint.tex foundations:acyclic-resolution
-- (truncation-step SES of total complexes is short exact)
/-- **The truncation-step total SES is short exact.**  It is short exact in every
total degree `n` (`totalStepSC_splitting`, whose `.shortExact` gives the
degreewise short-exactness; `totalStepSC D N n` is definitionally the evaluation
of `truncStepTotalSES` at `n`), hence short exact by
`HomologicalComplex.shortExact_of_degreewise_shortExact`.

Note: the SES is NOT split as a sequence of bicomplexes (a chain-map section
cannot exist once an inner differential `d^N` is nonzero); it splits only in
each total degree, which is what the degreewise criterion needs. -/
theorem truncStepTotalSES_shortExact
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (N : ℕ) :
    (truncStepTotalSES D N).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n => (totalStepSC_splitting D N n).shortExact)

-- blueprint.tex foundations:acyclic-resolution (SES/LES induction step: acyclic truncation extends)
/-- **Induction step for acyclic assembly.**  If the total complex of the inner
truncation `truncLE D N` is acyclic and the column `column D (N+1)` is acyclic,
then the total complex of `truncLE D (N+1)` is acyclic.

Proof route (child `-3-3`): the degreewise-split short exact sequence of total
complexes `0 → S.total → (truncLE D (N+1)).total → (truncLE D N).total → 0`
(with `S = singleColumnKer D (N+1)` the single-column kernel, `S.total` acyclic
by `isZero_homology_total_of_isSingleColumn` applied through
`columnSingleColumnKerIso`) yields, via the `ShortComplex.ShortExact` long exact
homology sequence, that the middle term is acyclic whenever the two outer terms
are. -/
theorem isZero_homology_total_truncLE_succ
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    (N : ℕ)
    (hprev : ∀ n, IsZero (((truncLE D N).total (ComplexShape.up ℕ)).homology n))
    (hcol : ∀ p, IsZero ((column D (N + 1)).homology p))
    (n : ℕ) :
    IsZero (((truncLE D (N + 1)).total (ComplexShape.up ℕ)).homology n) := by
  -- The single-column kernel `S = singleColumnKer D (N+1)` is acyclic: it is
  -- concentrated in inner degree `N+1` (`isZero_singleColumnKer_X`) and its
  -- `(N+1)`-column is `column D (N+1)` (`columnSingleColumnKerIso`), acyclic by
  -- `hcol`.  Hence `S.total` has vanishing homology in every degree.
  have hS0 : ∀ m,
      IsZero (((singleColumnKer D (N + 1)).total (ComplexShape.up ℕ)).homology m) := by
    intro m
    refine isZero_homology_total_of_isSingleColumn (singleColumnKer D (N + 1)) (N + 1)
      (fun p q hq => isZero_singleColumnKer_X D (N + 1) p q hq) (fun p => ?_) m
    exact IsZero.of_iso (hcol p)
      ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) p).mapIso
        (columnSingleColumnKerIso D (N + 1)))
  -- Long exact homology sequence of the degreewise-split total SES
  -- `0 → S.total → (truncLE D (N+1)).total → (truncLE D N).total → 0`.
  have hSE := truncStepTotalSES_shortExact D N
  have ex := hSE.homology_exact₂ n
  -- Both outer terms vanish, so the middle homology vanishes by exactness.
  exact ex.isZero_of_both_zeros ((hS0 n).eq_zero_of_src _) ((hprev n).eq_zero_of_tgt _)

/-! ### Compatibility of the truncation identifications with the differentials -/

set_option backward.isDefEq.respectTransparency false in
/-- A stupid truncation's differential agrees with the original complex's
differential through `stupidTruncXIso`, on the degrees in the image of the
embedding. -/
lemma stupidTruncXIso_hom_d {ι' ι : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsRelIff]
    {i j : ι} {i' j' : ι'} (hi : e.f i = i') (hj : e.f j = j') :
    (K.stupidTruncXIso e hi).hom ≫ K.d i' j' =
      (K.stupidTrunc e).d i' j' ≫ (K.stupidTruncXIso e hj).hom := by
  subst hi hj
  dsimp only [HomologicalComplex.stupidTrunc, HomologicalComplex.stupidTruncXIso]
  rw [HomologicalComplex.extend_d_eq _ e rfl rfl]
  simp [HomologicalComplex.restriction_d]

/-- Compatibility of `truncLEXIso` with the inner differential. -/
lemma truncLEXIso_hom_d
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    {N q : ℕ} (hq : q ≤ N) (hq1 : q + 1 ≤ N) (p : ℕ) :
    (truncLEXIso D hq p).hom ≫ (D.X p).d q (q + 1) =
      ((truncLE D N).X p).d q (q + 1) ≫ (truncLEXIso D hq1 p).hom :=
  stupidTruncXIso_hom_d (D.X p) (embLE N)
    (i := ⟨q, by omega⟩) (i' := q) (embLE_f _ _) (j := ⟨q + 1, by omega⟩) (j' := q + 1)
    (embLE_f _ _)

/-- Compatibility of `truncLEXIso` with the outer (bicomplex) differential. -/
lemma truncLEd_f_comm
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    {N q : ℕ} (hq : q ≤ N) (p p' : ℕ) :
    (truncLEXIso D hq p).hom ≫ (D.d p p').f q =
      ((truncLE D N).d p p').f q ≫ (truncLEXIso D hq p').hom :=
  (HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom (D.d p p') (embLE N)
    (i := ⟨q, by omega⟩) (i' := q) (embLE_f _ _)).symm

/-- The composite of a total-complex summand inclusion with the total differential
splits as `d₁ + d₂`. -/
lemma ιTotal_comp_total_d
    (X : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [X.HasTotal (ComplexShape.up ℕ)] {p q m : ℕ} (hm : p + q = m) (m' : ℕ) :
    X.ιTotal (ComplexShape.up ℕ) p q m hm ≫ (X.total (ComplexShape.up ℕ)).d m m' =
      X.d₁ (ComplexShape.up ℕ) p q m' + X.d₂ (ComplexShape.up ℕ) p q m' := by
  dsimp only [HomologicalComplex₂.total]
  rw [Preadditive.comp_add]
  rw [HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]

/-- **Chain-map commutation in the range `≤ N`.** -/
lemma truncLETotalXIso_hom_comm
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    (truncLETotalXIso D hi).hom ≫ (D.total (ComplexShape.up ℕ)).d i j =
      ((truncLE D N).total (ComplexShape.up ℕ)).d i j ≫ (truncLETotalXIso D hj).hom := by
  by_cases hr : (ComplexShape.up ℕ).Rel i j
  · have hij : i + 1 = j := hr
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    have hpqi : p + q = i := hpq
    have hqi : q ≤ N := by omega
    have hj1 : (p + 1) + q = j := by omega
    have hj2 : p + (q + 1) = j := by omega
    have hq1 : q + 1 ≤ N := by omega
    have relp : (ComplexShape.up ℕ).Rel p (p + 1) := ComplexShape.up_mk p (p + 1) rfl
    have relq : (ComplexShape.up ℕ).Rel q (q + 1) := ComplexShape.up_mk q (q + 1) rfl
    dsimp only [truncLETotalXIso]
    rw [HomologicalComplex₂.ι_totalDesc_assoc, assoc, ιTotal_comp_total_d D hpq j,
      D.d₁_eq (ComplexShape.up ℕ) relp q j hj1,
      D.d₂_eq (ComplexShape.up ℕ) p relq j hj2]
    rw [← assoc, ιTotal_comp_total_d (truncLE D N) hpq j,
      (truncLE D N).d₁_eq (ComplexShape.up ℕ) relp q j hj1,
      (truncLE D N).d₂_eq (ComplexShape.up ℕ) p relq j hj2]
    simp only [Preadditive.comp_add, Preadditive.add_comp,
      Linear.comp_units_smul, Linear.units_smul_comp, assoc,
      HomologicalComplex₂.ι_totalDesc]
    rw [← assoc ((truncLEXIso D hqi p).hom), truncLEd_f_comm D hqi p (p + 1),
      ← assoc ((truncLEXIso D hqi p).hom), truncLEXIso_hom_d D hqi hq1 p, assoc, assoc]
  · rw [(D.total (ComplexShape.up ℕ)).shape i j hr,
      ((truncLE D N).total (ComplexShape.up ℕ)).shape i j hr, comp_zero, zero_comp]

-- blueprint.tex foundations:acyclic-resolution (local homology comparison for inner truncation)
/-- **Local homology comparison for the inner truncation.**  For `n + 1 ≤ N` the
inner truncation `truncLE D N` agrees with `D` on all total degrees `≤ N`
(`truncLETotalXIso`), in particular on `n - 1, n, n + 1`, so their total
complexes have the same homology in degree `n`.  This is the neighbourhood
agreement used to transport acyclicity of the finite truncations back to `D`.

Proof (child `-4-1`): the degreewise identifications `truncLETotalXIso D _`
commute with the total differential in the range `≤ N`, giving an isomorphism of
the degree-`n` short complexes and hence of homology. -/
noncomputable def homology_total_truncLE_iso
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    (N n : ℕ) (hn : n + 1 ≤ N) :
    ((truncLE D N).total (ComplexShape.up ℕ)).homology n ≅
      ((D.total (ComplexShape.up ℕ)).homology n) := by
  have hnle : n ≤ N := by omega
  have hnext : (ComplexShape.up ℕ).next n ≤ N := by rw [CochainComplex.next]; omega
  have hprev : (ComplexShape.up ℕ).prev n ≤ N := by
    cases n with
    | zero => rw [CochainComplex.prev_nat_zero]; omega
    | succ m => rw [CochainComplex.prev_nat_succ]; omega
  exact ShortComplex.homologyMapIso
    (ShortComplex.isoMk
      (truncLETotalXIso D hprev) (truncLETotalXIso D hnle) (truncLETotalXIso D hnext)
      (truncLETotalXIso_hom_comm D hprev hnle)
      (truncLETotalXIso_hom_comm D hnle hnext))

/-- **Acyclic assembly (core).**  A first-quadrant `(up ℕ, up ℕ)`-bicomplex `D`
(with a total complex) whose every column is acyclic has an acyclic total complex.

Because the index category is `ℕ × ℕ`, `D` is automatically first-quadrant: for
each total degree `n` only the finitely many bidegrees `p + q = n` with
`p, q ≥ 0` contribute to `(D.total (up ℕ)).X n`.  The hypothesis `hcol` says each
column `column D q` (the complex `p ↦ D^{p,q}` in the outer direction) is exact in
every degree.  The conclusion is that every homology object of the total complex
vanishes.

This is the spectral-sequence-collapse / acyclic-assembly fact and is the
reusable core behind `quasiIso_of_columns_resolution` (via the mapping cone of an
edge map).  Mathlib packages the total-complex differential splitting
(`HomologicalComplex₂.total_d`, `d₁`, `d₂`) and `TotalComplexSymmetry` but no
comparison between total-complex and column homology, so this must be built; the
proof (finite induction on inner degree via a stupid-truncation filtration in the
`p`-direction and the associated long exact / mapping-cone sequences) is deferred
to a follow-up task. -/
-- blueprint.tex foundations:acyclic-resolution (reusable core: acyclic columns ⇒ acyclic total)
theorem isZero_homology_total_of_columns_acyclic
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (hcol : ∀ q p, IsZero ((column D q).homology p))
    (n : ℕ) :
    IsZero ((D.total (ComplexShape.up ℕ)).homology n) := by
  -- Step 1: every finite inner truncation has an acyclic total complex.
  -- Induction on the truncation bound `N`: base `N = 0` is a single column
  -- (child (b)); step `N ↦ N+1` is the truncation SES/LES corollary (child (c)).
  have htr : ∀ N m,
      IsZero (((truncLE D N).total (ComplexShape.up ℕ)).homology m) := by
    intro N
    induction N with
    | zero =>
        intro m
        refine isZero_homology_total_of_isSingleColumn (truncLE D 0) 0 ?_ ?_ m
        · -- `truncLE D 0` is concentrated in inner degree `0`.
          intro p q hq
          exact isZero_truncLE_X D (Nat.pos_of_ne_zero hq) p
        · -- its column at `0` is `column D 0`, acyclic by hypothesis.
          intro p
          exact IsZero.of_iso (hcol 0 p)
            ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) p).mapIso
              (columnTruncLEIso D (le_refl 0)))
    | succ N ih =>
        intro m
        exact isZero_homology_total_truncLE_succ D N ih (hcol (N + 1)) m
  -- Step 2: for `N ≥ n+1` the truncation agrees with `D` in a neighbourhood of
  -- total degree `n`, hence has the same homology there (child (d)).
  exact IsZero.of_iso (htr (n + 1) n)
    (homology_total_truncLE_iso D (n + 1) n (le_refl _)).symm

-- blueprint.tex foundations:acyclic-resolution (augBicplx has acyclic total complex)
/-- **The total complex of `augBicplx` is acyclic.**  Apply the reusable core
`isZero_homology_total_of_columns_acyclic` to `augBicplx …`.  Its
column-acyclicity hypothesis is `isZero_homology_column_augBicplx`: via
`columnAugBicplxIso`, each column `column (augBicplx …) q` is isomorphic to the
augmented column `augColColumn D E augCol q`, which is acyclic exactly because
`augCol q` is a `QuasiIso` (hypothesis `hqi`).  Same binders as
`quasiIso_of_columns_resolution`. -/
theorem isZero_homology_total_augBicplx
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (E : CochainComplex C ℕ)
    (e : ∀ q, E.X q ⟶ (D.X 0).X q)
    (φ : E ⟶ D.total (ComplexShape.up ℕ))
    (hφ : ∀ q, φ.f q = e q ≫ D.ιTotal (ComplexShape.up ℕ) 0 q q (by simp))
    (augCol : ∀ q,
      ((HomologicalComplex.single C (ComplexShape.up ℕ) 0).obj (E.X q)) ⟶ column D q)
    (haug : ∀ q,
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.X q)).inv ≫
        (augCol q).f 0 = e q)
    [hqi : ∀ q, QuasiIso (augCol q)]
    (n : ℕ) :
    IsZero (((augBicplx D E e φ hφ augCol haug).total (ComplexShape.up ℕ)).homology n) :=
  isZero_homology_total_of_columns_acyclic (augBicplx D E e φ hφ augCol haug)
    (isZero_homology_column_augBicplx D E e φ hφ augCol haug) n


/-! ### Outer (`p`-direction) stupid truncation `σ_{≥1}` of `augBicplx`

The outer analogue of the inner truncation machinery
(`truncLE`/`truncLEProj`/`singleColumnKerIncl`/`truncStepBicplxSES`), but ONE
CATEGORY UP: we truncate the augmented bicomplex `augBicplx` in the OUTER
(`p`) direction, keeping outer degrees `p ≥ 1`.  The base category here is
`CochainComplex C ℕ` (abelian), so `HomologicalComplex.stupidTrunc` applies
directly to `augBicplx : HomologicalComplex (CochainComplex C ℕ) (up ℕ)`.

This assembles the outer short exact sequence of bicomplexes
`0 → σ_{≥1}(augBicplx) → augBicplx → (single 0).obj E → 0` collapsing the
outer column `0` (which is `E`) onto the single complex.  Feeds sibling
`…-1-1-2` (bidegree splitting) and parent-sibling `…-3-1-2`. -/
-- blueprint.tex foundations:acyclic-resolution (outer stupid truncation σ_{≥1} of augBicplx)

/-- `shiftEmb q₀` is a relative-iff embedding (it is `embeddingUp'Add 1 q₀`),
as needed by `stupidTrunc`/`extend`. -/
instance (q₀ : ℕ) : (shiftEmb q₀).IsRelIff :=
  inferInstanceAs (ComplexShape.embeddingUp'Add 1 q₀).IsRelIff

set_option backward.isDefEq.respectTransparency false in
/-- General (category-polymorphic) version of `stupidTruncXIso_hom_d`: a stupid
truncation's differential agrees with the original complex's differential
through `stupidTruncXIso`, on degrees in the image of the embedding.  Stated for
an arbitrary base category `A` so it applies with `A = CochainComplex C ℕ` in
the outer direction (the file-local `stupidTruncXIso_hom_d` is fixed to `C`). -/
private lemma stupidTruncXIso_hom_d_gen {A : Type*} [Category A]
    [Limits.HasZeroMorphisms A] [Limits.HasZeroObject A]
    {ι' ιₐ : Type*} {c : ComplexShape ιₐ} {c' : ComplexShape ι'}
    (K : HomologicalComplex A c') (ee : c.Embedding c') [ee.IsRelIff]
    {i j : ιₐ} {i' j' : ι'} (hi : ee.f i = i') (hj : ee.f j = j') :
    (K.stupidTruncXIso ee hi).hom ≫ K.d i' j' =
      (K.stupidTrunc ee).d i' j' ≫ (K.stupidTruncXIso ee hj).hom := by
  subst hi hj
  dsimp only [HomologicalComplex.stupidTrunc, HomologicalComplex.stupidTruncXIso]
  rw [HomologicalComplex.extend_d_eq _ ee rfl rfl]
  simp [HomologicalComplex.restriction_d]

section OuterTrunc

variable
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (E : CochainComplex C ℕ)
    (e : ∀ q, E.X q ⟶ (D.X 0).X q)
    (φ : E ⟶ D.total (ComplexShape.up ℕ))
    (hφ : ∀ q, φ.f q = e q ≫ D.ιTotal (ComplexShape.up ℕ) 0 q q (by simp))
    (augCol : ∀ q,
      ((HomologicalComplex.single C (ComplexShape.up ℕ) 0).obj (E.X q)) ⟶ column D q)
    (haug : ∀ q,
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.X q)).inv ≫
        (augCol q).f 0 = e q)

/-- **Outer stupid truncation `σ_{≥1}(augBicplx)`.**  The outer stupid
truncation of `augBicplx` along `shiftEmb 1` (image `{n ≥ 1}`): keeps the outer
degrees `p ≥ 1` (i.e. the columns `D.X p`), and is a zero complex in outer
degree `0` (where `augBicplx` is `E`). -/
noncomputable def outerTrunc1 :
    HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  (augBicplx D E e φ hφ augCol haug).stupidTrunc (shiftEmb 1)

attribute [implicit_reducible] outerTrunc1

/-- In outer degree `0`, `outerTrunc1` is a zero object (no `i` has
`(shiftEmb 1).f i = 0`, since `i + 1 ≥ 1`). -/
lemma isZero_outerTrunc1_X_zero :
    IsZero ((outerTrunc1 D E e φ hφ augCol haug).X 0) :=
  (augBicplx D E e φ hφ augCol haug).isZero_stupidTrunc_X (shiftEmb 1) 0
    (fun i hi => by rw [shiftEmb_f] at hi; omega)

/-- **Outer subcomplex inclusion** `σ_{≥1}(augBicplx) ⟶ augBicplx`.  In each
outer degree `n ≥ 1` it is the identity via `stupidTruncXIso`; in outer degree
`0` it is the (unique) map out of the zero object.  The differential square is
the outer analogue of `singleColumnKerIncl`'s `comm'`
(`stupidTruncXIso_hom_d_gen` naturality). -/
noncomputable def outerTrunc1Incl :
    outerTrunc1 D E e φ hφ augCol haug ⟶ augBicplx D E e φ hφ augCol haug where
  f n :=
    if h : 1 ≤ n then
      ((augBicplx D E e φ hφ augCol haug).stupidTruncXIso (shiftEmb 1)
        (i := n - 1) (i' := n) (by rw [shiftEmb_f]; omega)).hom
    else 0
  comm' n n' hnn' := by
    have hn' : n + 1 = n' := hnn'
    by_cases hn : 1 ≤ n
    · rw [dite_eq_left hn, dite_eq_left (show 1 ≤ n' by omega)]
      exact stupidTruncXIso_hom_d_gen (augBicplx D E e φ hφ augCol haug) (shiftEmb 1)
        (i := n - 1) (j := n' - 1) (i' := n) (j' := n')
        (by rw [shiftEmb_f]; omega) (by rw [shiftEmb_f]; omega)
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [dite_eq_right hn, zero_comp,
        (isZero_outerTrunc1_X_zero D E e φ hφ augCol haug).eq_of_src
          ((outerTrunc1 D E e φ hφ augCol haug).d 0 n') 0, zero_comp]

/-- **Outer projection** `augBicplx ⟶ (single 0).obj E`.  The identity
`augBicplx.X 0 = E` at outer degree `0` (via `singleObjXSelf`), zero elsewhere.
The only differential condition of `mkHomToSingle` is into outer degree `0`, of
which there is none in `up ℕ`, so it is vacuous. -/
noncomputable def outerProj :
    augBicplx D E e φ hφ augCol haug ⟶
      (HomologicalComplex.single (CochainComplex C ℕ) (ComplexShape.up ℕ) 0).obj E :=
  HomologicalComplex.mkHomToSingle (𝟙 _)
    (fun i hi => by simp only [ComplexShape.up_Rel] at hi; exact absurd hi (by omega))

/-- `outerTrunc1Incl ≫ outerProj = 0`: at outer degree `0` the inclusion is `0`
(zero object), and at every outer degree `n ≥ 1` the target `(single 0).obj E`
is a zero object. -/
lemma outerTrunc1Incl_comp_outerProj :
    outerTrunc1Incl D E e φ hφ augCol haug ≫ outerProj D E e φ hφ augCol haug = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
  rcases n with _ | n
  · rw [outerTrunc1Incl]
    dsimp only
    rw [dite_eq_right (by omega : ¬ (1 : ℕ) ≤ 0), zero_comp]
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 E (n + 1)
      (by omega)).eq_of_tgt _ _

/-- **Outer truncation-step short exact sequence of bicomplexes**
`0 → σ_{≥1}(augBicplx) → augBicplx → (single 0).obj E → 0`, collapsing the
outer column `0` of `augBicplx` (which is `E`) onto the single complex.
Inclusion `outerTrunc1Incl`, projection `outerProj`. -/
noncomputable def outerTruncBicplxSES :
    ShortComplex (HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :=
  ShortComplex.mk (outerTrunc1Incl D E e φ hφ augCol haug)
    (outerProj D E e φ hφ augCol haug)
    (outerTrunc1Incl_comp_outerProj D E e φ hφ augCol haug)

attribute [implicit_reducible] outerTruncBicplxSES

-- blueprint.tex foundations:acyclic-resolution (bidegree SC of the outer truncation step)
/-- **The outer truncation-step short complex in a single bidegree `(p, q)`**:
`σ_{≥1}(augBicplx)^{p,q} → augBicplx^{p,q} → ((single 0).obj E)^{p,q}`, i.e. the
inner degree-`q` component (in outer degree `p`) of `outerTruncBicplxSES`.  Its
maps are `((outerTrunc1Incl …).f p).f q` and `((outerProj …).f p).f q`;
composition is zero because it already is at the level of bicomplexes
(`outerTrunc1Incl_comp_outerProj`). -/
noncomputable def outerBidegreeSC (p q : ℕ) : ShortComplex C :=
  ShortComplex.mk (((outerTrunc1Incl D E e φ hφ augCol haug).f p).f q)
    (((outerProj D E e φ hφ augCol haug).f p).f q)
    (by
      rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
        outerTrunc1Incl_comp_outerProj, HomologicalComplex.zero_f,
        HomologicalComplex.zero_f])

-- Transparent wrapper (`ShortComplex.mk` of known maps):
-- tagged so consumers are seam-free (verdict file under `dashboard/definitions/`).
attribute [implicit_reducible] outerBidegreeSC

-- blueprint.tex foundations:acyclic-resolution (bidegreewise splitting of the outer truncation SES)
/-- **Bidegreewise splitting of the outer truncation-step SES.**  In each
bidegree `(p, q)` the sequence
`0 → σ_{≥1}(augBicplx)^{p,q} → augBicplx^{p,q} → ((single 0).obj E)^{p,q} → 0`
is split (as a sequence of objects of `C`, with NO chain-map compatibility
required).  Case analysis on the OUTER degree `p`:
  - `p = 0`: `σ_{≥1}(augBicplx)^{0,q}` is a zero object
    (`isZero_outerTrunc1_X_zero`) and the projection `g` is an iso — use
    `ShortComplex.Splitting.ofIsZeroOfIsIso`;
  - `p ≥ 1`: `((single 0).obj E)^{p,q}` is a zero object
    (`isZero_single_obj_X`) and the inclusion `f` (via `stupidTruncXIso`) is an
    iso — use `ShortComplex.Splitting.ofIsIsoOfIsZero`. -/
noncomputable def outerBidegreeSplitting (p q : ℕ) :
    (outerBidegreeSC D E e φ hφ augCol haug p q).Splitting := by
  rcases p with _ | m
  · -- `p = 0`: `X₁` is a zero object and the projection `g` is an iso.
    have hX1 : IsZero ((outerBidegreeSC D E e φ hφ augCol haug 0 q).X₁) :=
      (HomologicalComplex.eval C (ComplexShape.up ℕ) q).map_isZero
        (isZero_outerTrunc1_X_zero D E e φ hφ augCol haug)
    refine ShortComplex.Splitting.ofIsZeroOfIsIso _ hX1 ?_
    have hg : (outerBidegreeSC D E e φ hφ augCol haug 0 q).g
        = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 E).inv.f q := by
      change ((outerProj D E e φ hφ augCol haug).f 0).f q = _
      rw [outerProj, HomologicalComplex.mkHomToSingle_f, Category.id_comp]
    rw [hg]
    infer_instance
  · -- `p = m+1`: `X₃` is a zero object and the inclusion `f` is an iso.
    have hX3 : IsZero ((outerBidegreeSC D E e φ hφ augCol haug (m + 1) q).X₃) :=
      (HomologicalComplex.eval C (ComplexShape.up ℕ) q).map_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 E (m + 1)
          (by omega))
    refine ShortComplex.Splitting.ofIsIsoOfIsZero _ ?_ hX3
    have hf : (outerBidegreeSC D E e φ hφ augCol haug (m + 1) q).f
        = ((augBicplx D E e φ hφ augCol haug).stupidTruncXIso (shiftEmb 1)
            (i := m + 1 - 1) (i' := m + 1) (by rw [shiftEmb_f]; omega)).hom.f q := by
      change ((outerTrunc1Incl D E e φ hφ augCol haug).f (m + 1)).f q = _
      rw [outerTrunc1Incl]
      dsimp only
      rw [dite_eq_left (Nat.le_add_left 1 m)]
    rw [hf]
    infer_instance

/-- Outer bidegree retraction, with the concrete object type fixed (elaborated
once) so that `totalDesc`/`rw` downstream never re-trigger the
`ShortComplex.X₂`-vs-concrete-object transparency landmine.  Stated in terms of
the `outerTruncBicplxSES` short-complex projections (mirrors `bidegR`). -/
noncomputable def outerBidegR (p q : ℕ) :
    (((outerTruncBicplxSES D E e φ hφ augCol haug).X₂).X p).X q ⟶
      (((outerTruncBicplxSES D E e φ hφ augCol haug).X₁).X p).X q :=
  (outerBidegreeSplitting D E e φ hφ augCol haug p q).r

-- Transparent wrapper (a projection relabel of `outerBidegreeSplitting`):
-- tagged so consumers are seam-free (verdict file under `dashboard/definitions/`).
attribute [implicit_reducible] outerBidegR

/-- Outer bidegree section, concrete-typed (see `outerBidegR`). -/
noncomputable def outerBidegS (p q : ℕ) :
    (((outerTruncBicplxSES D E e φ hφ augCol haug).X₃).X p).X q ⟶
      (((outerTruncBicplxSES D E e φ hφ augCol haug).X₂).X p).X q :=
  (outerBidegreeSplitting D E e φ hφ augCol haug p q).s

lemma outerBideg_f_r (p q : ℕ) :
    (((outerTruncBicplxSES D E e φ hφ augCol haug).f).f p).f q
        ≫ outerBidegR D E e φ hφ augCol haug p q = 𝟙 _ :=
  (outerBidegreeSplitting D E e φ hφ augCol haug p q).f_r

lemma outerBideg_s_g (p q : ℕ) :
    outerBidegS D E e φ hφ augCol haug p q
        ≫ (((outerTruncBicplxSES D E e φ hφ augCol haug).g).f p).f q = 𝟙 _ :=
  (outerBidegreeSplitting D E e φ hφ augCol haug p q).s_g

lemma outerBideg_id (p q : ℕ) :
    outerBidegR D E e φ hφ augCol haug p q
        ≫ (((outerTruncBicplxSES D E e φ hφ augCol haug).f).f p).f q
      + (((outerTruncBicplxSES D E e φ hφ augCol haug).g).f p).f q
        ≫ outerBidegS D E e φ hφ augCol haug p q = 𝟙 _ :=
  (outerBidegreeSplitting D E e φ hφ augCol haug p q).id

-- blueprint.tex foundations:acyclic-resolution (outer truncation-step total SES)
/-- **Outer truncation-step short exact sequence of total complexes** in
`CochainComplex C ℕ`, obtained by applying the additive total-complex functor to
the outer split bicomplex SES `outerTruncBicplxSES` (mirror of
`truncStepTotalSES`).  Its objects are `(outerTrunc1).total`,
`(augBicplx).total`, `((single 0).obj E).total` and its maps are
`total.map outerTrunc1Incl` and `total.map outerProj`. -/
noncomputable def outerTruncStepTotalSES :
    ShortComplex (CochainComplex C ℕ) :=
  (outerTruncBicplxSES D E e φ hφ augCol haug).map
    (HomologicalComplex₂.totalFunctor C (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ))

attribute [implicit_reducible] outerTruncStepTotalSES

-- blueprint.tex foundations:acyclic-resolution
-- (outer truncation-step total SES in a fixed total degree)
/-- **The outer truncation-step total SES evaluated in total degree `n`.**  Same
maps as `(outerTruncStepTotalSES …).map (eval n)`, but stated with the objects
written syntactically as `(·).total.X n`, so that `ιTotal`/`totalDesc`/
`ιTotal_map` apply without hitting the total-complex transparency landmine.  It
is definitionally equal to that evaluated short complex. -/
@[reducible]
noncomputable def outerTotalStepSC (n : ℕ) : ShortComplex C :=
  ShortComplex.mk
    ((HomologicalComplex₂.total.map (outerTruncBicplxSES D E e φ hφ augCol haug).f
      (ComplexShape.up ℕ)).f n)
    ((HomologicalComplex₂.total.map (outerTruncBicplxSES D E e φ hφ augCol haug).g
      (ComplexShape.up ℕ)).f n)
    ((outerTruncStepTotalSES D E e φ hφ augCol haug).map
      (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).zero

-- blueprint.tex foundations:acyclic-resolution
-- (outer truncation-step total SES splits in each total degree)
/-- **Per-total-degree splitting of the outer truncation-step total SES.**  In
total degree `n` the three total objects are the coproducts `⨁_{p+q=n} (·)^{p,q}`,
and `total.map` acts summandwise (`ιTotal_map`).  So the bidegreewise splittings
(`outerBidegreeSplitting`) assemble, via `totalDesc`, into a splitting of the
total-degree-`n` short complex (mirror of `totalStepSC_splitting`). -/
noncomputable def outerTotalStepSC_splitting (n : ℕ) :
    (outerTotalStepSC D E e φ hφ augCol haug n).Splitting where
  r := (outerTruncBicplxSES D E e φ hφ augCol haug).X₂.totalDesc
    (fun p q h => outerBidegR D E e φ hφ augCol haug p q ≫
      (outerTruncBicplxSES D E e φ hφ augCol haug).X₁.ιTotal (ComplexShape.up ℕ) p q n h)
  s := (outerTruncBicplxSES D E e φ hφ augCol haug).X₃.totalDesc
    (fun p q h => outerBidegS D E e φ hφ augCol haug p q ≫
      (outerTruncBicplxSES D E e φ hφ augCol haug).X₂.ιTotal (ComplexShape.up ℕ) p q n h)
  f_r := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    rw [comp_id, ← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc,
      HomologicalComplex₂.ι_totalDesc, ← Category.assoc, outerBideg_f_r, Category.id_comp]
  s_g := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    rw [comp_id, ← Category.assoc, HomologicalComplex₂.ι_totalDesc, Category.assoc,
      HomologicalComplex₂.ιTotal_map, ← Category.assoc, outerBideg_s_g, Category.id_comp]
  id := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    rw [comp_id, Preadditive.comp_add,
      HomologicalComplex₂.ι_totalDesc_assoc, Category.assoc, HomologicalComplex₂.ιTotal_map,
      ← Category.assoc ((outerTruncBicplxSES D E e φ hφ augCol haug).X₂.ιTotal
        (ComplexShape.up ℕ) p q n h),
      HomologicalComplex₂.ιTotal_map, Category.assoc, HomologicalComplex₂.ι_totalDesc,
      ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, outerBideg_id,
      Category.id_comp]

-- Transparent wrapper (a structure literal of `totalDesc`s of known maps):
-- tagged so consumers are seam-free (verdict file under `dashboard/definitions/`).
attribute [implicit_reducible] outerTotalStepSC_splitting

-- blueprint.tex foundations:acyclic-resolution
-- (outer truncation-step SES of total complexes is short exact)
/-- **The outer truncation-step total SES is short exact.**  It is short exact in
every total degree `n` (`outerTotalStepSC_splitting`, whose `.shortExact` gives
the degreewise short-exactness; `outerTotalStepSC … n` is definitionally the
evaluation of `outerTruncStepTotalSES` at `n`), hence short exact by
`HomologicalComplex.shortExact_of_degreewise_shortExact` (mirror of
`truncStepTotalSES_shortExact`). -/
theorem outerTruncStepTotalSES_shortExact :
    (outerTruncStepTotalSES D E e φ hφ augCol haug).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n => (outerTotalStepSC_splitting D E e φ hφ augCol haug n).shortExact)

-- blueprint.tex foundations:acyclic-resolution
-- (single outer column bicomplex `(single 0).obj E`, named so dot notation resolves to
-- `HomologicalComplex₂.*`; definitionally `(single 0).obj E`)
/-- The bicomplex concentrated in OUTER degree `0` with inner complex `E`,
i.e. `(single 0).obj E`.  Named as a `def` returning `HomologicalComplex₂` so
that `.total`/`.totalDesc`/`.ιTotal`/`.d₁`/`.d₂` dot notation resolves. -/
noncomputable def singleOuter :
    HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  (HomologicalComplex.single (CochainComplex C ℕ) (ComplexShape.up ℕ) 0).obj E

attribute [implicit_reducible] singleOuter

-- blueprint.tex foundations:acyclic-resolution
-- (right-term identification of the outer truncation SES: single outer column = E, no shift)
/-- **Degreewise comparison `(singleOuter E).total (up ℕ) ⟶ E`.**  The
bicomplex `singleOuter E = (single 0).obj E` is concentrated in OUTER degree `0`
with inner complex `E`, so in total degree `n` the unique nonzero summand is the
bidegree `(0, n)`, giving `E.X n` directly (NO shift, unlike the inner-direction
`singleColumnTotalHom`).  The map picks out the `p = 0` summand via the
`HomologicalComplex.singleObjXSelf` identification `((single 0).obj E).X 0 ≅ E`,
and is zero on every other (necessarily zero) summand. -/
noncomputable def singleOuterTotalHom :
    (singleOuter E).total (ComplexShape.up ℕ) ⟶ E where
  f n :=
    (singleOuter E).totalDesc
      (fun i₁ i₂ hi =>
        if h : i₁ = 0 then
          ((singleOuter E).XIsoOfEq h).hom.f i₂ ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 E).hom.f i₂ ≫
              (E.XIsoOfEq (show i₂ = n by have h2 : i₁ + i₂ = n := hi; omega)).hom
        else 0)
  comm' := by
    intro n n' hnn'
    apply HomologicalComplex₂.total.hom_ext
    intro i₁ i₂ hi
    by_cases h : i₁ = 0
    · -- surviving summand `i₁ = 0`
      subst h
      have hi' : i₂ = n := by have h2 : (0 : ℕ) + i₂ = n := hi; omega
      subst hi'
      have hn' : i₂ + 1 = n' := hnn'
      -- `D₁` vanishes: its target outer degree `1` is a zero object
      have hd₁ : (singleOuter E).d₁ (ComplexShape.up ℕ) 0 i₂ n' = 0 := by
        rw [(singleOuter E).d₁_eq (ComplexShape.up ℕ) (ComplexShape.up_mk 0 1 rfl) i₂ n'
            (show (0 + 1) + i₂ = n' by omega)]
        rw [((HomologicalComplex.eval C (ComplexShape.up ℕ) i₂).map_isZero
              (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 E 1
                (by omega))).eq_of_tgt (((singleOuter E).d 0 1).f i₂) 0]
        rw [zero_comp, smul_zero]
      -- `D₂` is the inner differential (`ε₂ = 1` since the outer degree is `0`)
      have hd₂ : (singleOuter E).d₂ (ComplexShape.up ℕ) 0 i₂ n' =
          ((singleOuter E).X 0).d i₂ (i₂ + 1) ≫
            (singleOuter E).ιTotal (ComplexShape.up ℕ) 0 (i₂ + 1) n'
              (show 0 + (i₂ + 1) = n' by omega) := by
        rw [(singleOuter E).d₂_eq (ComplexShape.up ℕ) 0 (ComplexShape.up_mk i₂ (i₂ + 1) rfl) n'
            (show 0 + (i₂ + 1) = n' by omega)]
        simp [ComplexShape.ε₂]
      have hιd : (singleOuter E).ιTotal (ComplexShape.up ℕ) 0 i₂ i₂ hi ≫
            ((singleOuter E).total (ComplexShape.up ℕ)).d i₂ n' =
          (singleOuter E).d₁ (ComplexShape.up ℕ) 0 i₂ n' +
          (singleOuter E).d₂ (ComplexShape.up ℕ) 0 i₂ n' := by
        dsimp only [HomologicalComplex₂.total]
        rw [Preadditive.comp_add]
        rw [HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
      rw [HomologicalComplex₂.ι_totalDesc_assoc]
      conv_rhs => rw [← assoc, hιd, hd₁, zero_add, hd₂, assoc,
        HomologicalComplex₂.ι_totalDesc]
      subst hn'
      simp only [singleOuter, dite_eq_left, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
        HomologicalComplex.id_f, id_comp, comp_id]
      -- naturality of `singleObjXSelf.hom`
      exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 E).hom.comm i₂ (i₂ + 1)
    · -- vanishing summand: source object is zero
      exact ((HomologicalComplex.eval C (ComplexShape.up ℕ) i₂).map_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 E i₁ h)).eq_of_src _ _

attribute [implicit_reducible] singleOuterTotalHom

lemma isIso_singleOuterTotalHom_f (n : ℕ) :
    IsIso ((singleOuterTotalHom E).f n) := by
  refine ⟨(HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 E).inv.f n ≫
      (singleOuter E).ιTotal (ComplexShape.up ℕ) 0 n n (by simp), ?_, ?_⟩
  · -- `hom.f ≫ inv = 𝟙` on the total complex
    apply HomologicalComplex₂.total.hom_ext
    intro i₁ i₂ hi
    by_cases h : i₁ = 0
    · subst h
      have hi' : i₂ = n := by have h2 : (0 : ℕ) + i₂ = n := hi; omega
      subst hi'
      simp only [singleOuterTotalHom, singleOuter, HomologicalComplex₂.ι_totalDesc_assoc,
        dite_eq_left,
        HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, comp_id, assoc]
      rw [← assoc ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 E).hom.f i₂)]
      rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f]
      simp only [id_comp]
    · exact ((HomologicalComplex.eval C (ComplexShape.up ℕ) i₂).map_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 E i₁ h)).eq_of_src _ _
  · -- `inv ≫ hom.f = 𝟙` on `E`
    simp only [singleOuterTotalHom, singleOuter, assoc, HomologicalComplex₂.ι_totalDesc,
      dite_eq_left,
      HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, HomologicalComplex.id_f, id_comp, comp_id]
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]

-- blueprint.tex foundations:acyclic-resolution
-- (right-term identification: single-outer-column total complex ≅ E)
/-- **Right-term identification `((single 0).obj E).total (up ℕ) ≅ E`.**  The
quotient term of `outerTruncStepTotalSES`.  Since the bicomplex `singleOuter E`
is concentrated in OUTER degree `0`, its total complex collapses to `E` with NO
shift.  Consumed downstream by `…-3-2`/`…-3-3`. -/
noncomputable def singleOuterTotalIso :
    (singleOuter E).total (ComplexShape.up ℕ) ≅ E :=
  haveI : ∀ n, IsIso ((singleOuterTotalHom E).f n) := isIso_singleOuterTotalHom_f E
  HomologicalComplex.Hom.isoOfComponents
    (fun n => asIso ((singleOuterTotalHom E).f n))
    (fun i j _ => (singleOuterTotalHom E).comm i j)

-- Transparent wrapper (an iso relabel (`isoOfComponents`)):
-- tagged so consumers are seam-free (verdict file under `dashboard/definitions/`).
attribute [implicit_reducible] singleOuterTotalIso

-- blueprint.tex foundations:acyclic-resolution
-- (left/sub term: outerTrunc1.total ≅ D.total shifted p↦p+1)
/- **Left-term identification of the outer truncation-step total SES.**
The total complex of the outer stupid truncation `σ_{≥1}(augBicplx) = outerTrunc1`
is the degree-`1` shift of `D.total (up ℕ)`, i.e. `D.total (up ℕ)` extended along
`shiftEmb 1` (`p ↦ p + 1`).

This realises the parent's phrasing "up to the standard `p ↦ p+1` outer
reindexing/shift" through Mathlib's `HomologicalComplex.extend` along the shift
embedding `shiftEmb 1`, exactly as `singleColumnTotalIso` (line ~826) uses
`extend`/`shiftEmb` for the inner direction.

Mathematically: for outer degree `p ≥ 1` the column `outerTrunc1.X p` is
(via the outer `stupidTruncXIso` along `shiftEmb 1`) the `augBicplx`-column
`augBicplx.X p = D.X (p-1)`, so the surviving bidegree `(p, q)` of
`outerTrunc1` (total degree `n = p + q`) matches the bidegree `(p-1, q)` of `D`
(total degree `n - 1`).  Summing over inner degrees, total degree `n` of
`outerTrunc1.total` matches total degree `n - 1` of `D.total`, which is exactly
`((D.total).extend (shiftEmb 1)).X n`.  The outer differential `D₁` transports
via the outer `stupidTruncXIso` naturality (`stupidTruncXIso_hom_d_gen`); the
inner differential `D₂` (which, unlike the single-column case, does NOT vanish)
transports because `stupidTrunc` keeps the full inner complex in each surviving
outer degree.

The construction of the degreewise comparison map, its componentwise
invertibility, and the differential/sign compatibility are deferred to the
follow-up proof child.  This iso is the second of the two outer-term
identifications requested by the parent and is consumed downstream by …-3-2/…-3-3. -/
/-- **Degreewise comparison map** `outerTrunc1.total ⟶ (D.total).extend (shiftEmb 1)`.

In total degree `n`, the summand `(i₁, i₂)` (with `i₁ + i₂ = n`) is sent, when
`i₁ ≥ 1`, by the outer `stupidTruncXIso` of `augBicplx` along `shiftEmb 1`
(evaluated in inner degree `i₂`), identifying `(outerTrunc1.X i₁).X i₂` with
`(augBicplx.X i₁).X i₂ = (D.X (i₁-1)).X i₂`, then `D.ιTotal` into `(D.total).X (n-1)`,
then `extendXIso.inv`.  On the `i₁ = 0` summand it is `0` (the source is a zero
object, `isZero_outerTrunc1_X_zero`).

Unlike the inner-direction single-column case, the inner differential `D₂` does
NOT vanish here, and the source/target `ε₂` signs `(-1)^{i₁}` vs `(-1)^{i₁-1}`
differ by `-1`.  A chain map therefore requires the Koszul sign twist
`(-1)^{i₂}` on each summand (which is compatible with the outer differential
`D₁`, whose sign `ε₁ = 1` is unaffected). -/
noncomputable def outerTrunc1TotalHom :
    (outerTrunc1 D E e φ hφ augCol haug).total (ComplexShape.up ℕ) ⟶
      (D.total (ComplexShape.up ℕ)).extend (shiftEmb 1) where
  f n := (outerTrunc1 D E e φ hφ augCol haug).totalDesc (fun i₁ i₂ hi =>
    if h1 : 1 ≤ i₁ then
      (ComplexShape.up ℕ).ε i₂ • (
        ((augBicplx D E e φ hφ augCol haug).stupidTruncXIso (shiftEmb 1)
            (i := i₁ - 1) (i' := i₁) (by rw [shiftEmb_f]; omega)).hom.f i₂ ≫
          eqToHom (by
            obtain ⟨m, rfl⟩ : ∃ m, i₁ = m + 1 := ⟨i₁ - 1, by omega⟩
            rfl) ≫
          D.ιTotal (ComplexShape.up ℕ) (i₁ - 1) i₂ (n - 1)
            (by have hi' : i₁ + i₂ = n := hi; change (i₁ - 1) + i₂ = n - 1; omega) ≫
          ((D.total (ComplexShape.up ℕ)).extendXIso (shiftEmb 1)
            (i := n - 1) (i' := n)
            (by have hi' : i₁ + i₂ = n := hi; rw [shiftEmb_f]; omega)).inv)
    else 0)
  comm' n n' hnn' := by
    apply HomologicalComplex₂.total.hom_ext
    intro i₁ i₂ hi
    by_cases h1 : 1 ≤ i₁
    · -- surviving summand `i₁ = m + 1 ≥ 1`; BOTH outer (`D₁`) and inner (`D₂`)
      -- differentials survive (unlike the single-column case).
      obtain ⟨m, rfl⟩ : ∃ m, i₁ = m + 1 := ⟨i₁ - 1, by omega⟩
      have hi' : (m + 1) + i₂ = n := hi
      subst hnn'
      have relmD : (ComplexShape.up ℕ).Rel m (m + 1) := ComplexShape.up_mk _ _ rfl
      have relm : (ComplexShape.up ℕ).Rel (m + 1) (m + 2) := ComplexShape.up_mk _ _ rfl
      have reli : (ComplexShape.up ℕ).Rel i₂ (i₂ + 1) := ComplexShape.up_mk _ _ rfl
      have hfi : (shiftEmb 1).f (n - 1) = n := by rw [shiftEmb_f]; omega
      have hfj : (shiftEmb 1).f n = n + 1 := by rw [shiftEmb_f]
      -- === reduce the LHS: `ιTotal ≫ f n ≫ (extend d)` ===
      rw [← assoc ((outerTrunc1 D E e φ hφ augCol haug).ιTotal (ComplexShape.up ℕ)
          (m + 1) i₂ n hi), HomologicalComplex₂.ι_totalDesc,
        dite_eq_left (show 1 ≤ m + 1 by omega),
        (D.total (ComplexShape.up ℕ)).extend_d_eq (shiftEmb 1) hfi hfj]
      simp only [Linear.units_smul_comp, assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (D.ιTotal (ComplexShape.up ℕ) (m + 1 - 1) i₂ (n - 1)
            (by change (m + 1 - 1) + i₂ = n - 1; omega))
          ((D.total (ComplexShape.up ℕ)).d (n - 1) n),
        ιTotal_comp_total_d D (show (m + 1 - 1) + i₂ = n - 1 by omega) n,
        D.d₁_eq (ComplexShape.up ℕ)
          (show (ComplexShape.up ℕ).Rel (m + 1 - 1) (m + 1) from ComplexShape.up_mk _ _ rfl)
          i₂ n (show (m + 1) + i₂ = n by omega),
        D.d₂_eq (ComplexShape.up ℕ) (m + 1 - 1) reli n
          (show (m + 1 - 1) + (i₂ + 1) = n by omega)]
      -- === reduce the RHS: `ιTotal ≫ (S.total d) ≫ f (n+1)` ===
      rw [← assoc ((outerTrunc1 D E e φ hφ augCol haug).ιTotal (ComplexShape.up ℕ)
          (m + 1) i₂ n hi),
        ιTotal_comp_total_d (outerTrunc1 D E e φ hφ augCol haug) hi (n + 1),
        (outerTrunc1 D E e φ hφ augCol haug).d₁_eq (ComplexShape.up ℕ) relm i₂ (n + 1)
          (show (m + 2) + i₂ = n + 1 by omega),
        (outerTrunc1 D E e φ hφ augCol haug).d₂_eq (ComplexShape.up ℕ) (m + 1) reli (n + 1)
          (show (m + 1) + (i₂ + 1) = n + 1 by omega)]
      -- distribute sums/scalars, and unfold `f (n+1)` on the two target summands
      simp only [Nat.add_sub_cancel, Preadditive.comp_add, Preadditive.add_comp,
        Linear.comp_units_smul, Linear.units_smul_comp, smul_add, assoc,
        HomologicalComplex₂.ι_totalDesc, dite_eq_left (show 1 ≤ m + 2 by omega),
        dite_eq_left (show 1 ≤ m + 1 by omega), smul_smul]
      -- `ε₁ = 1` on both outer differentials; `ε₂ = ε (outer degree)` on inner ones
      have hε1 : (ComplexShape.up ℕ).ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          (m, i₂) = 1 := by simp [ComplexShape.ε₁]
      have hε1' : (ComplexShape.up ℕ).ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          (m + 1, i₂) = 1 := by simp [ComplexShape.ε₁]
      have hε2 : (ComplexShape.up ℕ).ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          (m, i₂) = (ComplexShape.up ℕ).ε m := rfl
      have hε2' : (ComplexShape.up ℕ).ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          (m + 1, i₂) = (ComplexShape.up ℕ).ε (m + 1) := rfl
      -- sign identity for the inner (`D₂`) terms: ε(i₂) * ε(m) = ε(m+1) * ε(i₂+1)
      have hsign : (ComplexShape.up ℕ).ε i₂ * (ComplexShape.up ℕ).ε m =
          (ComplexShape.up ℕ).ε (m + 1) * (ComplexShape.up ℕ).ε (i₂ + 1) := by
        rw [(ComplexShape.up ℕ).ε_succ relmD, (ComplexShape.up ℕ).ε_succ reli,
          neg_mul_neg, mul_comm]
      rw [hε1, hε1', hε2, hε2']
      simp only [mul_one, one_mul]
      rw [hsign]
      refine congr_arg₂ (· + ·) ?_ ?_
      · -- OUTER (`D₁`) summand: outer `stupidTruncXIso` naturality
        congr 1
        have hAd : (augBicplx D E e φ hφ augCol haug).d (m + 1) (m + 2) = D.d (m + 1 - 1) (m + 1) :=
          augBicplx_d_succ D E e φ hφ augCol haug (m + 1)
        have hf := congrArg (fun g => HomologicalComplex.Hom.f g i₂)
          (stupidTruncXIso_hom_d_gen (augBicplx D E e φ hφ augCol haug) (shiftEmb 1)
            (i := m + 1 - 1) (j := m + 2 - 1) (i' := m + 1) (j' := m + 2)
            (by rw [shiftEmb_f]; omega) (by rw [shiftEmb_f]; omega))
        simp only [HomologicalComplex.comp_f, hAd] at hf
        simp only [eqToHom_refl, id_comp]
        rw [← assoc, hf, assoc]
        rfl
      · -- INNER (`D₂`) summand: `stupidTruncXIso.hom` is a chain map
        congr 1
        have hc : (stupidTruncXIso (augBicplx D E e φ hφ augCol haug) (shiftEmb 1)
              (i := m + 1 - 1) (i' := m + 1)
              (show (shiftEmb 1).f (m + 1 - 1) = m + 1 by rw [shiftEmb_f]; omega)).hom.f i₂ ≫
            (D.X (m + 1 - 1)).d i₂ (i₂ + 1)
            = ((outerTrunc1 D E e φ hφ augCol haug).X (m + 1)).d i₂ (i₂ + 1) ≫
              (stupidTruncXIso (augBicplx D E e φ hφ augCol haug) (shiftEmb 1)
                (i := m + 1 - 1) (i' := m + 1)
                (show (shiftEmb 1).f (m + 1 - 1) = m + 1 by rw [shiftEmb_f]; omega)).hom.f
                  (i₂ + 1) :=
          (stupidTruncXIso (augBicplx D E e φ hφ augCol haug) (shiftEmb 1)
            (i := m + 1 - 1) (i' := m + 1)
            (show (shiftEmb 1).f (m + 1 - 1) = m + 1 by rw [shiftEmb_f]; omega)).hom.comm
              i₂ (i₂ + 1)
        simp only [eqToHom_refl, id_comp]
        rw [← assoc, hc, assoc]
        rfl
    · have h0 : i₁ = 0 := by omega
      subst h0
      exact ((HomologicalComplex.eval C (ComplexShape.up ℕ) i₂).map_isZero
        (isZero_outerTrunc1_X_zero D E e φ hφ augCol haug)).eq_of_src _ _

attribute [implicit_reducible] outerTrunc1TotalHom

/-- Each component `(outerTrunc1TotalHom …).f n` is an isomorphism (mirror of
`isIso_singleColumnTotalHom_f`, outer direction): for `n ≥ 1` the surviving
summand `(n - i₂ … )` provides the inverse; for `n = 0` both objects are zero. -/
lemma isIso_outerTrunc1TotalHom_f (n : ℕ) :
    IsIso ((outerTrunc1TotalHom D E e φ hφ augCol haug).f n) := by
  by_cases hn : 1 ≤ n
  · -- `n ≥ 1`: many summands survive; build the block-diagonal inverse.
    refine ⟨((D.total (ComplexShape.up ℕ)).extendXIso (shiftEmb 1)
          (i := n - 1) (i' := n) (by rw [shiftEmb_f]; omega)).hom ≫
        D.totalDesc (fun j₁ i₂ hj =>
          (ComplexShape.up ℕ).ε i₂ • (
            eqToHom (show (D.X j₁).X i₂
                = ((augBicplx D E e φ hφ augCol haug).X (j₁ + 1)).X i₂ from rfl) ≫
            ((augBicplx D E e φ hφ augCol haug).stupidTruncXIso (shiftEmb 1)
                (i := j₁) (i' := j₁ + 1) (by rw [shiftEmb_f])).inv.f i₂ ≫
            (outerTrunc1 D E e φ hφ augCol haug).ιTotal (ComplexShape.up ℕ)
              (j₁ + 1) i₂ n
                (by have hj' : j₁ + i₂ = n - 1 := hj; change (j₁ + 1) + i₂ = n; omega))),
        ?_, ?_⟩
    · -- `F.f n ≫ inv = 𝟙`
      apply HomologicalComplex₂.total.hom_ext
      intro i₁ i₂ hi
      rw [comp_id]
      by_cases h1 : 1 ≤ i₁
      · obtain ⟨k, rfl⟩ : ∃ k, i₁ = k + 1 := ⟨i₁ - 1, by omega⟩
        simp only [outerTrunc1TotalHom]
        rw [HomologicalComplex₂.ι_totalDesc_assoc, dite_eq_left h1]
        simp only [Linear.units_smul_comp, assoc,
          Iso.inv_hom_id_assoc, HomologicalComplex₂.ι_totalDesc,
          Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul]
        simp only [eqToHom_refl, id_comp]
        rw [← assoc, ← HomologicalComplex.comp_f, Iso.hom_inv_id,
          HomologicalComplex.id_f]
        exact Category.id_comp _
      · have h0 : i₁ = 0 := by omega
        subst h0
        exact ((HomologicalComplex.eval C (ComplexShape.up ℕ) i₂).map_isZero
          (isZero_outerTrunc1_X_zero D E e φ hφ augCol haug)).eq_of_src _ _
    · -- `inv ≫ F.f n = 𝟙`
      have hcomp : D.totalDesc (fun j₁ i₂ hj =>
          (ComplexShape.up ℕ).ε i₂ • (
            eqToHom (show (D.X j₁).X i₂
                = ((augBicplx D E e φ hφ augCol haug).X (j₁ + 1)).X i₂ from rfl) ≫
            ((augBicplx D E e φ hφ augCol haug).stupidTruncXIso (shiftEmb 1)
                (i := j₁) (i' := j₁ + 1) (by rw [shiftEmb_f])).inv.f i₂ ≫
            (outerTrunc1 D E e φ hφ augCol haug).ιTotal (ComplexShape.up ℕ)
              (j₁ + 1) i₂ n
                (by have hj' : j₁ + i₂ = n - 1 := hj; change (j₁ + 1) + i₂ = n; omega)))
            ≫ (outerTrunc1TotalHom D E e φ hφ augCol haug).f n
          = ((D.total (ComplexShape.up ℕ)).extendXIso (shiftEmb 1)
              (i := n - 1) (i' := n) (by rw [shiftEmb_f]; omega)).inv := by
        apply HomologicalComplex₂.total.hom_ext
        intro j₁ i₂ hj
        have hj' : j₁ + i₂ = n - 1 := hj
        have hjn : (j₁ + 1) + i₂ = n := by omega
        rw [HomologicalComplex₂.ι_totalDesc_assoc]
        simp only [outerTrunc1TotalHom, Linear.units_smul_comp, assoc]
        rw [HomologicalComplex₂.ι_totalDesc, dite_eq_left (show 1 ≤ j₁ + 1 by omega)]
        simp only [Linear.comp_units_smul, smul_smul,
          Int.units_mul_self, one_smul, eqToHom_refl, id_comp]
        rw [← assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
          HomologicalComplex.id_f]
        exact Category.id_comp _
      rw [assoc, hcomp, Iso.hom_inv_id]
  · -- `n = 0`: both objects are zero.
    have hn0 : n = 0 := by omega
    subst hn0
    have hz1 : IsZero (((outerTrunc1 D E e φ hφ augCol haug).total
        (ComplexShape.up ℕ)).X 0) := by
      rw [IsZero.iff_id_eq_zero]
      apply HomologicalComplex₂.total.hom_ext
      intro i₁ i₂ hi
      have h0 : i₁ = 0 := by have : i₁ + i₂ = 0 := hi; omega
      subst h0
      rw [comp_id, comp_zero]
      exact ((HomologicalComplex.eval C (ComplexShape.up ℕ) i₂).map_isZero
        (isZero_outerTrunc1_X_zero D E e φ hφ augCol haug)).eq_of_src _ _
    have hz2 : IsZero (((D.total (ComplexShape.up ℕ)).extend (shiftEmb 1)).X 0) :=
      (D.total (ComplexShape.up ℕ)).isZero_extend_X (shiftEmb 1) 0
        (fun i hi => by rw [shiftEmb_f] at hi; omega)
    exact ⟨0, hz1.eq_of_src _ _, hz2.eq_of_src _ _⟩

noncomputable def outerTrunc1TotalIso :
    (outerTrunc1 D E e φ hφ augCol haug).total (ComplexShape.up ℕ) ≅
      (D.total (ComplexShape.up ℕ)).extend (shiftEmb 1) :=
  haveI : ∀ n, IsIso ((outerTrunc1TotalHom D E e φ hφ augCol haug).f n) :=
    fun n => isIso_outerTrunc1TotalHom_f D E e φ hφ augCol haug n
  HomologicalComplex.Hom.isoOfComponents
    (fun n => asIso ((outerTrunc1TotalHom D E e φ hφ augCol haug).f n))
    (fun i j _ => (outerTrunc1TotalHom D E e φ hφ augCol haug).comm i j)

-- Transparent wrapper (an iso relabel (`isoOfComponents`)):
-- tagged so consumers are seam-free (verdict file under `dashboard/definitions/`).
attribute [implicit_reducible] outerTrunc1TotalIso

-- blueprint.tex foundations:acyclic-resolution
-- (outer SES connecting homology map = homologyMap φ, up to the two outer-term isos)
set_option backward.isDefEq.respectTransparency false in
/-- **Identification of the outer SES connecting homology map with `homologyMap φ`.**

The outer stupid-truncation short exact sequence of total complexes
`0 ⟶ outerTrunc1.total ⟶ augBicplx.total ⟶ (singleOuter E).total ⟶ 0`
(`outerTruncStepTotalSES`, short exact by `outerTruncStepTotalSES_shortExact`)
has a long exact homology sequence whose connecting map in cochain (`up ℕ`)
indexing is `δ n (n+1)`:
`(singleOuter E).total.homology n ⟶ outerTrunc1.total.homology (n+1)`.

Transport its source through the right-term identification
`singleOuterTotalIso : (singleOuter E).total ≅ E` (no shift) and its target
through the left-term identification `outerTrunc1TotalIso : outerTrunc1.total ≅
(D.total).extend (shiftEmb 1)` followed by the standard `extend` homology shift
`extendHomologyIso` (`((D.total).extend (shiftEmb 1)).homology (n+1) ≅
(D.total).homology n`, since `(shiftEmb 1).f n = n + 1`).  The resulting
composite `E.homology n ⟶ (D.total).homology n` is exactly `homologyMap φ n`.

The edge relation `hφ` (`φ.f q = e q ≫ ιTotal 0 q q`) is what makes the
connecting map coincide with `φ`: the connecting map lifts a cycle in `E`
through the surjection `outerProj`, applies the `augBicplx.total` differential,
and reads off the row-`0` component `e q`, i.e. `φ`.

Proof deferred: it is the outer analogue of the inner-direction δ bookkeeping
around `truncStepTotalSES`; the glue uses `ShortExact.δ_eq` with the explicit
cocycle lift given by `outerBidegS`/`outerBidegR` from `outerTotalStepSC`.
The Koszul twist `(ComplexShape.up ℕ).ε i₂` carried by `outerTrunc1TotalHom`
(forced by its chain-map condition) surfaces here as the per-degree sign
`(ComplexShape.up ℕ).ε n = (-1)^n` on the right-hand side: the connecting map is
identified with `ε n • homologyMap φ n`, not `homologyMap φ n` on the nose.
This sign is intrinsic (it cannot be absorbed into either outer-term iso without
breaking their chain-map conditions) and is harmless downstream, where only the
invertibility of the connecting map is used (`quasiIso_of_total_augBicplx_acyclic`
multiplies back by `ε n`, a unit).  Feeds `…-3-3`. -/
theorem outerTruncStepTotalSES_δ_eq_homologyMap_φ (n : ℕ) :
    HomologicalComplex.homologyMap (singleOuterTotalIso E).inv n ≫
      (outerTruncStepTotalSES_shortExact D E e φ hφ augCol haug).δ n (n + 1)
        (ComplexShape.up_mk n (n + 1) rfl) ≫
      HomologicalComplex.homologyMap
        (outerTrunc1TotalIso D E e φ hφ augCol haug).hom (n + 1) ≫
      ((D.total (ComplexShape.up ℕ)).extendHomologyIso (shiftEmb 1)
        (show (shiftEmb 1).f n = n + 1 from by simp)).hom
      = (ComplexShape.up ℕ).ε n • HomologicalComplex.homologyMap φ n := by
  -- Abbreviations.
  set S := outerTruncStepTotalSES D E e φ hφ augCol haug with hSdef
  have hS : S.ShortExact := outerTruncStepTotalSES_shortExact D E e φ hφ augCol haug
  set spl := outerTotalStepSC_splitting D E e φ hφ augCol haug with hspl
  have rel : (ComplexShape.up ℕ).Rel n (n + 1) := ComplexShape.up_mk n (n + 1) rfl
  have rel' : (ComplexShape.up ℕ).Rel (n + 1) (n + 2) := ComplexShape.up_mk _ _ rfl
  have hk : (ComplexShape.up ℕ).next (n + 1) = n + 2 := (ComplexShape.up ℕ).next_eq' rel'
  -- Definitional identifications of the short-complex maps in each total degree.
  have hgf : ∀ m, (outerTotalStepSC D E e φ hφ augCol haug m).g = S.g.f m := fun _ => rfl
  have hff : ∀ m, (outerTotalStepSC D E e φ hφ augCol haug m).f = S.f.f m := fun _ => rfl
  -- The concrete cocycle `x₃` lifting a cycle of `E` into `S.X₃ = (singleOuter E).total`.
  set x3 : E.cycles n ⟶ S.X₃.X n :=
    HomologicalComplex.cyclesMap (singleOuterTotalIso E).inv n ≫ S.X₃.iCycles n with hx3e
  have hx3 : x3 ≫ S.X₃.d n (n + 1) = 0 := by
    rw [hx3e, Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
  -- Lift through the split surjection `g`.
  set x2 : E.cycles n ⟶ S.X₂.X n := x3 ≫ (spl n).s with hx2e
  have hx2 : x2 ≫ S.g.f n = x3 := by
    rw [hx2e, Category.assoc, ← hgf n, (spl n).s_g]
    exact Category.comp_id x3
  -- Lift `x₂ ≫ d` back through the split injection `f` (kept in `outerTotalStepSC` forms).
  set y : E.cycles n ⟶ (outerTotalStepSC D E e φ hφ augCol haug (n + 1)).X₂ :=
    x2 ≫ S.X₂.d n (n + 1) with hye
  set x1 : E.cycles n ⟶ S.X₁.X (n + 1) := y ≫ (spl (n + 1)).r with hx1e
  -- `y ≫ g = 0`, via the chain-map square of `g` and `hx₃`.
  have hyg : y ≫ (outerTotalStepSC D E e φ hφ augCol haug (n + 1)).g = 0 := by
    rw [hye, hgf (n + 1), Category.assoc, ← S.g.comm n (n + 1), ← Category.assoc, hx2, hx3]
  -- `r ≫ f = 𝟙 - g ≫ s` from the splitting identity.
  have hrf : (spl (n + 1)).r ≫ (outerTotalStepSC D E e φ hφ augCol haug (n + 1)).f
      = 𝟙 _ - (outerTotalStepSC D E e φ hφ augCol haug (n + 1)).g ≫ (spl (n + 1)).s := by
    rw [eq_sub_iff_add_eq]; exact (spl (n + 1)).id
  have hx1 : x1 ≫ S.f.f (n + 1) = y := by
    rw [hx1e, Category.assoc, ← hff (n + 1), hrf, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, hyg, zero_comp, sub_zero]
  -- `S.X₃.liftCycles x₃ = cyclesMap i₁.inv n` (uniqueness through the mono `iCycles`).
  have hx3def : S.X₃.liftCycles x3 (n + 1) ((ComplexShape.up ℕ).next_eq' rel) hx3
      = HomologicalComplex.cyclesMap (singleOuterTotalIso E).inv n := by
    rw [← cancel_mono (S.X₃.iCycles n), HomologicalComplex.liftCycles_i, hx3e]
  -- STEP B: the connecting map computed via `δ_eq`.
  have key2 := hS.δ_eq n (n + 1) rel x3 hx3 x2 hx2 x1 hx1 (n + 2) hk
  rw [hx3def] at key2
  -- STEP A: reduce along the epimorphism `E.homologyπ n`.
  rw [← cancel_epi (E.homologyπ n), HomologicalComplex.homologyπ_naturality_assoc,
    Linear.comp_units_smul, HomologicalComplex.homologyπ_naturality]
  -- Restate the goal in `S.X₃` form (definitional) so `key2` matches syntactically.
  change HomologicalComplex.cyclesMap (singleOuterTotalIso E).inv n ≫
      S.X₃.homologyπ n ≫
        hS.δ n (n + 1) rel ≫
          HomologicalComplex.homologyMap
              (outerTrunc1TotalIso D E e φ hφ augCol haug).hom (n + 1) ≫
            ((D.total (ComplexShape.up ℕ)).extendHomologyIso (shiftEmb 1)
              (show (shiftEmb 1).f n = n + 1 from by simp)).hom
      = (ComplexShape.up ℕ).ε n •
          (HomologicalComplex.cyclesMap φ n ≫ (D.total (ComplexShape.up ℕ)).homologyπ n)
  rw [reassoc_of% key2]
  -- STEP C: reduce the homology-level identity to a cycles-level one, then to a
  -- component-level (bidegree) identity.
  -- First transport `X₁.homologyπ ≫ homologyMap f` to `cyclesMap f ≫ (extend).homologyπ`
  -- and `(extend).homologyπ ≫ extendHomologyIso.hom` to `extendCyclesIso.hom ≫ homologyπ`.
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homologyπ_extendHomologyIso_hom]
  -- It now suffices to prove the underlying cycles-level identity.
  have hx1c : x1 ≫ S.X₁.d (n + 1) (n + 2) = 0 := by
    have := hS.mono_f
    rw [← cancel_mono (S.f.f (n + 2)), Category.assoc, ← S.f.comm,
      reassoc_of% hx1, zero_comp, hye, Category.assoc,
      HomologicalComplex.d_comp_d, comp_zero]
  have hcyc : S.X₁.liftCycles x1 (n + 2) hk hx1c ≫
      HomologicalComplex.cyclesMap
          (outerTrunc1TotalIso D E e φ hφ augCol haug).hom (n + 1) ≫
      ((D.total (ComplexShape.up ℕ)).extendCyclesIso (shiftEmb 1)
          (show (shiftEmb 1).f n = n + 1 from by simp)).hom
      = (ComplexShape.up ℕ).ε n • HomologicalComplex.cyclesMap φ n := by
    rw [← cancel_mono ((D.total (ComplexShape.up ℕ)).iCycles n), Linear.units_smul_comp,
      HomologicalComplex.cyclesMap_i, Category.assoc, Category.assoc,
      HomologicalComplex.extendCyclesIso_hom_iCycles,
      ← Category.assoc (HomologicalComplex.cyclesMap _ _),
      HomologicalComplex.cyclesMap_i, Category.assoc,
      ← Category.assoc (S.X₁.liftCycles _ _ _ _)]
    erw [HomologicalComplex.liftCycles_i]
    -- Residual STEP C core: the component-level (bidegree) identity
    --   `x1 ≫ (outerTrunc1TotalIso).hom.f (n+1) ≫ extendXIso.hom = ε n • (E.iCycles n ≫ φ.f n)`.
    -- blueprint.tex foundations:acyclic-resolution (outer SES δ = homologyMap φ, bidegree core)
    -- The lift `x2` of the `E`-cycle lands in bidegree `(0, n)` of `augBicplx.total`.
    have hinv : (singleOuterTotalIso E).inv.f n =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 E).inv.f n ≫
          (singleOuter E).ιTotal (ComplexShape.up ℕ) 0 n n (by simp) := by
      have := isIso_singleOuterTotalHom_f E n
      simp only [singleOuterTotalIso, HomologicalComplex.Hom.isoOfComponents_inv_f, asIso_inv]
      refine IsIso.inv_eq_of_hom_inv_id ?_
      apply HomologicalComplex₂.total.hom_ext
      intro i₁ i₂ hi
      by_cases h : i₁ = 0
      · subst h
        have hi' : i₂ = n := by have h2 : (0 : ℕ) + i₂ = n := hi; omega
        subst hi'
        simp only [singleOuterTotalHom, singleOuter, HomologicalComplex₂.ι_totalDesc_assoc,
          dite_eq_left,
          HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, comp_id, assoc]
        rw [← assoc ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 E).hom.f i₂)]
        rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f]
        simp only [id_comp]
      · exact ((HomologicalComplex.eval C (ComplexShape.up ℕ) i₂).map_isZero
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 E i₁ h)).eq_of_src _ _
    -- `s`-component at `p = 0`: `singleObjXSelf.inv.f n ≫ outerBidegS 0 n = 𝟙`.
    have hab : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 E).inv.f n ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 E).hom.f n = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
    have hs0 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 E).inv.f n ≫
        outerBidegS D E e φ hφ augCol haug 0 n = 𝟙 _ := by
      have hg : (((outerTruncBicplxSES D E e φ hφ augCol haug).g).f 0).f n
          = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 E).inv.f n := by
        change ((outerProj D E e φ hφ augCol haug).f 0).f n = _
        rw [outerProj, HomologicalComplex.mkHomToSingle_f, Category.id_comp]
      have hsg := outerBideg_s_g D E e φ hφ augCol haug 0 n
      rw [hg] at hsg
      have : IsIso ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 E).inv.f n) :=
        inferInstance
      rw [← cancel_mono ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 E).inv.f n),
        Category.assoc, hsg, Category.id_comp]
      exact Category.comp_id _
    -- Assemble `x2 = E.iCycles n ≫ (augBicplx).ιTotal 0 n n`.
    have hx2i : x2 = E.iCycles n ≫
        (augBicplx D E e φ hφ augCol haug).ιTotal (ComplexShape.up ℕ) 0 n n (by simp) := by
      rw [hx2e, hx3e]
      erw [HomologicalComplex.cyclesMap_i]
      rw [hinv, hspl, Category.assoc, Category.assoc]
      congr 1
      simp only [outerTotalStepSC_splitting]
      erw [HomologicalComplex₂.ι_totalDesc]
      rw [← Category.assoc, hs0, Category.id_comp]
      rfl
    -- The differential `d` pushes `x2` into bidegree `(1, n)` (the inner `d₂` dies on cycles).
    have hy1 : y = E.iCycles n ≫ e n ≫
        (augBicplx D E e φ hφ augCol haug).ιTotal (ComplexShape.up ℕ) 1 n (n + 1)
          (Nat.add_comm 1 n) := by
      rw [hye, hx2i, Category.assoc]
      erw [ιTotal_comp_total_d (augBicplx D E e φ hφ augCol haug)
        (show (0 : ℕ) + n = n by omega) (n + 1)]
      rw [(augBicplx D E e φ hφ augCol haug).d₁_eq (ComplexShape.up ℕ)
          (ComplexShape.up_mk 0 1 rfl) n (n + 1) (Nat.add_comm 1 n),
        (augBicplx D E e φ hφ augCol haug).d₂_eq (ComplexShape.up ℕ) 0
          (ComplexShape.up_mk n (n + 1) rfl) (n + 1) (Nat.zero_add (n + 1))]
      have hε1 : (ComplexShape.up ℕ).ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (0, n) = 1 := by
        simp [ComplexShape.ε₁]
      have hε2 : (ComplexShape.up ℕ).ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (0, n)
          = (ComplexShape.up ℕ).ε 0 := rfl
      rw [hε1, hε2]
      simp only [ComplexShape.ε_zero, one_smul, Preadditive.comp_add]
      -- The `d₂` (inner-differential) summand vanishes on a cycle.
      rw [show (augBicplx D E e φ hφ augCol haug).d 0 1 = augBicplxd D E e φ hφ 0 from
          augBicplx_d_succ D E e φ hφ augCol haug 0]
      have hcyc0 : E.iCycles n ≫ ((augBicplx D E e φ hφ augCol haug).X 0).d n (n + 1) = 0 := by
        change E.iCycles n ≫ E.d n (n + 1) = 0
        rw [HomologicalComplex.iCycles_d]
      rw [← Category.assoc (E.iCycles n) (((augBicplx D E e φ hφ augCol haug).X 0).d n (n + 1)),
        hcyc0, zero_comp, add_zero]
      change E.iCycles n ≫ (edgeChainMap D E e φ hφ).f n ≫ _ = _
      rw [edgeChainMap_f]
    -- Retract `y` into the truncation subcomplex `outerTrunc1.total`.
    have hx1val : x1 = E.iCycles n ≫ e n ≫
        outerBidegR D E e φ hφ augCol haug 1 n ≫
        (outerTrunc1 D E e φ hφ augCol haug).ιTotal (ComplexShape.up ℕ) 1 n (n + 1)
          (Nat.add_comm 1 n) := by
      rw [hx1e, hy1, hspl, Category.assoc, Category.assoc]
      congr 2
      simp only [outerTotalStepSC_splitting]
      erw [HomologicalComplex₂.ι_totalDesc]
      rfl
    -- `outerBidegR 1 n ≫ stupidTruncXIso.hom.f n = 𝟙` (retraction at `p = 1`).
    have hrhom : outerBidegR D E e φ hφ augCol haug 1 n ≫
        ((augBicplx D E e φ hφ augCol haug).stupidTruncXIso (shiftEmb 1)
          (i := 0) (i' := 1) (by rw [shiftEmb_f])).hom.f n = 𝟙 _ := by
      have hfr := (outerBidegreeSplitting D E e φ hφ augCol haug 1 n).f_r
      have hidr := (outerBidegreeSplitting D E e φ hφ augCol haug 1 n).id
      have hgzero : (outerBidegreeSC D E e φ hφ augCol haug 1 n).g = 0 :=
        ((HomologicalComplex.eval C (ComplexShape.up ℕ) n).map_isZero
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 E 1
            (by omega))).eq_of_tgt _ _
      rw [hgzero, zero_comp, add_zero] at hidr
      have hf : (outerBidegreeSC D E e φ hφ augCol haug 1 n).f
          = ((augBicplx D E e φ hφ augCol haug).stupidTruncXIso (shiftEmb 1)
              (i := 0) (i' := 1) (by rw [shiftEmb_f])).hom.f n := by
        change ((outerTrunc1Incl D E e φ hφ augCol haug).f 1).f n = _
        rw [outerTrunc1Incl]
        dsimp only
        rw [dite_eq_left (by omega : (1 : ℕ) ≤ 1)]
      rw [← hf]
      exact hidr
    -- Final: expand `hom.f (n+1)` at bidegree `(1, n)`, cancel the isos, read off `ε n • e n`.
    rw [hx1val]
    have hHom : (outerTrunc1 D E e φ hφ augCol haug).ιTotal (ComplexShape.up ℕ) 1 n (n + 1)
          (Nat.add_comm 1 n) ≫ (outerTrunc1TotalIso D E e φ hφ augCol haug).hom.f (n + 1)
        = (ComplexShape.up ℕ).ε n •
          (((augBicplx D E e φ hφ augCol haug).stupidTruncXIso (shiftEmb 1)
              (i := 0) (i' := 1) (by rw [shiftEmb_f])).hom.f n ≫
            D.ιTotal (ComplexShape.up ℕ) 0 n n (by simp) ≫
            ((D.total (ComplexShape.up ℕ)).extendXIso (shiftEmb 1)
              (i := n) (i' := n + 1) (by rw [shiftEmb_f])).inv) := by
      change (outerTrunc1 D E e φ hφ augCol haug).ιTotal (ComplexShape.up ℕ) 1 n (n + 1)
            (Nat.add_comm 1 n)
          ≫ (outerTrunc1TotalHom D E e φ hφ augCol haug).f (n + 1) = _
      rw [outerTrunc1TotalHom, HomologicalComplex₂.ι_totalDesc,
        dite_eq_left (by omega : (1 : ℕ) ≤ 1)]
      simp only [eqToHom_refl, id_comp]
      rfl
    -- Reassociate so `ιTotal ≫ hom.f (n+1)` is exposed, then cancel `extendXIso` and the
    -- retraction.
    simp only [Category.assoc]
    rw [reassoc_of% hHom, Linear.units_smul_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [Linear.comp_units_smul, Linear.comp_units_smul,
      ← Category.assoc (outerBidegR D E e φ hφ augCol haug 1 n), hrhom, Category.id_comp]
    -- Read off `φ.f n = e n ≫ D.ιTotal 0 n n`.
    rw [hφ n]
    simp only [Linear.comp_units_smul]
  rw [reassoc_of% hcyc, Linear.units_smul_comp]

end OuterTrunc
-- blueprint.tex foundations:acyclic-resolution (acyclic augmented total complex ⇒ edge quasi-iso)
/-- **Edge-map bridge.**  If the total complex of the augmented bicomplex
`augBicplx D E e φ hφ augCol haug` is acyclic, then the edge map
`φ : E ⟶ D.total (up ℕ)` is a quasi-isomorphism.

Mathematics: the total complex of `augBicplx` is (up to the standard
reindexing/shift) the mapping cone of `φ`; equivalently, the outer stupid
truncation collapses the `p = 0` column (`E`) against the rest (`D.total`).  A
chain map is a quasi-isomorphism iff its mapping cone is acyclic, so acyclicity
of `augBicplx.total` gives `QuasiIso φ`.  This is the last-mile bridge feeding
`quasiIso_of_columns_resolution` (via `isZero_homology_total_augBicplx`).

The proof is decomposed into strictly smaller pieces:
* the outer stupid-truncation short exact sequence
  `0 ⟶ (D.total)⟦·⟧ ⟶ augBicplx.total ⟶ E ⟶ 0`
  (task `foundations-8-3-4-1-3-3-1-2-3-1-1-1-1-3-1-1-1-3-1`);
* the identification of the associated connecting homology map with
  `homologyMap φ` (task `…-3-2`);
* the assembly using the long exact homology sequence
  (task `…-3-3`). -/
theorem quasiIso_of_total_augBicplx_acyclic
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (E : CochainComplex C ℕ)
    (e : ∀ q, E.X q ⟶ (D.X 0).X q)
    (φ : E ⟶ D.total (ComplexShape.up ℕ))
    (hφ : ∀ q, φ.f q = e q ≫ D.ιTotal (ComplexShape.up ℕ) 0 q q (by simp))
    (augCol : ∀ q,
      ((HomologicalComplex.single C (ComplexShape.up ℕ) 0).obj (E.X q)) ⟶ column D q)
    (haug : ∀ q,
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.X q)).inv ≫
        (augCol q).f 0 = e q)
    [∀ q, QuasiIso (augCol q)]
    (hac : ∀ n,
      IsZero (((augBicplx D E e φ hφ augCol haug).total (ComplexShape.up ℕ)).homology n)) :
    QuasiIso φ := by
  -- A chain map is a quasi-iso iff its homology map is an iso in every degree.
  rw [_root_.quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  -- The outer truncation total SES; its middle term is `augBicplx.total`, acyclic by `hac`,
  -- so the connecting map `δ n (n+1)` is an isomorphism.
  have hδ : IsIso ((outerTruncStepTotalSES_shortExact D E e φ hφ augCol haug).δ
      n (n + 1) (ComplexShape.up_mk n (n + 1) rfl)) :=
    (outerTruncStepTotalSES_shortExact D E e φ hφ augCol haug).isIso_δ
      n (n + 1) (ComplexShape.up_mk n (n + 1) rfl) (hac n) (hac (n + 1))
  -- The two outer-term identifications and the `extend` homology shift are isomorphisms.
  have h1 : IsIso (HomologicalComplex.homologyMap (singleOuterTotalIso E).inv n) :=
    (HomologicalComplex.homologyMapIso (singleOuterTotalIso E) n).isIso_inv
  have h2 : IsIso (HomologicalComplex.homologyMap
      (outerTrunc1TotalIso D E e φ hφ augCol haug).hom (n + 1)) :=
    (HomologicalComplex.homologyMapIso (outerTrunc1TotalIso D E e φ hφ augCol haug)
      (n + 1)).isIso_hom
  have h3 : IsIso (((D.total (ComplexShape.up ℕ)).extendHomologyIso (shiftEmb 1)
      (show (shiftEmb 1).f n = n + 1 from by simp)).hom) := Iso.isIso_hom _
  -- The composite of these isomorphisms equals `ε n • homologyMap φ n` by
  -- `outerTruncStepTotalSES_δ_eq_homologyMap_φ`; hence `homologyMap φ n` is an isomorphism.
  set cpst := HomologicalComplex.homologyMap (singleOuterTotalIso E).inv n ≫
      (outerTruncStepTotalSES_shortExact D E e φ hφ augCol haug).δ n (n + 1)
        (ComplexShape.up_mk n (n + 1) rfl) ≫
      HomologicalComplex.homologyMap (outerTrunc1TotalIso D E e φ hφ augCol haug).hom (n + 1) ≫
      ((D.total (ComplexShape.up ℕ)).extendHomologyIso (shiftEmb 1)
        (show (shiftEmb 1).f n = n + 1 from by simp)).hom with hcpst
  have hcomp : IsIso cpst := IsIso.comp_isIso' h1 (IsIso.comp_isIso' hδ (IsIso.comp_isIso' h2 h3))
  have hEq2 : HomologicalComplex.homologyMap φ n = (ComplexShape.up ℕ).ε n • cpst := by
    rw [hcpst, outerTruncStepTotalSES_δ_eq_homologyMap_φ D E e φ hφ augCol haug n, smul_smul,
      Int.units_mul_self, one_smul]
  rw [hEq2]
  exact ⟨⟨(ComplexShape.up ℕ).ε n • inv cpst, by
      rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self,
        one_smul, IsIso.hom_inv_id], by
      rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self,
        one_smul, IsIso.inv_hom_id]⟩⟩

-- blueprint.tex foundations:acyclic-resolution (reusable HA principle for the edge quasi-isos)
/-- **Column-acyclic assembly principle.**  See the doc-comment near the top of
this file.  The proof is the thin reduction: the total complex of the augmented
bicomplex `augBicplx` is acyclic (`isZero_homology_total_augBicplx`, which
invokes the reusable core `isZero_homology_total_of_columns_acyclic`), and an
acyclic augmented total complex forces the edge map `φ` to be a
quasi-isomorphism (`quasiIso_of_total_augBicplx_acyclic`). -/
theorem quasiIso_of_columns_resolution
    (D : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [D.HasTotal (ComplexShape.up ℕ)]
    (E : CochainComplex C ℕ) (φ : E ⟶ D.total (ComplexShape.up ℕ))
    (e : ∀ q, E.X q ⟶ (D.X 0).X q)
    (hφ : ∀ q, φ.f q =
      e q ≫ D.ιTotal (ComplexShape.up ℕ) 0 q q (by simp))
    (augCol : ∀ q,
      ((HomologicalComplex.single C (ComplexShape.up ℕ) 0).obj (E.X q)) ⟶ column D q)
    [hqi : ∀ q, QuasiIso (augCol q)]
    (haug : ∀ q,
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.X q)).inv ≫
        (augCol q).f 0 = e q) :
    QuasiIso φ :=
  quasiIso_of_total_augBicplx_acyclic D E e φ hφ augCol haug
    (isZero_homology_total_augBicplx D E e φ hφ augCol haug)

end TateCohomology.TotalComplexQuasiIso
