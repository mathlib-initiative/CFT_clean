/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.Single

/-!
# Homotopy equivalences onto a complex concentrated in one degree

Let `e` be a homotopy equivalence between a complex `K` and `(single C c j).obj A`, the
complex `A` concentrated in degree `j` — that is, a *resolution* of `A` (chain case) or a
*coresolution* (cochain case).  This file records what `e` gives degreewise.

Concentration makes two of these sharper than a general homotopy equivalence allows, both
because every differential of `(single C c j).obj A` is zero
(`HomologicalComplex.single_obj_d`, a `rfl` lemma):

* `HomotopyEquiv.inv_f_comp_hom_f` — the `inv`-then-`hom` round trip is the identity **on the
  nose**, not merely up to homotopy, in *every* degree and for *any* complex shape: the
  homotopy `homotopyInvHomId` lives on the single complex, so both of its correction terms
  `dNext`/`prevD` vanish.
* `HomotopyEquiv.hom_f_eq_zero` — away from `j` the forward map is zero, since its target is a
  zero object.  (Compare `CategoryTheory.ProjectiveResolution.π_f_succ` upstream.)

The reverse round trip is *not* an identity: `homotopyHomInvId` lives on `K`, whose
differentials need not vanish, so exactly one correction term survives.  That case is
degree- and shape-specific, so it is recorded separately for `ℕ`-indexed chain and cochain
complexes, together with the form the two-sided gluing argument consumes.

Nothing here mentions `ConnectData`; these are facts about `HomotopyEquiv … (single …)`
alone, used by `TateCohomology.ChainComplexConnectHomotopy`.
-/

@[expose] public section

universe v u

open CategoryTheory Limits Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] {A : C}

namespace HomotopyEquiv

variable {ι : Type*} [DecidableEq ι] {c : ComplexShape ι} {K : HomologicalComplex C c} {j : ι}
  (e : HomotopyEquiv K ((HomologicalComplex.single C c j).obj A))

/-- For a homotopy equivalence onto a complex concentrated in degree `j`, the `inv`-then-`hom`
round trip is the identity in every degree, on the nose.  The homotopy `homotopyInvHomId`
lives on the single complex, all of whose differentials vanish, so neither correction term
survives — no shape or degree reasoning is needed. -/
lemma inv_f_comp_hom_f (n : ι) :
    e.inv.f n ≫ e.hom.f n = 𝟙 (((HomologicalComplex.single C c j).obj A).X n) := by
  simpa [dNext, prevD] using e.homotopyInvHomId.comm n

/-- Away from the concentration degree the forward map vanishes: its target is a zero object. -/
@[simp] lemma hom_f_eq_zero {n : ι} (hn : n ≠ j) : e.hom.f n = 0 :=
  (HomologicalComplex.isZero_single_obj_X c j A n hn).eq_zero_of_tgt _

/-- Away from the concentration degree the round trip vanishes, by `hom_f_eq_zero`. -/
lemma hom_f_comp_inv_f_eq_zero {n : ι} (hn : n ≠ j) : e.hom.f n ≫ e.inv.f n = 0 := by
  rw [e.hom_f_eq_zero hn, zero_comp]

end HomotopyEquiv

namespace ChainComplex

variable {L : ChainComplex C ℕ} (e : HomotopyEquiv L ((ChainComplex.single₀ C).obj A))

/-- The reverse round trip at degree `0` of a resolution: the identity of `L.X 0` up to the
degree-`0` term of `homotopyHomInvId`.  Unlike `HomotopyEquiv.inv_f_comp_hom_f` this homotopy
lives on `L`, so the `prevD` term survives. -/
lemma hom_inv_f_zero :
    e.hom.f 0 ≫ e.inv.f 0 = e.homotopyHomInvId.hom 0 1 ≫ L.d 1 0 + 𝟙 (L.X 0) := by
  simpa [dNext_zero_chainComplex _, prevD_chainComplex _] using e.homotopyHomInvId.comm 0

/-- The homotopy relation of a resolution away from degree `0`.  There the round trip is zero
(`HomotopyEquiv.hom_f_comp_inv_f_eq_zero`), so the identity of `L.X (i + 1)` is exactly the
negative of the two homotopy terms — which is the shape the contracting-homotopy computation
needs. -/
lemma id_eq_of_homotopyHomInvId_succ (i : ℕ) :
    𝟙 (L.X (i + 1)) = -(L.d (i + 1) i ≫ e.homotopyHomInvId.hom i (i + 1))
      + -(e.homotopyHomInvId.hom (i + 1) (i + 2) ≫ L.d (i + 2) (i + 1)) := by
  have hc := e.homotopyHomInvId.comm (i + 1)
  simp only [HomologicalComplex.comp_f, dNext_succ_chainComplex _, prevD_chainComplex _] at hc
  rwa [e.hom_f_comp_inv_f_eq_zero (by omega), eq_comm, ← neg_eq_iff_add_eq_zero, neg_add,
    eq_comm] at hc

end ChainComplex

namespace CochainComplex

variable {K : CochainComplex C ℕ} (e : HomotopyEquiv K ((CochainComplex.single₀ C).obj A))

/-- The reverse round trip at degree `0` of a coresolution: the identity of `K.X 0` up to the
degree-`0` term of `homotopyHomInvId`.  Here it is the `dNext` term that survives. -/
lemma hom_inv_f_zero :
    e.hom.f 0 ≫ e.inv.f 0 = K.d 0 1 ≫ e.homotopyHomInvId.hom 1 0 + 𝟙 (K.X 0) := by
  simpa [dNext_cochainComplex _, prevD_zero_cochainComplex _] using e.homotopyHomInvId.comm 0

/-- The homotopy relation of a coresolution away from degree `0`; the mirror of
`ChainComplex.id_eq_of_homotopyHomInvId_succ`. -/
lemma id_eq_of_homotopyHomInvId_succ (i : ℕ) :
    𝟙 (K.X (i + 1)) = -(K.d (i + 1) (i + 2) ≫ e.homotopyHomInvId.hom (i + 2) (i + 1))
      + -(e.homotopyHomInvId.hom (i + 1) i ≫ K.d i (i + 1)) := by
  have hc := e.homotopyHomInvId.comm (i + 1)
  simp only [HomologicalComplex.comp_f, dNext_cochainComplex _,
    prevD_succ_cochainComplex _] at hc
  rwa [e.hom_f_comp_inv_f_eq_zero (by omega), eq_comm, ← neg_eq_iff_add_eq_zero, neg_add,
    eq_comm] at hc

end CochainComplex
