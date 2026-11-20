/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponentOneIso

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreeBijectivityOne

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponentExtension


/-!
# ℤ-free branch, `i = 1` seam: the both-discrete `p`-part restriction bridge

Blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3, `i = 1` seam (`ℤ`-free
branch).  This is the degree-`1` analog of `thetaLeZeroPrimaryMap_bijective_free`
(`CFT/Duality/GeneralBijectivityNonposPrimary.lean`, `i ≤ 0`) and
`thetaGeTwoPrimaryMap_bijective_free` (`i ≥ 2`), for the SEAM degree where BOTH the
source `Ĥ¹(G,Hom(A,C))` and the target `Ĥ¹(G,A)` are discrete torsion groups and
the `p`-part is `AddCommGroup.primaryComponent` on both sides (not a profinite
`p`-Sylow).

## Why this is genuinely new

`thetaLeZeroPrimaryMap_bijective_free` (`i ≤ 0`) has a PROFINITE (`p`-Sylow,
compact) source and discrete target; `thetaGeTwoPrimaryMap_bijective_free`
(`i ≥ 2`) has a discrete source and PROFINITE target.  Degree `i = 1` is the only
case where BOTH sides are discrete torsion `AddCommGroup.primaryComponent`s, so the
map is `thetaOnePrimaryMap A` (`CFT/Duality/PrimaryComponentOneIso.lean`).

## The route (finiteness of the degree-`1` corners; NOT the divisibility route)

For `ℤ`-free finite `A`, `Ĥ¹(G,A) = tateProfinite A 1` is FINITE
(`finite_tateProfiniteOne`).  Unlike the `i ≤ 0` bridge the naive divisibility
route FAILS: the discrete source `p`-part is `p`-power TORSION (`∃ k, p^k • x = 0`),
not divisibility, and "torsion + prime-to-`p`-divisible ⟹ `p`-primary" is FALSE in
general (Prüfer group `ℤ(ℓ^∞)`, `ℓ ≠ p`).  Instead we use finiteness of the target
`p`-primary component to get a uniform `p`-power exponent `p^b`, so every character
of `T(p)` (and its extension to `T`) has finite `p`-power order.

* **Injective core** (`thetaOnePrimaryMap_injective_free`): if `x ∈ S(p)`
  (`p^k • ↑x = 0`) and `thetaOnePrimaryMap x = 0`, the full character
  `e(↑x) = thetaOneCts (↑x)` is `p`-power torsion (`p^k • e(↑x) = 0`) and vanishes
  on `T(p)` (hypothesis); a Bézout `p`/prime-to-`p` split of any `z : T` forces
  `e(↑x) = 0`, and injectivity of `thetaOneCts_bijective` forces `x = 0`.
* **Surjective core** (`thetaOnePrimaryMap_surjective_free`): `T(p)` finite has a
  uniform exponent `p^b`, so `p^b • ψ = 0`; extend `ψ` to `χ : T →+ ℚ/ℤ`
  (`PrimaryComponentExtension.exists_extension_ptorsion`) with `p^b • χ = 0`; then
  `x := e.symm ⟨χ⟩` satisfies `p^b • x = 0` so `x ∈ S(p)`, and `e(↑x)|T(p) = ψ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- Long proof (51 lines), the three questions.  (1) Necessary?  Mostly: it is one Bézout split
-- `z = zp + zp'` along `addOrderOf z = p^a · m`, but each of the four kill relations
-- (`p^a • zp = 0`, `m • zp' = 0`, `m • χ zp' = 0`, `p^k • χ zp' = 0`) is `ℤ`/`ℕ`-cast bookkeeping.
-- (2) Extraction: this lemma IS the extraction — it was the 50-line `hzero_all` block inside
-- `thetaOnePrimaryMap_injective_free`, now stated for any torsion group and `AddMonoidHomClass`;
-- no construction is at fault.  (3) Strategy: direct, not circular.
/-- **A `p`-power-torsion homomorphism killing the `p`-primary component is zero** on a
torsion group: split each `z` by Bézout along its order `n = p^a · m` (`p ∤ m`) into a
`p`-primary part, killed by hypothesis, and a part killed by `m`, on which `χ` takes values
killed by both `m` and `p^k`, hence `0`. -/
private theorem map_eq_zero_of_pow_nsmul_eq_zero_of_primaryComponent
    {T Q F : Type*} [AddCommGroup T] [AddCommGroup Q] [FunLike F T Q] [AddMonoidHomClass F T Q]
    {p : ℕ} (hp : p.Prime) (htor : IsAddTorsion T) (χ : F) (k : ℕ)
    (hχtor : ∀ q, (p ^ k : ℕ) • χ q = 0)
    (hvan : ∀ z ∈ AddCommGroup.primaryComponent T p, χ z = 0) (z : T) : χ z = 0 := by
  have hfin : IsOfFinAddOrder z := htor z
  set n := addOrderOf z with hndef
  have hn_pos : 0 < n := hfin.addOrderOf_pos
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hn : n • z = 0 := addOrderOf_nsmul_eq_zero z
  set a := n.factorization p with hadef
  set m := ordCompl[p] n with hmdef
  have hmn : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm_pos : 0 < m := Nat.ordCompl_pos p hn0
  have hm_ndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hPM : (p : ℤ) ^ a * (m : ℤ) = (n : ℤ) := by exact_mod_cast hmn
  have hcop : Nat.Coprime p m := (hp.coprime_iff_not_dvd).mpr hm_ndvd
  have hIC : IsCoprime ((p : ℤ) ^ a) (m : ℤ) := by
    have h := (Nat.isCoprime_iff_coprime).mpr (hcop.pow_left a)
    simpa using h
  obtain ⟨s, t, hst⟩ := hIC
  set zp : T := (t * (m : ℤ)) • z with hzp
  set zp' : T := (s * ((p : ℤ) ^ a)) • z with hzp'
  have hnZ : (n : ℤ) • z = 0 := by rw [natCast_zsmul]; exact hn
  have hzsum : z = zp + zp' := by
    rw [hzp, hzp', ← add_zsmul,
      show t * (m : ℤ) + s * ((p : ℤ) ^ a) = 1 from by linear_combination hst, one_zsmul]
  have hzp_kill : ((p : ℤ) ^ a) • zp = 0 := by
    rw [hzp, smul_smul,
      show ((p : ℤ) ^ a) * (t * (m : ℤ)) = t * (n : ℤ) from by rw [← hPM]; ring,
      mul_zsmul, hnZ, smul_zero]
  have hzp'_kill : (m : ℤ) • zp' = 0 := by
    rw [hzp', smul_smul,
      show (m : ℤ) * (s * ((p : ℤ) ^ a)) = s * (n : ℤ) from by rw [← hPM]; ring,
      mul_zsmul, hnZ, smul_zero]
  have hzp_mem : zp ∈ AddCommGroup.primaryComponent T p := by
    rw [AddCommGroup.mem_primaryComponent]
    exact ⟨a, by rw [← natCast_zsmul, Nat.cast_pow]; exact hzp_kill⟩
  -- `χ zp = 0` from the hypothesis (vanishing on the `p`-primary component).
  have hzp0 : χ zp = 0 := hvan zp hzp_mem
  -- `χ zp' = 0` since `m • zp' = 0` and `p^k • χ = 0`, with `gcd(m, p^k) = 1`.
  have hmzp' : (m : ℕ) • zp' = 0 := by rw [← natCast_zsmul]; exact hzp'_kill
  have hm_kill : (m : ℕ) • (χ zp') = 0 := by
    rw [← map_nsmul χ m zp', hmzp', map_zero]
  have hpk_kill : (p ^ k : ℕ) • (χ zp') = 0 := hχtor zp'
  have hcopk : Nat.Coprime m (p ^ k) :=
    ((hp.coprime_iff_not_dvd.mpr hm_ndvd).symm).pow_right k
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcopk
  have hzp'0 : χ zp' = 0 := by
    calc χ zp' = (u * (m : ℤ) + v * ((p ^ k : ℕ) : ℤ)) • χ zp' := by rw [huv, one_smul]
      _ = u • ((m : ℤ) • χ zp') + v • (((p ^ k : ℕ) : ℤ) • χ zp') := by
            rw [add_smul, mul_smul, mul_smul]
      _ = u • ((m : ℕ) • χ zp') + v • ((p ^ k : ℕ) • χ zp') := by
            rw [natCast_zsmul, natCast_zsmul]
      _ = 0 := by rw [hm_kill, hpk_kill]; simp
  rw [hzsum, map_add, hzp0, hzp'0, add_zero]

/-- **Uniform `p`-power exponent of the `p`-primary component of a finite group.** -/
private theorem exists_pow_nsmul_primaryComponent_eq_zero {T : Type*} [AddCommGroup T]
    [Finite T] (p : ℕ) :
    ∃ b : ℕ, ∀ y : ↥(AddCommGroup.primaryComponent T p), p ^ b • y = 0 := by
  have : Fintype ↥(AddCommGroup.primaryComponent T p) := Fintype.ofFinite _
  set expo : ↥(AddCommGroup.primaryComponent T p) → ℕ :=
    fun y => (AddCommGroup.mem_primaryComponent.1 y.property).choose with hexpo
  refine ⟨Finset.univ.sup expo, ?_⟩
  intro y
  have hy : p ^ (expo y) • (↑y : T) = 0 :=
    (AddCommGroup.mem_primaryComponent.1 y.property).choose_spec
  have hle : expo y ≤ Finset.univ.sup expo := Finset.le_sup (Finset.mem_univ y)
  obtain ⟨d, hd⟩ := Nat.le.dest hle
  have hbase : p ^ (expo y + d) • (↑y : T) = 0 := by
    rw [pow_add, mul_comm, mul_smul, hy, smul_zero]
  apply Subtype.ext
  have hcoe : ((p ^ (Finset.univ.sup expo) • y :
        ↥(AddCommGroup.primaryComponent T p)) : T)
      = p ^ (Finset.univ.sup expo) • (↑y : T) := by
    simp
  rw [hcoe, ← hd]
  simpa using hbase

/-- **Injectivity core of the `ℤ`-free degree-`1` both-discrete `p`-part restriction
bridge** (`dual:abstract`(ii) Step 3, `i = 1`).  If a `p`-primary source class `x`
(`p^k • ↑x = 0`) has `thetaOnePrimaryMap x = 0`, the full continuous character
`e(↑x) = thetaOneCts (↑x)` is `p`-power torsion and vanishes on the target
`p`-primary component; a Bézout split of any target class kills it entirely, so
`e(↑x) = 0` and injectivity of `thetaOneCts_bijective` forces `x = 0`.  Degree-`1`
seam analog of `thetaLeZeroPrimaryMap_injective_free`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (i = 1 both-discrete ℤ-free p-part bridge, injectivity)
theorem thetaOnePrimaryMap_injective_free (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (p : ℕ) (hp : p.Prime) :
    Function.Injective (thetaOnePrimaryMap A C fmC hCd p) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  -- The discrete target `Ĥ¹(G,A)` is torsion.
  have htor : IsAddTorsion (TateDisc A 1) :=
    isTorsion_tateProfinite_general A (by norm_num)
  -- `↑x` is `p`-power torsion.
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.1 x.property
  -- The full continuous character `χ = θ₁(↑x)`.
  set χ := thetaOneCts A C fmC hCd (↑x : TateDisc (homRep A C) 1) with hχdef
  -- `χ` is `p`-power torsion: `p^k • χ = 0`.
  have hχtor : p ^ k • χ = 0 := by
    have h1 : thetaOneCtsHom A C fmC hCd (p ^ k • (↑x : TateDisc (homRep A C) 1))
        = p ^ k • χ := by rw [map_nsmul, thetaOneCtsHom_apply]
    rw [← h1, hk, map_zero]
  -- `χ` vanishes identically.
  have hvan : ∀ z ∈ AddCommGroup.primaryComponent (TateDisc A 1) p, χ z = 0 := by
    intro z hz
    have h := DFunLike.congr_fun hx ⟨z, hz⟩
    rw [thetaOnePrimaryMap_apply_apply] at h
    simpa [hχdef] using h
  have hpk : ∀ q, (p ^ k : ℕ) • χ q = 0 := fun q => by
    rw [← ContinuousAddMonoidHom.nsmul_apply, hχtor, ContinuousAddMonoidHom.coe_zero, Pi.zero_apply]
  have hzero_all : ∀ z : TateDisc A 1, χ z = 0 :=
    map_eq_zero_of_pow_nsmul_eq_zero_of_primaryComponent hp htor χ k hpk hvan
  -- `χ = 0`, so injectivity of the full iso forces `↑x = 0`.
  have hχ0 : χ = 0 := by
    ext z; simpa using hzero_all z
  have hinj : Function.Injective (thetaOneCts A C fmC hCd) :=
    (thetaOneCts_bijective A C hA fmC hCd).1
  have hx0 : (↑x : TateDisc (homRep A C) 1) = 0 := by
    apply hinj
    rw [thetaOneCts_map_zero]
    exact hχ0
  exact Subtype.ext (by simpa using hx0)

-- Long proof (51 lines), the three questions.  (1) Necessary?  Yes: seven distinct steps
-- (uniform exponent, `p^b • ψ = 0`, extension of `ψ`, continuity of the extension, pull-back
-- through the full iso, membership in the `p`-primary component, restriction back to `ψ`), each one
-- API call plus coercion bookkeeping.  (2) Extraction: the uniform-exponent step is extracted
-- (`exists_pow_nsmul_primaryComponent_eq_zero`) and the three hand-rolled `nsmul`-evaluation
-- inductions were replaced by Mathlib's `AddMonoidHom.nsmul_apply` /
-- `ContinuousAddMonoidHom.nsmul_apply`; no construction is at fault.  (3) Strategy: direct.
/-- **Surjectivity core of the `ℤ`-free degree-`1` both-discrete `p`-part restriction
bridge** (`dual:abstract`(ii) Step 3, `i = 1`).  Given a character `ψ` of the finite
target `p`-primary component `T(p)`, its uniform exponent `p^b` gives `p^b • ψ = 0`;
`ψ` extends to a `p`-power-torsion character `χ` of the whole discrete target
(`exists_extension_ptorsion`), whose preimage `x = e.symm ⟨χ⟩` under the full iso is
itself `p`-power torsion (`p^b • x = 0`), hence lies in the source `p`-primary
component and restricts back to `ψ`.  Degree-`1` seam analog of
`thetaLeZeroPrimaryMap_surjective_free`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (i = 1 both-discrete ℤ-free p-part bridge, surjectivity)
theorem thetaOnePrimaryMap_surjective_free (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (p : ℕ) (hp : p.Prime) :
    Function.Surjective (thetaOnePrimaryMap A C fmC hCd p) := by
  classical
  intro ψ
  -- (1) The target `Ĥ¹(G,A)` is a FINITE discrete torsion group.
  have hfinT : Finite (TateDisc A 1) := finite_tateProfiniteOne A hA
  have htor : IsAddTorsion (TateDisc A 1) :=
    isTorsion_tateProfinite_general A (by norm_num)
  have hfinTp : Finite ↥(AddCommGroup.primaryComponent (TateDisc A 1) p) :=
    inferInstance
  -- (2) Uniform `p`-power exponent `p^b` for the finite `p`-primary component `T(p)`.
  obtain ⟨b, hb⟩ := exists_pow_nsmul_primaryComponent_eq_zero (T := TateDisc A 1) p
  -- (3) `p^b • ψ = 0` (as an `AddMonoidHom`).
  have hψ0 : p ^ b • ψ.toAddMonoidHom = 0 := by
    ext y
    simp only [AddMonoidHom.zero_apply]
    rw [AddMonoidHom.nsmul_apply ψ.toAddMonoidHom (p ^ b) y, ← map_nsmul ψ.toAddMonoidHom (p ^ b) y,
      hb y, map_zero]
  -- (4) Extend `ψ` to a `p`-power-torsion character `χ` of the whole discrete target.
  obtain ⟨χ, hχres, hχtor2⟩ :=
    PrimaryComponentExtension.exists_extension_ptorsion htor hp ψ.toAddMonoidHom
  have hpbχ : p ^ b • χ = 0 := hχtor2 b hψ0
  set χt : TateDisc A 1 →ₜ+ QModZd := ⟨χ, continuous_of_discreteTopology⟩ with hχt
  have hχt0 : p ^ b • χt = 0 := by
    ext z
    simp only [ContinuousAddMonoidHom.coe_zero, Pi.zero_apply]
    rw [ContinuousAddMonoidHom.nsmul_apply χt (p ^ b) z]
    change p ^ b • (χ z) = 0
    rw [← AddMonoidHom.nsmul_apply χ (p ^ b) z, hpbχ, AddMonoidHom.zero_apply]
  -- (5) The full ℤ-free adjoint iso as an `AddEquiv`; pull `χt` back.
  have hbij : Function.Bijective ⇑(thetaOneCtsHom A C fmC hCd) :=
    thetaOneCts_bijective A C hA fmC hCd
  set e := AddEquiv.ofBijective (thetaOneCtsHom A C fmC hCd) hbij with he
  set x : TateDisc (homRep A C) 1 := e.symm χt with hxdef
  -- (6) `x` lies in the source `p`-primary component (`p^b • x = 0`).
  have hpbx : p ^ b • x = 0 := by
    have hstep : p ^ b • x = e.symm (p ^ b • χt) := by rw [hxdef, ← map_nsmul]
    rw [hstep, hχt0, map_zero]
  have hxmem : x ∈ AddCommGroup.primaryComponent (TateDisc (homRep A C) 1) p :=
    AddCommGroup.mem_primaryComponent.2 ⟨b, hpbx⟩
  -- (7) `⟨x, hxmem⟩` restricts back to `ψ`.
  refine ⟨⟨x, hxmem⟩, ?_⟩
  ext y
  rw [thetaOnePrimaryMap_apply_apply]
  have h1 : thetaOneCtsHom A C fmC hCd x = χt := by
    rw [hxdef]; exact e.apply_symm_apply χt
  have hex : thetaOneCts A C fmC hCd x = χt := by
    rw [← thetaOneCtsHom_apply]; exact h1
  change thetaOneCts A C fmC hCd (↑(⟨x, hxmem⟩ :
      ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) 1) p))) (↑y) = ψ y
  rw [hex]
  change χ (↑y) = ψ y
  exact hχres y

/-- **`ℤ`-free degree-`1` both-discrete `p`-part restriction bridge** (`dual:abstract`(ii)
Step 3, `i = 1` seam): for a finitely generated `ℤ`-free discrete `A` the `p`-primary
restriction `thetaOnePrimaryMap A C fmC hCd p` is bijective.  This is the seam-degree
input (`bij₄`/`bij₅`) of the `i = 1` `p`-primary five-lemma assembly, mirroring
`thetaLeZeroPrimaryMap_bijective_free` (`i ≤ 0`) and `thetaGeTwoPrimaryMap_bijective_free`
(`i ≥ 2`).  Combines the injectivity core (`thetaOnePrimaryMap_injective_free`) and the
surjectivity core (`thetaOnePrimaryMap_surjective_free`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (i = 1 both-discrete ℤ-free p-part restriction bridge)
theorem thetaOnePrimaryMap_bijective_free (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (p : ℕ) (hp : p.Prime) :
    Function.Bijective (thetaOnePrimaryMap A C fmC hCd p) :=
  ⟨thetaOnePrimaryMap_injective_free A C hA fmC hCd p hp,
    thetaOnePrimaryMap_surjective_free A C hA fmC hCd p hp⟩

end TateCohomology
