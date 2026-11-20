/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Criterion

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.CohomologyGroupIso

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers


/-!
# Finiteness of the `N`-fixed Tate layer of a cohomologically-trivial module

This module supplies the **cohomologically-trivial middle-term input** of the
faithful base case `foundations-tate-hs-invariants-dimshift-3-1` of the relative
Tate–Nakayama finiteness argument (route B'). It is the finite-group companion
of `CFT/ClassFormations/RelativeTNCoinduced.lean`: there the middle term of the
`Hom(A,-)`-image of `eq:tn-ses1` is *induced* (so Tate-acyclic); here the middle
term of the `Hom(A,-)`-image of `eq:tn-ses2` — `Hom(A, C(γ))` with `C(γ)` a
splitting module — is only *cohomologically trivial*
(`CFT.cohomologicallyTrivial_ihom_splittingModule`), not induced.

## Deliverable

For a **finite** group `Γ` (discrete topology), a normal subgroup `N ⊴ Γ`
(`[Finite (Γ ⧸ N)]`), and a `Γ`-module `X : Rep.{0} ℤ Γ` that is
**cohomologically trivial** over `Γ` (`groupCohomology.CohomologicallyTrivial X`), the
`N`-fixed layer has finite Tate cohomology in every degree `i`:

  `Finite (Θⁱ(Γ/N, Rep.quotientToInvariants X N))`

(indeed the group is `0`, since `Rep.quotientToInvariants X N` is Tate-trivial over `Γ/N`).

## Mathematics (Serre, *Local Fields* IX; Cassels–Fröhlich)

The classical finite-group descent: `X` cohomologically trivial over `Γ` implies
`X^N` cohomologically trivial over `Γ/N`. This module *reduces* the finiteness
target to the purely ordinary-cohomology descent statement

  `isZero_groupCohomology_fixedRep_of`  (proof: `-3-1-5-1`)

that packages exactly that classical vanishing (over every subgroup `Hbar ≤ Γ/N`,
in every positive degree). The glue here discharges *all* of the remaining
layers, none of which are the descent itself:

* translation `CohomologicallyTrivial X ⟹` ordinary vanishing over every
  subgroup of `Γ` (via `tateTrivial_of_cohomologicallyTrivial` and
  `tateCohomologyIsoGroupCohomology`), producing the hypothesis of the descent;
* translation of the descent's ordinary vanishing back into the continuous
  `CohomologicallyTrivial (Rep.quotientToInvariants X N)` predicate over `Γ/N` (via the
  finite-`G` continuous↔abstract bridge
  `isZero_continuousCohomology_discreteModel_iff`);
* the two-consecutive-degrees upgrade `CohomologicallyTrivial ⟹ TateTrivial`
  over `Γ/N` (`cohomologicallyTrivial_iff_tateTrivial`), which is what extends
  the positive-degree vanishing to *all* Tate degrees (negative and zero
  included);
* full-group Tate vanishing (`tateCohomologyResTopIso` at `H = ⊤`) and
  `Finite.of_subsingleton`.

This does **not** depend on the profinite descent `triviality-2-3-1`
(`groupCohomology.cohomologicallyTrivial_fixedRep_of`, still `sorry`), which is blocked on a
*continuous* inflation–restriction sequence: the finite case is proved directly
from the ordinary/abstract theory.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ClassFieldTheory

universe u

/-- **Full-quotient five-term descent of ordinary cohomological vanishing.**

For an arbitrary group `G`, a normal subgroup `N ⊴ G`, a `G`-module `X`, and a
degree `n ≥ 1`: if `Hⁿ(G, X) = 0` and `Hⁱ(N, X) = 0` for `1 ≤ i ≤ n-1`, then
`Hⁿ(G/N, X^N) = 0`.

This is the genuine mathematical *spine* of the subgroup descent: the leftmost
segment `0 → Hⁿ(G/N, X^N) --inf--> Hⁿ(G, X)` of the degree-`n` five-term
inflation–restriction exact sequence (`TateCohomology.infResComplexHigher`) is
a mono into `Hⁿ(G, X) = 0`, so its source `Hⁿ(G/N, X^N)` is itself zero
(`IsZero.of_mono`).  No finiteness hypothesis is needed. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — leftmost `0 → Hⁿ(G/N, Xᴺ) ↪ Hⁿ(G, X)`
theorem isZero_groupCohomology_quotientToInvariants_of
    {G : Type} [Group G] (N : Subgroup G) [N.Normal] (X : Rep ℤ G) (n : ℕ) (hn : 1 ≤ n)
    (hGX : Limits.IsZero (groupCohomology X n))
    (hNX : ∀ i, 1 ≤ i → i ≤ n - 1 →
      Limits.IsZero (groupCohomology (Rep.res N.subtype X) i)) :
    Limits.IsZero (groupCohomology (X.quotientToInvariants N) n) := by
  -- `.f : Hⁿ(G/N, Xᴺ) ⟶ Hⁿ(G, X)` is a mono into the zero object `Hⁿ(G, X)`,
  -- so its source `Hⁿ(G/N, Xᴺ)` is zero.
  exact @IsZero.of_mono _ _ _ _ _ (TateCohomology.infResComplexHigher X N n hn hNX).f
    (TateCohomology.infResComplexHigher_mono X N n hn hNX) hGX

variable {Γ : Type} [Group Γ] [Finite Γ]

omit [Finite Γ] in
/-- **Restriction of a coh-trivial module to `N ∩ H` (as `N.subgroupOf H` over the
intermediate group `↥H`) still has vanishing higher cohomology.**

Helper for the subgroup descent: `Rep.res (N.subgroupOf H).subtype (Rep.res H.subtype X)`
is, up to the subgroup identification `↥(N.subgroupOf H) ≅ ↥(N ⊓ H)`, the restriction
of `X` to a subgroup of `Γ`, so its degree-`i` cohomology (`i ≥ 1`) vanishes by the
ambient coh-triviality hypothesis `hX`.  Proof deferred. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — `res_{N∩H} X` is coh-trivial over `↥H`
theorem isZero_groupCohomology_res_subgroupOf_of
    (N : Subgroup Γ) [N.Normal] (X : Rep.{0} ℤ Γ)
    (hX : ∀ (H : Subgroup Γ) (n : ℕ), 0 < n →
      Limits.IsZero (groupCohomology (Rep.res H.subtype X) n))
    (H : Subgroup Γ) (i : ℕ) (hi : 0 < i) :
    Limits.IsZero (groupCohomology
      (Rep.res (N.subgroupOf H).subtype (Rep.res H.subtype X)) i) := by
  -- The composite monoid hom `H.subtype ∘ (N.subgroupOf H).subtype : ↥(N.subgroupOf H) → Γ`
  -- has image `N ⊓ H` and factors through the group iso `↥(N.subgroupOf H) ≅ ↥(N ⊓ H)`
  -- given by `g ↦ (g : Γ)`.  Both restrictions have the *same* underlying representation
  -- (the carrier `X.V` with `ρ = X.ρ ∘ (·:Γ)`), so the change-of-group isomorphism
  -- `groupCohomologyIsoOfCompatiblePair` for this iso and the identity coefficient iso
  -- transports the ambient vanishing `hX (N ⊓ H) i hi` to the goal.
  let e : ↥(N.subgroupOf H) ≃* ↥(N ⊓ H) :=
    { toFun := fun g => ⟨((g.val : ↥H) : Γ), g.property, g.val.property⟩
      invFun := fun g => ⟨⟨(g.val : Γ), g.property.2⟩, g.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  -- The compatible coefficient iso is the identity: `Rep.res e (res_{N∩H} X)` and
  -- `res_{N.subgroupOf H} (res_H X)` are definitionally the same representation.
  let φ : Rep.res e.toMonoidHom (Rep.res (N ⊓ H).subtype X) ≅
      Rep.res (N.subgroupOf H).subtype (Rep.res H.subtype X) := Iso.refl _
  exact (hX (N ⊓ H) i hi).of_iso (TateCohomology.groupCohomologyIsoOfCompatiblePair e φ i)

/-! ### The restriction↔fixed-point transfer isomorphism

For `N ⊴ Γ`, `Hbar ≤ Γ/N`, and `H := Hbar.comap (mk' N)` (so `N ≤ H ≤ Γ`,
`N ⊴ H`), the quotient map restricted to `H` is a surjection `↥H ↠ ↥Hbar` with
kernel `N.subgroupOf H`, giving `↥H ⧸ (N.subgroupOf H) ≃* ↥Hbar`.  Along this
group iso the `↥H/(N.subgroupOf H)`-module `(res_H X)^N` is identified with the
`↥Hbar`-module `res_{Hbar}(X^N)` (restriction↔fixed-point commutation), both
being the submodule of `X`-vectors fixed by `N`. -/

omit [Finite Γ] in
open Rep Representation in
/-- `N` sits inside its preimage `H = Hbar.comap (mk' N)` (since `mk' N n = 1 ∈ Hbar`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — `N ≤ Hbar.comap (mk' N)`
theorem N_le_comap_mk' (N : Subgroup Γ) [N.Normal] (Hbar : Subgroup (Γ ⧸ N)) :
    N ≤ Hbar.comap (QuotientGroup.mk' N) := by
  intro n hn
  have h1 : (QuotientGroup.mk' N) n = 1 := by
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hn
  rw [Subgroup.mem_comap, h1]; exact Hbar.one_mem

/-- The surjection `↥(Hbar.comap (mk' N)) →* ↥Hbar` induced by `mk' N`: an element
`x` of the preimage `H` maps to `mk' N x ∈ Hbar`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — the layer surjection `↥H ↠ ↥Hbar`
def hbarPreimageHom (N : Subgroup Γ) [N.Normal] (Hbar : Subgroup (Γ ⧸ N)) :
    (Hbar.comap (QuotientGroup.mk' N)) →* Hbar where
  toFun x := ⟨QuotientGroup.mk' N x.val, Subgroup.mem_comap.mp x.property⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

omit [Finite Γ] in
/-- `hbarPreimageHom` on underlying cosets is `mk' N`; the API its consumers rewrite with. -/
theorem hbarPreimageHom_apply_coe (N : Subgroup Γ) [N.Normal] (Hbar : Subgroup (Γ ⧸ N))
    (x : Hbar.comap (QuotientGroup.mk' N)) :
    ((hbarPreimageHom N Hbar x : Hbar) : Γ ⧸ N) = QuotientGroup.mk' N x.val :=
  rfl

omit [Finite Γ] in
theorem hbarPreimageHom_surjective (N : Subgroup Γ) [N.Normal] (Hbar : Subgroup (Γ ⧸ N)) :
    Function.Surjective (hbarPreimageHom N Hbar) := by
  rintro ⟨y, hy⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N y
  refine ⟨⟨g, ?_⟩, ?_⟩
  · rw [Subgroup.mem_comap, hg]; exact hy
  · apply Subtype.ext
    rw [hbarPreimageHom_apply_coe]
    exact hg

omit [Finite Γ] in
theorem hbarPreimageHom_ker (N : Subgroup Γ) [N.Normal] (Hbar : Subgroup (Γ ⧸ N)) :
    (hbarPreimageHom N Hbar).ker
      = N.subgroupOf (Hbar.comap (QuotientGroup.mk' N)) := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro h
    have hx := congrArg Subtype.val h
    rwa [hbarPreimageHom_apply_coe, OneMemClass.coe_one, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff] at hx
  · intro h
    apply Subtype.ext
    rw [hbarPreimageHom_apply_coe, OneMemClass.coe_one, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact h

/-- **The layer group isomorphism** `↥H ⧸ (N.subgroupOf H) ≃* ↥Hbar` for
`H = Hbar.comap (mk' N)`, via the first isomorphism theorem applied to the
surjection `hbarPreimageHom` (kernel `N.subgroupOf H`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — `↥H/(N∩H) ≅ ↥Hbar`
noncomputable def hbarQuotEquiv (N : Subgroup Γ) [N.Normal] (Hbar : Subgroup (Γ ⧸ N)) :
    ((Hbar.comap (QuotientGroup.mk' N)) ⧸
        N.subgroupOf (Hbar.comap (QuotientGroup.mk' N))) ≃* Hbar :=
  (QuotientGroup.quotientMulEquivOfEq (hbarPreimageHom_ker N Hbar)).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective (hbarPreimageHom N Hbar)
      (hbarPreimageHom_surjective N Hbar))

omit [Finite Γ] in
@[simp]
theorem hbarQuotEquiv_mk (N : Subgroup Γ) [N.Normal] (Hbar : Subgroup (Γ ⧸ N))
    (h : Hbar.comap (QuotientGroup.mk' N)) :
    hbarQuotEquiv N Hbar (QuotientGroup.mk h) = hbarPreimageHom N Hbar h := by
  have hsymm : (QuotientGroup.quotientMulEquivOfEq (hbarPreimageHom_ker N Hbar)).symm
      (QuotientGroup.mk h) = QuotientGroup.mk h := by
    apply (QuotientGroup.quotientMulEquivOfEq (hbarPreimageHom_ker N Hbar)).injective
    rw [MulEquiv.apply_symm_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rw [hbarQuotEquiv, MulEquiv.trans_apply, hsymm, QuotientGroup.quotientKerEquivOfSurjective,
    QuotientGroup.quotientKerEquivOfRightInverse_apply, QuotientGroup.kerLift_mk]

open Rep Representation in
/-- **Restriction↔fixed-point linear identification** `(res_H X)^N ≃ₗ X^N`, the
identity on underlying `X`-vectors: both are the submodule of `X`-vectors fixed
by `N` (using `N ≤ H`). Stated for a general coefficient ring `k` to avoid the
`ℤ`-module diamond on the invariants submodule. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — `(res_H X)^{N∩H} = X^N`
noncomputable def resInvLinearEquiv {k : Type} [CommRing k]
    (N : Subgroup Γ) [N.Normal] (X : Rep k Γ)
    (Hbar : Subgroup (Γ ⧸ N)) :
    invariants ((Rep.res (Hbar.comap (QuotientGroup.mk' N)).subtype X).ρ.comp
        (N.subgroupOf (Hbar.comap (QuotientGroup.mk' N))).subtype) ≃ₗ[k]
      invariants (X.ρ.comp N.subtype) where
  toFun x := ⟨x.val, by
    intro n
    have hnH : (n : Γ) ∈ Hbar.comap (QuotientGroup.mk' N) := N_le_comap_mk' N Hbar n.property
    exact x.property ⟨⟨(n : Γ), hnH⟩, Subgroup.mem_subgroupOf.mpr n.property⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y.val, by
    intro m
    have hmN : ((m.val : Hbar.comap (QuotientGroup.mk' N)) : Γ) ∈ N :=
      Subgroup.mem_subgroupOf.mp m.property
    exact y.property ⟨((m.val : Hbar.comap (QuotientGroup.mk' N)) : Γ), hmN⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Finite Γ] in
open Rep Representation in
@[simp]
theorem resInvLinearEquiv_apply_coe {k : Type} [CommRing k]
    (N : Subgroup Γ) [N.Normal] (X : Rep k Γ)
    (Hbar : Subgroup (Γ ⧸ N))
    (x : invariants ((Rep.res (Hbar.comap (QuotientGroup.mk' N)).subtype X).ρ.comp
        (N.subgroupOf (Hbar.comap (QuotientGroup.mk' N))).subtype)) :
    ((resInvLinearEquiv N X Hbar x : invariants (X.ρ.comp N.subtype)) : X) = x.val :=
  rfl

open Rep Representation in
/-- **Restriction↔fixed-point representation isomorphism.** Along the group iso
`(hbarQuotEquiv N Hbar).symm : ↥Hbar ≃* ↥H ⧸ (N.subgroupOf H)`, the module
`(res_H X)^N` (over `↥H/(N.subgroupOf H)`) is identified with `res_{Hbar}(X^N)`
(over `↥Hbar`). Identity on underlying `X`-vectors. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — `res_{Hbar}(X^N) ≅ (res_H X)^{N∩H}`
noncomputable def resFixedTransferIso {k : Type} [CommRing k]
    (N : Subgroup Γ) [N.Normal] (X : Rep k Γ)
    (Hbar : Subgroup (Γ ⧸ N)) :
    Rep.res (hbarQuotEquiv N Hbar).symm.toMonoidHom
        ((Rep.res (Hbar.comap (QuotientGroup.mk' N)).subtype X).quotientToInvariants
          (N.subgroupOf (Hbar.comap (QuotientGroup.mk' N))))
      ≅ Rep.res Hbar.subtype (Rep.quotientToInvariants X N) :=
  Rep.mkIso <| Representation.Equiv.mk (resInvLinearEquiv N X Hbar) <| by
    intro g
    ext x
    -- Represent `(hbarQuotEquiv N Hbar).symm g` as `mk h`, so that `↑g = mk' h`.
    obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective ((hbarQuotEquiv N Hbar).symm g)
    have hg : ((g : Hbar) : Γ ⧸ N) = QuotientGroup.mk' N (h : Γ) := by
      have hsg : hbarQuotEquiv N Hbar (QuotientGroup.mk h) = g := by
        rw [hh]; exact (hbarQuotEquiv N Hbar).apply_symm_apply g
      rw [hbarQuotEquiv_mk] at hsg
      have hval := congrArg (fun z : Hbar => (z : Γ ⧸ N)) hsg
      simpa [hbarPreimageHom] using hval.symm
    simp only [LinearMap.comp_apply, Rep.res_obj_ρ, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, ← hh, hg,
      QuotientGroup.mk'_apply,
      Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
      LinearMap.coe_restrict_apply]
    rfl

omit [Finite Γ] in
/-- **Quotient-iso transfer of the descent conclusion to the subgroup `Hbar ≤ Γ/N`.**

For `H := Hbar.comap (QuotientGroup.mk' N)` (so `N ≤ H ≤ Γ`, `N ⊴ H`, and the
induced `↥H/(N.subgroupOf H) ≅ ↥Hbar`), the two `Hbar`-cohomology groups
`Hⁿ(Hbar, res_{Hbar}(X^N))` and `Hⁿ(↥H/(N.subgroupOf H), (res_H X)^N)` are
identified along that group isomorphism together with the restriction↔fixed-point
commutation `res_{Hbar}(X^N) ≅ (res_H X)^N`.  So vanishing of the latter transfers
to vanishing of the former.  Proof deferred (the restriction↔fixed-point
commutation, the one genuinely fiddly step). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — `res_{Hbar}(Xᴺ) ≅ (res_H X)ᴺ` transfer
theorem isZero_res_fixedRep_of_isZero_quotient
    (N : Subgroup Γ) [N.Normal] (X : Rep.{0} ℤ Γ)
    (Hbar : Subgroup (Γ ⧸ N)) (n : ℕ)
    (h : Limits.IsZero (groupCohomology
      ((Rep.res (Hbar.comap (QuotientGroup.mk' N)).subtype X).quotientToInvariants
        (N.subgroupOf (Hbar.comap (QuotientGroup.mk' N)))) n)) :
    Limits.IsZero (groupCohomology (Rep.res Hbar.subtype (Rep.quotientToInvariants X N)) n) :=
  -- Transfer along the group iso `(hbarQuotEquiv).symm : ↥Hbar ≃* ↥H/(N∩H)` and the
  -- restriction↔fixed-point coefficient iso `resFixedTransferIso`.
  h.of_iso (TateCohomology.groupCohomologyIsoOfCompatiblePair
    (hbarQuotEquiv N Hbar).symm (resFixedTransferIso N X Hbar) n)

omit [Finite Γ] in
/-- **Finite-group descent of ordinary cohomological vanishing to the quotient**
(`-3-1-5-1`, Serre *Local Fields* IX).

If `X` is a `Γ`-module whose ordinary group cohomology `Hⁿ(H, X)` vanishes for
every subgroup `H ≤ Γ` and every degree `n ≥ 1` (i.e. `X` is cohomologically
trivial), then for the `N`-fixed module `X^N = Rep.quotientToInvariants X N` over `Γ/N` the
ordinary cohomology `Hⁿ(Hbar, X^N)` vanishes for every subgroup `Hbar ≤ Γ/N` and
every degree `n ≥ 1`.

This is the single genuinely-new mathematical content (the classical
inflation–restriction descent for a finite group): the surrounding
finiteness lemma reduces to it and discharges every other layer. Proof deferred
to `foundations-tate-hs-invariants-dimshift-3-1-5-1`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); triviality:sylow (2) — finite `Γ`
theorem isZero_groupCohomology_fixedRep_of
    (N : Subgroup Γ) [N.Normal] [Finite (Γ ⧸ N)] (X : Rep.{0} ℤ Γ)
    (hX : ∀ (H : Subgroup Γ) (n : ℕ), 0 < n →
      Limits.IsZero (groupCohomology (Rep.res H.subtype X) n))
    (Hbar : Subgroup (Γ ⧸ N)) (n : ℕ) (hn : 0 < n) :
    Limits.IsZero (groupCohomology (Rep.res Hbar.subtype (Rep.quotientToInvariants X N)) n) := by
  -- The intermediate subgroup `H = mk'⁻¹(Hbar)` with `N ≤ H ≤ Γ`, `N ⊴ H`,
  -- and induced `↥H/(N.subgroupOf H) ≅ ↥Hbar`.
  set H : Subgroup Γ := Hbar.comap (QuotientGroup.mk' N) with hH
  -- Full-quotient five-term descent over the finite group `↥H` with normal
  -- subgroup `N.subgroupOf H` and coefficient module `res_H X`:
  -- `Hⁿ(H, res_H X) = 0` (ambient coh-triviality at `H`) and `Hⁱ(N∩H, res_H X) = 0`
  -- (`isZero_groupCohomology_res_subgroupOf_of`) force `Hⁿ(↥H/(N.subgroupOf H), (res_H X)^N) = 0`.
  have hdesc : Limits.IsZero (groupCohomology
      ((Rep.res H.subtype X).quotientToInvariants (N.subgroupOf H)) n) :=
    isZero_groupCohomology_quotientToInvariants_of (N.subgroupOf H)
      (Rep.res H.subtype X) n hn (hX H n hn)
      (fun i _ _ => isZero_groupCohomology_res_subgroupOf_of N X hX H i (by omega))
  -- Transfer along the group iso `↥H/(N.subgroupOf H) ≅ ↥Hbar` and the
  -- restriction↔fixed-point commutation `res_{Hbar}(X^N) ≅ (res_H X)^N`.
  exact isZero_res_fixedRep_of_isZero_quotient N X Hbar n hdesc

variable [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup Γ]

/-- **Finiteness of the `N`-fixed Tate layer of a cohomologically-trivial
module.** For a finite group `Γ` (discrete topology), a normal subgroup `N ⊴ Γ`,
and a cohomologically trivial `Γ`-module `X`, the `N`-fixed layer
`Rep.quotientToInvariants X N` has finite Tate cohomology `Θⁱ(Γ/N, X^N)` in every degree `i`
(indeed the group is `0`).

The middle-term input of the faithful base case
`foundations-tate-hs-invariants-dimshift-3-1` for the `homIhomSes2` splitting
sequence, whose middle `Hom(A, C(γ))` is cohomologically trivial (via
`CFT.cohomologicallyTrivial_ihom_splittingModule`) but not induced. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); triviality:two-degree (Prop. 4.4);
-- tn:nakayama-tate (relative `N`-fixed layer, coh-trivial middle-term input of route B').
theorem finite_tateCohomology_fixedRep_of_cohomologicallyTrivial
    (N : Subgroup Γ) [N.Normal] [Finite (Γ ⧸ N)]
    (X : Rep.{0} ℤ Γ) (hX : groupCohomology.CohomologicallyTrivial X) (i : ℤ) :
    Finite ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants X N)) := by
  -- Ordinary cohomological vanishing of `X` over every subgroup of `Γ`, obtained
  -- from Tate-triviality (`triviality:two-degree`) and `Ĥⁿ ≅ Hⁿ` for `n ≥ 1`.
  have hTX : groupCohomology.TateTrivial X :=
    groupCohomology.tateTrivial_of_cohomologicallyTrivial X hX
  have hXord : ∀ (H : Subgroup Γ) (m : ℕ), 0 < m →
      Limits.IsZero (groupCohomology (Rep.res H.subtype X) m) := by
    intro H m hm
    let : Fintype ↥H := Fintype.ofFinite _
    have : NeZero m := ⟨hm.ne'⟩
    exact (hTX H (m : ℤ)).of_iso
      (TateCohomology.tateCohomologyIsoGroupCohomology (Rep.res H.subtype X) m).symm
  -- Discrete topology on the finite quotient `Γ/N`.
  let : TopologicalSpace (Γ ⧸ N) := ⊥
  have : DiscreteTopology (Γ ⧸ N) := ⟨rfl⟩
  have : IsTopologicalGroup (Γ ⧸ N) := inferInstance
  -- `Rep.quotientToInvariants X N` is cohomologically trivial over `Γ/N`: unfold the continuous
  -- predicate, translate to ordinary cohomology on each (finite) subgroup, and
  -- apply the descent `isZero_groupCohomology_fixedRep_of`.
  have hCT_XN : groupCohomology.CohomologicallyTrivial (Rep.quotientToInvariants X N) := by
    rw [groupCohomology.cohomologicallyTrivial_iff]
    refine ⟨fun a => isOpen_discrete _, fun Hbar _ n hn => ?_⟩
    let : Fintype ↥Hbar := Fintype.ofFinite _
    rw [ContinuousCohomology.isZero_continuousCohomology_discreteModel_iff]
    exact isZero_groupCohomology_fixedRep_of N X hXord Hbar n hn
  -- Two-degree criterion: cohomological triviality upgrades to Tate-triviality
  -- (all degrees, negative and zero included) over the finite `Γ/N`.
  have hTate : groupCohomology.TateTrivial (Rep.quotientToInvariants X N) :=
    (groupCohomology.cohomologicallyTrivial_iff_tateTrivial
        (Rep.quotientToInvariants X N)).mp hCT_XN
  -- Full-group Tate vanishing (`H = ⊤`), hence a subsingleton, hence finite.
  let : Fintype ↥(⊤ : Subgroup (Γ ⧸ N)) := Fintype.ofFinite _
  have hz : Limits.IsZero (tateCohomology (Rep.quotientToInvariants X N) i) :=
    (hTate ⊤ i).of_iso
      (TateCohomology.tateCohomologyResTopIso (Rep.quotientToInvariants X N) i).symm
  have : Subsingleton ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants X N)) :=
    ModuleCat.subsingleton_of_isZero hz
  exact Finite.of_subsingleton

end ClassFieldTheory
