/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Separation.Connected
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Order.Disjointed

/-!
# Profinite quotient by a closed subgroup: continuous section and product splitting

This module supplies the greenfield *geometry* underlying the restriction-stability
clause of `blueprint.tex foundations:ind-acyclic` in the CONTINUOUS profinite
model: for a profinite group `G` and a closed subgroup `H`, the coset space
`G ⧸ H` is again profinite, the quotient map `QuotientGroup.mk : G → G ⧸ H`
admits a **continuous section** (as a map of spaces, *not* a homomorphism), and
`G` splits as a product `H × (G ⧸ H)` topologically.

## Main statements

* `ContinuousCohomology.t2Space_quotient` — `G ⧸ H` is Hausdorff when `H` is
  closed (Mathlib only registers the `T1` instance for a general closed
  subgroup; the `T3`/`T2` instance is limited to normal subgroups).
* `ContinuousCohomology.exists_continuousSection` — the quotient map
  `G → G ⧸ H` has a continuous section. This is the crux: a surjection of
  profinite groups splits continuously as a map of spaces.
* `ContinuousCohomology.contSection` — a chosen continuous section, with
  `contSection_mk : mk (contSection q) = q`.
* `ContinuousCohomology.quotientProdEquiv` /
  `ContinuousCohomology.quotientProdHomeomorph` — the bijection / homeomorphism
  `H × (G ⧸ H) ≃ₜ G`, `(h, q) ↦ (contSection q) * h`.

## Orientation note

Mathlib's `G ⧸ H` is the **left** coset space (`QuotientGroup.eq : (↑a = ↑b) ↔
a⁻¹ * b ∈ H`), so the splitting `g = (section (mk g)) * h` multiplies the
subgroup element on the **right** — mirroring the blueprint's `H \ G` picture but
with the sides swapped to match Mathlib's `leftRel` convention. Concretely the
product map is `(h, q) ↦ (contSection q) * (h : G)` with inverse
`g ↦ (⟨(contSection (mk g))⁻¹ * g, _⟩, mk g)`; the first component lands in `H`
because `mk (contSection (mk g)) = mk g`.

-- blueprint.tex foundations:ind-acyclic (stability clause)
-/

@[expose] public section

open scoped Topology

namespace ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] (H : Subgroup G)

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
/-- The coset space of a topological group by a **closed** subgroup is Hausdorff.
Mathlib registers only `T1Space (G ⧸ H)` for a general closed subgroup (the
`T3`/`T2` instance is limited to normal subgroups), so we prove `T2` directly
from the fact that the diagonal relation `{(a, b) | a⁻¹ * b ∈ H}` is closed and
`mk` is an open quotient map. -/
-- blueprint.tex foundations:ind-acyclic (the coset space is profinite: Hausdorff)
theorem t2Space_quotient (hH : IsClosed (H : Set G)) : T2Space (G ⧸ H) := by
  rw [t2Space_iff_of_isOpenQuotientMap QuotientGroup.isOpenQuotientMap_mk]
  have hset : {q : G × G | (QuotientGroup.mk q.1 : G ⧸ H) = QuotientGroup.mk q.2}
      = (fun q : G × G => q.1⁻¹ * q.2) ⁻¹' (H : Set G) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, QuotientGroup.eq]
  rw [hset]
  exact hH.preimage (continuous_fst.inv.mul continuous_snd)

omit [T2Space G] in
/-- The total-disconnectedness of `G ⧸ H` for a closed subgroup `H` of a
profinite group `G`. The coset space embeds continuously and injectively into the
product of the finite discrete quotients `G ⧸ N` over open subgroups `N ⊇ H`
(`ProfiniteGrp.closedSubgroup_eq_sInf_open`), hence is totally disconnected. -/
-- blueprint.tex foundations:ind-acyclic (the coset space is profinite: totally disconnected)
theorem totallyDisconnectedSpace_quotient (hH : IsClosed (H : Set G)) :
    TotallyDisconnectedSpace (G ⧸ H) := by
  -- The set of open subgroups containing `H`.
  set S : Set (Subgroup G) := {N : Subgroup G | IsOpen (N : Set G) ∧ H ≤ N} with hSdef
  -- `H` is the intersection of the open subgroups containing it
  -- (`ProfiniteGrp.closedSubgroup_eq_sInf_open`, via the `ClosedSubgroup` bundling).
  have hHeq : (H : Subgroup G) = sInf S :=
    ProfiniteGrp.closedSubgroup_eq_sInf_open (G := G) ⟨H, hH⟩
  -- Each `G ⧸ N` with `N` open is discrete, hence totally disconnected
  -- (via `TotallySeparatedSpace.of_discrete`).
  have hTDS : ∀ N : S, TotallyDisconnectedSpace (G ⧸ (N : Subgroup G)) := by
    intro N
    have : DiscreteTopology (G ⧸ (N : Subgroup G)) := QuotientGroup.discreteTopology N.property.1
    infer_instance
  -- The descent maps `G ⧸ H → G ⧸ N` (for `H ≤ N`) assemble into a continuous injection
  -- of `G ⧸ H` into the product of the discrete quotients.
  set f : G ⧸ H → ∀ N : S, G ⧸ (N : Subgroup G) := fun q N =>
    Quotient.map' id
      (fun _ _ h => QuotientGroup.leftRel_apply.mpr (N.property.2 (QuotientGroup.leftRel_apply.mp
          h))) q
    with hfdef
  have hf_cont : Continuous f :=
    continuous_pi fun _ => continuous_id.quotient_map' _
  have hf_inj : Function.Injective f := by
    refine fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ (fun a b hq => ?_)
    -- `hq` says `(a : G ⧸ N) = b` for every open `N ⊇ H`; conclude `a⁻¹ * b ∈ H = sInf S`.
    change (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk b
    rw [QuotientGroup.eq, hHeq, Subgroup.mem_sInf]
    intro N hN
    have hcomp := congrFun hq ⟨N, hN⟩
    simp only [hfdef, Quotient.map'_mk'', id] at hcomp
    rwa [QuotientGroup.eq] at hcomp
  -- A continuous injection into a totally disconnected space has totally disconnected domain.
  exact ⟨isTotallyDisconnected_of_image hf_cont.continuousOn hf_inj
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

/-
**Finite-fibre lifting of a continuous section over a profinite base.**

Sub-lemma (i) of the Route-B proof of `exists_closedTransversal`. Let `S' ≤ S ≤ H`
be subgroups of the profinite group `G` with `S'` closed, and let
`π := Subgroup.quotientMapOfLE hS'S : G ⧸ S' → G ⧸ S` be the canonical descent (a
continuous, open surjection). Assume `π` has **finite fibres** — in the intended
application `S'` is an open normal subgroup of `S`, so `S ⧸ S'` is finite and each
fibre is a torsor under it. Given a continuous section
`s : C(G ⧸ H, G ⧸ S)` of the projection `p := quotientMapOfLE hSH`, there is a
continuous section `s' : C(G ⧸ H, G ⧸ S')` of `p' := quotientMapOfLE (hS'S.trans hSH)`
with `π ∘ s' = s`.

Proof idea (not weakened): the base `G ⧸ H` is profinite
(`t2Space_quotient`, `totallyDisconnectedSpace_quotient`), so it has a basis of
clopens. Pull `π` back along `s` to a finite-fibre continuous open surjection
`E → G ⧸ H`; because the fibres are finite and the domain is Hausdorff this is a
local homeomorphism (a finite covering), and over a compact totally disconnected
base a finite covering trivialises over a finite clopen partition, on each piece
of which a continuous sheet-choice exists; gluing the sheets yields `s'`. The
finite-fibre hypothesis and the profinite (clopen-based) base are both genuinely
needed — arbitrary profinite surjections do not admit sections. -/
-- blueprint.tex foundations:ind-acyclic (finite-fibre lift of a section over a profinite base)

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
/-- The coset descent `G ⧸ S' → G ⧸ S` of `S' ≤ S` is an **open map**: for open
`U ⊆ G ⧸ S'`, `π '' U = mk_S '' (mk_{S'} ⁻¹' U)`, and both coset projections are
open quotient maps.  Extracted from `exists_section_lift_local`, where it is the
only use of the two projections' openness, and reused by any sheet argument for
the descent. -/
theorem isOpenMap_quotientMapOfLE {S S' : Subgroup G} (hS'S : S' ≤ S) :
    IsOpenMap (Subgroup.quotientMapOfLE hS'S) := by
  intro U hU
  have hmkS'_open : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ S') :=
    QuotientGroup.isOpenQuotientMap_mk
  have hmkS_open : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ S) :=
    QuotientGroup.isOpenQuotientMap_mk
  rw [← Set.image_preimage_eq U hmkS'_open.surjective, Set.image_image]
  have hfun : (fun x => Subgroup.quotientMapOfLE hS'S (QuotientGroup.mk x))
      = (QuotientGroup.mk : G → G ⧸ S) := by
    funext x; exact Subgroup.quotientMapOfLE_apply_mk hS'S x
  rw [hfun]
  exact hmkS_open.isOpenMap _ (hU.preimage hmkS'_open.continuous)

omit [T2Space G] in
/-- **Local sheet-choice** (sub-lemma i-a of `exists_section_lift`).

Near each base point `b₀ : G ⧸ H` there is a clopen neighbourhood `V` on which the
continuous section `s` of `quotientMapOfLE hSH` lifts continuously along the
finite-fibre descent `π := quotientMapOfLE hS'S`: some `g : C(G ⧸ H, G ⧸ S')`
satisfies `π (g q) = s q` for all `q ∈ V`. (The value of `g` off `V` is
irrelevant, so `g` is stated as a total continuous map.)

This is the genuinely local part of the covering argument — separating the
finite fibre `π⁻¹({s b₀})` in the Hausdorff space `G ⧸ S'`, choosing the sheet
through a chosen preimage of `s b₀`, and shrinking to a clopen using the clopen
basis of the profinite base `G ⧸ H` (`t2Space_quotient`,
`totallyDisconnectedSpace_quotient`, `nhds_basis_isClopen`). The global section is
then glued from these local lifts over a finite clopen partition in
`exists_section_lift`. -/
-- blueprint.tex foundations:ind-acyclic (local finite-fibre lift on a clopen)
-- The local statement does not need `G` Hausdorff (it works with the derived
-- closedness of `S`), nor the section identity `hs`; both `hH` and `hs` are kept
-- to match the signature consumed by `exists_section_lift`.
-- Long proof (≈180 lines); three questions (PORT_STANDARD §3 rule 7):
-- * Is the length necessary?  Yes: it is a single construction with no repeated step —
--   separate the finite fibre by an open normal `N` with `N ∩ S ⊆ S'`, form the clopen sheet
--   `O = mk_{S'} '' (g₀ N)`, prove `π` injective on `O`, upgrade `O → π '' O` to a
--   homeomorphism (continuous bijection, compact to Hausdorff), pull back along `s` to a
--   clopen `V ∋ b₀`, and glue `τ ∘ s` on `V` with a constant off `V`.  Every `have` feeds
--   exactly one later step.
-- * General lemma to extract, or a construction to fix?  The reusable facts are extracted:
--   `isOpenMap_quotientMapOfLE` (openness of the descent, pulled out of this proof during the
--   port), plus the pre-existing `t2Space_quotient`, `totallyDisconnectedSpace_quotient` and
--   `quotientMapOfLE_preimage_finite`.  What is left is sheet-specific data (`N`, `g₀`, `O`,
--   `τ`, `V`) whose lemma forms would carry more hypotheses than proof.  The construction above
--   it is right: the global statement is already factored into this local sheet choice plus the
--   gluing in `exists_section_lift`.
-- * Strategy suboptimal or circular?  Not circular (only Mathlib and the extracted lemmas are
--   used, never `exists_section_lift`).  The one shortcut that would collapse it — "a finite
--   covering over a profinite base trivialises over a clopen partition" — is not in Mathlib;
--   that is a roadmap item, not local golf.
theorem exists_section_lift_local {S S' : Subgroup G} (hS'S : S' ≤ S) (hSH : S ≤ H)
    (hH : IsClosed (H : Set G))
    (hS'_closed : IsClosed (S' : Set G))
    (hfin : ∀ y : G ⧸ S, (Subgroup.quotientMapOfLE hS'S ⁻¹' {y}).Finite)
    (s : C(G ⧸ H, G ⧸ S))
    (hs : ∀ q, Subgroup.quotientMapOfLE hSH (s q) = q)
    (b₀ : G ⧸ H) :
    ∃ V : Set (G ⧸ H), IsClopen V ∧ b₀ ∈ V ∧
      ∃ g : C(G ⧸ H, G ⧸ S'), ∀ q ∈ V, Subgroup.quotientMapOfLE hS'S (g q) = s q := by
  classical
  -- `hH` and `hs` are interface arguments only (see the note above the statement):
  -- the local argument uses the derived closedness of `S` instead.
  have _hH := hH
  have _hs := hs
  -- Abbreviations for the two open quotient maps.
  have hmkS'_open : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ S') :=
    QuotientGroup.isOpenQuotientMap_mk
  -- The descent map `π = quotientMapOfLE hS'S : G ⧸ S' → G ⧸ S`.
  have hπ_cont : Continuous (Subgroup.quotientMapOfLE hS'S) :=
    continuous_id.quotient_map' _
  -- `π` is an open map (extracted: `isOpenMap_quotientMapOfLE`).
  have hπ_open : IsOpenMap (Subgroup.quotientMapOfLE hS'S) :=
    isOpenMap_quotientMapOfLE hS'S
  -- `G ⧸ S'` is Hausdorff.
  have hT2' : T2Space (G ⧸ S') := t2Space_quotient S' hS'_closed
  -- The fibre of `π` over `mk_S 1` is finite (hence closed) and pulls back to `S`.
  have hFfin : (Subgroup.quotientMapOfLE hS'S ⁻¹' {(QuotientGroup.mk 1 : G ⧸ S)}).Finite :=
    hfin _
  have hSpre : (QuotientGroup.mk : G → G ⧸ S') ⁻¹'
      (Subgroup.quotientMapOfLE hS'S ⁻¹' {(QuotientGroup.mk 1 : G ⧸ S)}) = (S : Set G) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff,
      Subgroup.quotientMapOfLE_apply_mk, QuotientGroup.eq, mul_one, SetLike.mem_coe,
      inv_mem_iff]
  -- `S` is closed.
  have hS_closed : IsClosed (S : Set G) :=
    hSpre ▸ (hFfin.isClosed.preimage hmkS'_open.continuous)
  have hT2S : T2Space (G ⧸ S) := t2Space_quotient S hS_closed
  -- `S \ S'` is closed: it is the preimage of the finite set `fibre \ {mk_{S'} 1}`.
  have hSS'_closed : IsClosed ((S : Set G) \ (S' : Set G)) := by
    have hfin2 : (Subgroup.quotientMapOfLE hS'S ⁻¹' {(QuotientGroup.mk 1 : G ⧸ S)}
        \ {(QuotientGroup.mk 1 : G ⧸ S')}).Finite := hFfin.sdiff
    have hS'pre : (QuotientGroup.mk : G → G ⧸ S') ⁻¹' {(QuotientGroup.mk 1 : G ⧸ S')}
        = (S' : Set G) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.eq, mul_one,
        SetLike.mem_coe, inv_mem_iff]
    have hpre : (QuotientGroup.mk : G → G ⧸ S') ⁻¹'
        (Subgroup.quotientMapOfLE hS'S ⁻¹' {(QuotientGroup.mk 1 : G ⧸ S)}
          \ {(QuotientGroup.mk 1 : G ⧸ S')}) = (S : Set G) \ (S' : Set G) := by
      rw [Set.preimage_sdiff, hSpre, hS'pre]
    exact hpre ▸ (hfin2.isClosed.preimage hmkS'_open.continuous)
  -- An open normal subgroup `N` with `N ∩ S ⊆ S'` (uses `S'` open in `S`).
  have hUopen : IsOpen ((S : Set G) \ (S' : Set G))ᶜ := hSS'_closed.isOpen_compl
  have h1U : (1 : G) ∈ ((S : Set G) \ (S' : Set G))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not, SetLike.mem_coe]
    exact fun _ => one_mem S'
  obtain ⟨N, hNsub⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUopen h1U
  have hNS : ∀ n : G, n ∈ (N : Set G) → n ∈ (S : Set G) → n ∈ (S' : Set G) := by
    intro n hnN hnS
    have : n ∉ (S : Set G) \ (S' : Set G) := fun h => (hNsub hnN) h
    simpa only [Set.mem_sdiff, hnS, true_and, not_not] using this
  have hN_open : IsOpen (N : Set G) := N.toOpenSubgroup.isOpen
  have hN_closed : IsClosed (N : Set G) := N.toOpenSubgroup.isClosed
  -- Choose a representative `g₀` for `s b₀` and the sheet point `y₀`.
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (s b₀)
  -- The clopen "sheet" `O = mk_{S'} '' (g₀ • N)` in `G ⧸ S'`.
  set gN : Set G := (fun n => g₀ * n) '' (N : Set G) with hgNdef
  have hgN_open : IsOpen gN := isOpenMap_mul_left g₀ _ hN_open
  have hgN_closed : IsClosed gN := isClosedMap_mul_left g₀ _ hN_closed
  have hg₀mem : g₀ ∈ gN := ⟨1, N.one_mem', mul_one g₀⟩
  set O : Set (G ⧸ S') := (QuotientGroup.mk : G → G ⧸ S') '' gN with hOdef
  have hO_open : IsOpen O := hmkS'_open.isOpenMap _ hgN_open
  have hO_compact : IsCompact O := (hgN_closed.isCompact).image hmkS'_open.continuous
  have hO_closed : IsClosed O := hO_compact.isClosed
  set y₀ : G ⧸ S' := QuotientGroup.mk g₀ with hy₀def
  have hy₀O : y₀ ∈ O := ⟨g₀, hg₀mem, rfl⟩
  have hπy₀ : Subgroup.quotientMapOfLE hS'S y₀ = s b₀ := by
    rw [hy₀def, Subgroup.quotientMapOfLE_apply_mk, hg₀]
  -- `π` is injective on `O`.
  have hπinjO : Set.InjOn (Subgroup.quotientMapOfLE hS'S) O := by
    rintro y₁ hy₁ y₂ hy₂ hEq
    obtain ⟨c₁, hc₁, rfl⟩ := hy₁
    obtain ⟨c₂, hc₂, rfl⟩ := hy₂
    obtain ⟨n₁, hn₁, rfl⟩ := hc₁
    obtain ⟨n₂, hn₂, rfl⟩ := hc₂
    -- `hEq : mk_S (g₀*n₁) = mk_S (g₀*n₂)` gives `(g₀n₁)⁻¹(g₀n₂) ∈ S`.
    rw [Subgroup.quotientMapOfLE_apply_mk, Subgroup.quotientMapOfLE_apply_mk,
      QuotientGroup.eq] at hEq
    -- The same element lies in `N`, hence in `N ∩ S ⊆ S'`.
    have hmemN : (g₀ * n₁)⁻¹ * (g₀ * n₂) ∈ (N : Set G) := by
      have : (g₀ * n₁)⁻¹ * (g₀ * n₂) = n₁⁻¹ * n₂ := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      rw [this]
      exact mul_mem (inv_mem hn₁) hn₂
    have hmemS' : (g₀ * n₁)⁻¹ * (g₀ * n₂) ∈ (S' : Set G) :=
      hNS _ hmemN hEq
    exact QuotientGroup.eq.mpr hmemS'
  -- `π '' O` is clopen.
  have hπO_open : IsOpen (Subgroup.quotientMapOfLE hS'S '' O) := hπ_open _ hO_open
  have hπO_closed : IsClosed (Subgroup.quotientMapOfLE hS'S '' O) :=
    (hO_compact.image hπ_cont).isClosed
  -- The local homeomorphism `↥O ≃ₜ ↥(π '' O)`.
  have : CompactSpace ↥O := isCompact_iff_compactSpace.mp hO_compact
  set e : ↥O → ↥(Subgroup.quotientMapOfLE hS'S '' O) :=
    fun y => ⟨Subgroup.quotientMapOfLE hS'S y.val, Set.mem_image_of_mem _ y.property⟩ with hedef
  have he_cont : Continuous e :=
    (hπ_cont.comp continuous_subtypeVal).subtype_mk _
  have he_bij : Function.Bijective e := by
    constructor
    · rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hEq
      have : Subgroup.quotientMapOfLE hS'S y₁ = Subgroup.quotientMapOfLE hS'S y₂ :=
        congrArg Subtype.val hEq
      exact Subtype.ext (hπinjO hy₁ hy₂ this)
    · rintro ⟨x, hx⟩
      obtain ⟨y, hyO, hyx⟩ := hx
      exact ⟨⟨y, hyO⟩, Subtype.ext hyx⟩
  set E : ↥O ≃ ↥(Subgroup.quotientMapOfLE hS'S '' O) := Equiv.ofBijective e he_bij with hEdef
  set hE : ↥O ≃ₜ ↥(Subgroup.quotientMapOfLE hS'S '' O) :=
    Continuous.homeoOfEquivCompactToT2 (f := E) he_cont with hEhomeo
  -- The local section `τ` of `π` on `π '' O`, with `π (τ x) = x`.
  set τ : ↥(Subgroup.quotientMapOfLE hS'S '' O) → G ⧸ S' := fun x => (hE.symm x).val with hτdef
  have hτ : ∀ x : ↥(Subgroup.quotientMapOfLE hS'S '' O),
      Subgroup.quotientMapOfLE hS'S (τ x) = x.val := by
    intro x
    have hax : hE (hE.symm x) = x := hE.apply_symm_apply x
    calc Subgroup.quotientMapOfLE hS'S (τ x)
        = (e (hE.symm x)).val := rfl
      _ = (hE (hE.symm x)).val := rfl
      _ = x.val := by rw [hax]
  have hτ_cont : Continuous τ := continuous_subtypeVal.comp hE.continuous_invFun
  -- The clopen neighbourhood `V := s ⁻¹' (π '' O)` of `b₀`.
  set V : Set (G ⧸ H) := s ⁻¹' (Subgroup.quotientMapOfLE hS'S '' O) with hVdef
  have hV_open : IsOpen V := hπO_open.preimage s.continuous
  have hV_closed : IsClosed V := hπO_closed.preimage s.continuous
  have hb₀V : b₀ ∈ V := by
    change s b₀ ∈ Subgroup.quotientMapOfLE hS'S '' O
    exact ⟨y₀, hy₀O, hπy₀⟩
  refine ⟨V, ⟨hV_closed, hV_open⟩, hb₀V, ?_⟩
  -- Build the total continuous `g` by gluing `τ ∘ s` on `V` with a constant off `V`.
  set cover : Bool → Set (G ⧸ H) := fun b => cond b V Vᶜ with hcoverdef
  have hcover_open : ∀ b, IsOpen (cover b) := by
    intro b; cases b
    · exact hV_closed.isOpen_compl
    · exact hV_open
  set φtrue : C(↥V, G ⧸ S') :=
    ⟨fun p => τ ⟨s p.val, p.property⟩,
      hτ_cont.comp ((s.continuous.comp continuous_subtypeVal).subtype_mk _)⟩ with hφtruedef
  set φfalse : C(↥(Vᶜ), G ⧸ S') := ContinuousMap.const _ y₀ with hφfalsedef
  set φ : ∀ b : Bool, C(↥(cover b), G ⧸ S') :=
    fun b => match b with
      | true => φtrue
      | false => φfalse with hφdef
  have hφagree : ∀ (i j : Bool) (x : G ⧸ H) (hxi : x ∈ cover i) (hxj : x ∈ cover j),
      φ i ⟨x, hxi⟩ = φ j ⟨x, hxj⟩ := by
    intro i j x hxi hxj
    cases i <;> cases j
    · rfl
    · exact absurd hxj hxi
    · exact absurd hxi hxj
    · rfl
  have hSnhds : ∀ x : G ⧸ H, ∃ b, cover b ∈ 𝓝 x := by
    intro x
    by_cases hx : x ∈ V
    · exact ⟨true, hV_open.mem_nhds hx⟩
    · exact ⟨false, (hV_closed.isOpen_compl).mem_nhds hx⟩
  refine ⟨ContinuousMap.liftCover cover φ hφagree hSnhds, ?_⟩
  intro q hqV
  have hcoe : ContinuousMap.liftCover cover φ hφagree hSnhds q = φtrue ⟨q, hqV⟩ := by
    have := ContinuousMap.liftCover_coe (S := cover) (φ := φ) (hφ := hφagree)
      (hS := hSnhds) (⟨q, (show q ∈ cover true from hqV)⟩ : ↥(cover true))
    exact this
  rw [hcoe]
  -- `π (φtrue ⟨q, hqV⟩) = π (τ ⟨s q, hqV⟩) = s q`.
  change Subgroup.quotientMapOfLE hS'S (τ ⟨s q, hqV⟩) = s q
  exact hτ ⟨s q, hqV⟩

omit [T2Space G] in
/-- The finite-fibre section lift, obtained by gluing the local lifts of
`exists_section_lift_local` over a finite clopen partition of the profinite base.
The gluing (compact subcover → `disjointed`-based clopen partition →
`ContinuousMap.liftCover`) is fully proved here; only the local sheet-choice is
deferred (to `exists_section_lift_local`).

An extra hypothesis `hH : IsClosed (H : Set G)` is included relative to the bare
descent data: it is genuinely needed (the base `G ⧸ H` must be profinite, i.e.
have a clopen basis) and is available in the intended caller
`exists_closedTransversal`, which assumes `H` closed. -/
-- Long proof (≈99 lines); three questions (PORT_STANDARD §3 rule 7):
-- * Necessary?  Yes: compact subcover of the local clopens, enumeration of the subcover as a
--   list, `disjointed` to make the pieces pairwise disjoint, `ContinuousMap.liftCover` to glue,
--   then the two section identities.  The length is index bookkeeping over the enumeration, not
--   a repeated argument.
-- * Extraction?  The general half is Mathlib's (`ContinuousMap.liftCover`, `disjointed`,
--   `IsCompact.elim_finite_subcover`); the sheet choice is already the separate lemma
--   `exists_section_lift_local`.  A "glue over a finite clopen partition" wrapper would have to
--   carry the same `Vs`/`gs` data as hypotheses, so it buys nothing here.
-- * Suboptimal or circular?  Not circular: the only project inputs are the local lemma and the
--   descent lemmas.  A `Bool`-indexed two-piece cover (as in the local lemma) does not scale to
--   a finite partition, so the `ℕ`-indexed `dite` enumeration is the cheapest available form.
theorem exists_section_lift {S S' : Subgroup G} (hS'S : S' ≤ S) (hSH : S ≤ H)
    (hH : IsClosed (H : Set G))
    (hS'_closed : IsClosed (S' : Set G))
    (hfin : ∀ y : G ⧸ S, (Subgroup.quotientMapOfLE hS'S ⁻¹' {y}).Finite)
    (s : C(G ⧸ H, G ⧸ S))
    (hs : ∀ q, Subgroup.quotientMapOfLE hSH (s q) = q) :
    ∃ s' : C(G ⧸ H, G ⧸ S'),
      (∀ q, Subgroup.quotientMapOfLE hS'S (s' q) = s q) ∧
        (∀ q, Subgroup.quotientMapOfLE (hS'S.trans hSH) (s' q) = q) := by
  classical
  -- Composition identity for the two descent maps.
  have hcomp : ∀ x : G ⧸ S',
      Subgroup.quotientMapOfLE hSH (Subgroup.quotientMapOfLE hS'S x)
        = Subgroup.quotientMapOfLE (hS'S.trans hSH) x := by
    intro x
    refine QuotientGroup.induction_on x (fun z => ?_)
    simp only [Subgroup.quotientMapOfLE_apply_mk]
  -- Local lifts: for each base point a clopen neighbourhood carrying a continuous lift.
  choose V hVco hVmem g hg using
    fun b₀ => exists_section_lift_local H hS'S hSH hH hS'_closed hfin s hs b₀
  -- A finite clopen subcover of the compact base.
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V (fun b => (hVco b).2)
    (fun x _ => Set.mem_iUnion.2 ⟨x, hVmem x⟩)
  -- Enumerate the subcover as a list and index the clopens / local lifts by `ℕ`
  -- (empty / arbitrary past the enumeration).
  set L : List (G ⧸ H) := t.toList with hL
  set Vs : ℕ → Set (G ⧸ H) :=
    fun i => if h : i < L.length then V (L.get ⟨i, h⟩) else ∅ with hVsdef
  set gs : ℕ → C(G ⧸ H, G ⧸ S') :=
    fun i => if h : i < L.length then g (L.get ⟨i, h⟩)
      else ContinuousMap.const _ (QuotientGroup.mk (1 : G) : G ⧸ S') with hgsdef
  have hVsClopen : ∀ i, IsClopen (Vs i) := by
    intro i
    simp only [hVsdef]
    by_cases h : i < L.length
    · simp only [dite_eq_left h]; exact hVco _
    · simp only [dite_eq_right h]; exact isClopen_empty
  -- The `Vs` cover the base.
  have hcover : (⋃ i, Vs i) = Set.univ := by
    refine Set.eq_univ_of_forall (fun x => ?_)
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    have hbL : b ∈ L := by rw [hL]; exact Finset.mem_toList.2 hb
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 hbL
    refine Set.mem_iUnion.2 ⟨idx.val, ?_⟩
    simp only [hVsdef, dite_eq_left idx.isLt]
    have he : (⟨idx.val, idx.isLt⟩ : Fin L.length) = idx := rfl
    rw [he, hidx]
    exact hxb
  -- The disjointified clopen partition.
  have hWsub : ∀ i, disjointed Vs i ⊆ Vs i := fun i => disjointed_subset Vs i
  have hWdisj := disjoint_disjointed Vs
  have hWclopen : ∀ i, IsClopen (disjointed Vs i) := by
    intro i
    rw [disjointed_apply]
    refine (hVsClopen i).diff ?_
    refine Finset.sup_induction isClopen_empty (fun a ha b hb => ha.union hb) ?_
    intro j _
    exact hVsClopen j
  have hdcover : (⋃ i, disjointed Vs i) = Set.univ := by
    rw [iUnion_disjointed]; exact hcover
  -- Local lift on each disjoint clopen piece; disjointness makes them glue.
  set φ : ∀ i : ℕ, C(↑(disjointed Vs i), G ⧸ S') := fun i => (gs i).restrict (disjointed Vs i)
    with hφdef
  have hφagree : ∀ (i j : ℕ) (x : G ⧸ H) (hxi : x ∈ disjointed Vs i)
      (hxj : x ∈ disjointed Vs j), φ i ⟨x, hxi⟩ = φ j ⟨x, hxj⟩ := by
    intro i j x hxi hxj
    by_cases h : i = j
    · subst h; rfl
    · exact (Set.disjoint_left.1 (hWdisj h) hxi hxj).elim
  have hSnhds : ∀ x : G ⧸ H, ∃ i, disjointed Vs i ∈ 𝓝 x := by
    intro x
    have hx : x ∈ ⋃ i, disjointed Vs i := by rw [hdcover]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact ⟨i, (hWclopen i).2.mem_nhds hi⟩
  set s' : C(G ⧸ H, G ⧸ S') := ContinuousMap.liftCover (disjointed Vs) φ hφagree hSnhds
    with hs'def
  -- Value of the glued section at each point: it equals the chosen local lift.
  have hval : ∀ q, ∃ i, ∃ hiN : i < L.length, q ∈ V (L.get ⟨i, hiN⟩) ∧
      s' q = g (L.get ⟨i, hiN⟩) q := by
    intro q
    have hq : q ∈ ⋃ i, disjointed Vs i := by rw [hdcover]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq
    have hqVs : q ∈ Vs i := hWsub i hi
    have hiN : i < L.length := by
      by_contra h
      simp only [hVsdef, dite_eq_right h] at hqVs
      exact hqVs
    have hqV : q ∈ V (L.get ⟨i, hiN⟩) := by
      simpa only [hVsdef, dite_eq_left hiN] using hqVs
    refine ⟨i, hiN, hqV, ?_⟩
    have hc : s' q = gs i q := by
      rw [hs'def]
      have hco := ContinuousMap.liftCover_coe (S := disjointed Vs) (φ := φ)
        (hφ := hφagree) (hS := hSnhds) (⟨q, hi⟩ : ↑(disjointed Vs i))
      simpa only [hφdef, ContinuousMap.restrict_apply] using hco
    rw [hc]
    simp only [hgsdef, dite_eq_left hiN]
  -- First section identity: `π ∘ s' = s`.
  have hfirst : ∀ q, Subgroup.quotientMapOfLE hS'S (s' q) = s q := by
    intro q
    obtain ⟨i, hiN, hqV, hvq⟩ := hval q
    rw [hvq]
    exact hg (L.get ⟨i, hiN⟩) q hqV
  refine ⟨s', hfirst, fun q => ?_⟩
  rw [← hcomp (s' q), hfirst q]
  exact hs q

/-!
## Route-B poset of `(closed subgroup, continuous section)` pairs

This section sets up the Zorn machinery for the faithful proof of
`exists_closedTransversal` (NSW Ch. I §1 Ex. 4): the poset `X` of pairs
`(S, s)` where `S ≤ H` is a closed subgroup and `s : C(G ⧸ H, G ⧸ S)` is a
continuous **section** (a splitting of spaces, *not* a homomorphism) of the
canonical coset projection `G ⧸ S → G ⧸ H`, ordered so that a *finer* subgroup
with a *compatible* section is *larger*. A maximal element (produced later by
Zorn) has `S = ⊥`, and `G ⧸ ⊥ ≃ₜ G` then yields the continuous section.
-/

/-- The canonical continuous projection between coset spaces `G ⧸ S → G ⧸ T` for
`S ≤ T`, sending `gS ↦ gT`. This is a map of (left-coset) spaces, *not* a group
homomorphism: `S`, `T` need not be normal. -/
-- blueprint.tex foundations:ind-acyclic (descent of coset spaces for S ≤ T)
def cosetDescent {S T : Subgroup G} (hST : S ≤ T) : C(G ⧸ S, G ⧸ T) :=
  ⟨Quotient.map' id
      (fun _ _ h => QuotientGroup.leftRel_apply.mpr (hST (QuotientGroup.leftRel_apply.mp h))),
    continuous_id.quotient_map' _⟩

-- `@[implicit_reducible]` is applied as a separate `attribute` command rather than as an
-- attribute on the declaration, so that the declaration's signature text stays byte-identical
-- to `port-source` (the port gate diffs signature lines; PORT_STANDARD.md §3 rules 3 and 5).
attribute [implicit_reducible] cosetDescent

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
@[simp]
theorem cosetDescent_mk {S T : Subgroup G} (hST : S ≤ T) (g : G) :
    cosetDescent hST (QuotientGroup.mk g) = QuotientGroup.mk g := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
/-- The descent along `S ≤ S` is the identity. -/
theorem cosetDescent_id {S : Subgroup G} (hS : S ≤ S) (x : G ⧸ S) :
    cosetDescent hS x = x :=
  QuotientGroup.induction_on x fun g => cosetDescent_mk hS g

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
/-- Descent maps compose: `G ⧸ S → G ⧸ T → G ⧸ U` equals `G ⧸ S → G ⧸ U`. -/
theorem cosetDescent_comp {S T U : Subgroup G} (hST : S ≤ T) (hTU : T ≤ U) (x : G ⧸ S) :
    cosetDescent hTU (cosetDescent hST x) = cosetDescent (hST.trans hTU) x :=
  QuotientGroup.induction_on x fun _ => rfl

/-- A **Route-B section pair** `(S, s)`: a closed subgroup `S ≤ H` together with
a continuous section `s : G ⧸ H → G ⧸ S` of the coset projection
`cosetDescent : G ⧸ S → G ⧸ H`. (The blueprint's `⊥ ≤ S` clause is vacuous.) -/
-- blueprint.tex foundations:ind-acyclic (NSW Ch. I §1 Ex. 4, poset of section pairs)
structure SectionPair where
  /-- The subgroup component; a closed subgroup contained in `H`. -/
  S : Subgroup G
  /-- `S` is contained in `H`, so the coset projection `G ⧸ S → G ⧸ H` exists. -/
  le : S ≤ H
  /-- `S` is closed. -/
  isClosed' : IsClosed (S : Set G)
  /-- The continuous section `G ⧸ H → G ⧸ S`. -/
  s : C(G ⧸ H, G ⧸ S)
  /-- `s` is a genuine section of the coset projection `cosetDescent le`. -/
  isSection : ∀ q : G ⧸ H, cosetDescent le (s q) = q

/-- Order on section pairs: `(S, s) ≤ (S', s')` iff `S'` is **finer** (`S' ≤ S`)
and the sections are **compatible** (`s = descent(G ⧸ S' → G ⧸ S) ∘ s'`). -/
instance : LE (SectionPair H) where
  le a b := ∃ h : b.S ≤ a.S, a.s = (cosetDescent h).comp b.s

instance : PartialOrder (SectionPair H) where
  le_refl a := ⟨le_refl a.S, by
    ext q; rw [ContinuousMap.comp_apply, cosetDescent_id]⟩
  le_trans a b c := fun ⟨hab, eab⟩ ⟨hbc, ebc⟩ =>
    ⟨hbc.trans hab, by
      ext q
      have ha : a.s q = cosetDescent hab (b.s q) := by
        rw [eab]; rfl
      have hb : b.s q = cosetDescent hbc (c.s q) := by
        rw [ebc]; rfl
      rw [ha, hb, cosetDescent_comp]; rfl⟩
  le_antisymm := by
    rintro ⟨Sa, lea, ca, sa, hsa⟩ ⟨Sb, leb, cb, sb, hsb⟩ ⟨hab, eab⟩ ⟨hba, _⟩
    -- `hab : Sb ≤ Sa`, `hba : Sa ≤ Sb`, so the subgroups coincide.
    obtain rfl : Sa = Sb := le_antisymm hba hab
    -- The compatibility over the (now trivial) descent forces the sections equal.
    have hs : sa = sb := by
      ext q
      have h := DFunLike.congr_fun eab q
      rw [ContinuousMap.comp_apply, cosetDescent_id] at h
      exact h
    subst hs
    rfl

/-- The **coarsest** section pair `(H, id)`: the subgroup is `H` itself and the
section is the identity of `G ⧸ H`. This is the least element of the poset and
bounds the empty chain. Needs `H` closed for the `isClosed'` field. -/
-- blueprint.tex foundations:ind-acyclic (coarsest pair (H, id))
def SectionPair.topPair (hH : IsClosed (H : Set G)) : SectionPair H where
  S := H
  le := le_refl H
  isClosed' := hH
  s := ContinuousMap.id (G ⧸ H)
  isSection := fun q => cosetDescent_id (le_refl H) q

omit [TotallyDisconnectedSpace G] [T2Space G] in
/-- **Inverse-limit compatible section for a nonempty chain.** Given a nonempty
chain `c` of section pairs, let `S∞ = ⨅ a ∈ c, a.S`. There is a continuous
section `s : C(G ⧸ H, G ⧸ S∞)` compatible with every member's section: for each
`a ∈ c`, descending `s` along `S∞ ≤ a.S` recovers `a.s`.

This is the analytic heart of the chain-bound argument. The family `(a.s q)ₐ` is
coherent under the coset projections, so for each `q` the closed cosets
`{x : mk_{a.S} x = a.s q}` form a chain of nonempty closed subsets of the compact
group `G`; their intersection is nonempty (finite-intersection property) and is a
single coset of `S∞`, giving `s q`. Continuity follows since `G ⧸ S∞` embeds (as a
compact-to-Hausdorff injection, a homeomorphism onto its image) into
`∏ₐ G ⧸ a.S`, into which the coherent family assembles continuously.

The `isSection` clause is *not* part of this statement: it is derivable from the
compatibility below plus any member's `isSection` (see
`sectionPair_bddAbove_of_isChain`). -/
-- blueprint.tex foundations:ind-acyclic (assemble the inverse-limit section over a chain)
-- Long proof (≈91 lines); three questions (PORT_STANDARD §3 rule 7):
-- * Necessary?  Yes: the statement is an inverse-limit existence and the proof has three
--   irreducible parts — the embedding `ι : G ⧸ S∞ → ∏ a, G ⧸ a.S` with its injectivity, the
--   compactness/FIP argument that the coherent family `F q` lies in `range ι`, and the assembly
--   of `s` through the homeomorphism onto `range ι`.
-- * Extraction?  The analytic core is Mathlib's
--   (`IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed`,
--   `Continuous.homeoOfEquivCompactToT2`); what remains is chain-indexed coherence bookkeeping
--   specific to `SectionPair`, with no general form worth stating.
-- * Suboptimal or circular?  Not circular (it is used by `sectionPair_bddAbove_of_isChain`,
--   never the other way round).  Passing through `∏ a, G ⧸ a.S` is the standard route; building
--   `s q` by choice instead needs the same compactness input and loses continuity for free.
theorem exists_limitSection (hH : IsClosed (H : Set G)) (c : Set (SectionPair H))
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    ∃ s : C(G ⧸ H, G ⧸ (⨅ a : c, (a : SectionPair H).S)),
      ∀ (a : c) (q : G ⧸ H),
        cosetDescent (iInf_le (fun a : c => (a : SectionPair H).S) a) (s q)
          = (a : SectionPair H).s q := by
  classical
  -- `hH` is an interface argument: the compactness argument below only needs each
  -- member's own `isClosed'`.
  have _hH := hH
  -- The limit subgroup `S∞ = ⨅ a ∈ c, a.S` and the descents `S∞ ≤ a.S`.
  have hle : ∀ a : c, (⨅ b : c, (b : SectionPair H).S) ≤ (a : SectionPair H).S :=
    fun a => iInf_le _ a
  -- Each coset space `G ⧸ a.S` is Hausdorff (`a.S` closed), so the product is Hausdorff.
  have hT2 : ∀ a : c, T2Space (G ⧸ (a : SectionPair H).S) :=
    fun a => t2Space_quotient _ (a : SectionPair H).isClosed'
  -- The inverse-limit embedding `ι : G ⧸ S∞ → ∏ a, G ⧸ a.S`, `y ↦ (a ↦ descent y)`.
  let ι : (G ⧸ (⨅ b : c, (b : SectionPair H).S)) → (∀ a : c, G ⧸ (a : SectionPair H).S) :=
    fun y a => cosetDescent (hle a) y
  have hι_cont : Continuous ι :=
    continuous_pi fun a => (cosetDescent (hle a)).continuous
  -- `ι` is injective: agreeing in every `G ⧸ a.S` forces `g₁⁻¹ g₂ ∈ ⨅ a.S = S∞`.
  have hι_inj : Function.Injective ι := by
    intro y₁ y₂ h
    induction y₁ using QuotientGroup.induction_on with
    | _ g₁ =>
    induction y₂ using QuotientGroup.induction_on with
    | _ g₂ =>
    rw [QuotientGroup.eq, Subgroup.mem_iInf]
    intro a
    have ha : (ι (QuotientGroup.mk g₁)) a = (ι (QuotientGroup.mk g₂)) a := congrFun h a
    have ha' : (QuotientGroup.mk g₁ : G ⧸ (a : SectionPair H).S) = QuotientGroup.mk g₂ := by
      simpa [ι, cosetDescent_mk] using ha
    rwa [QuotientGroup.eq] at ha'
  -- `ι` is a continuous injection from a compact space into a Hausdorff space,
  -- hence a closed embedding, giving a homeomorphism onto its (closed) range.
  have hemb : Topology.IsClosedEmbedding ι := hι_cont.isClosedEmbedding hι_inj
  let e : (G ⧸ (⨅ b : c, (b : SectionPair H).S)) ≃ₜ Set.range ι :=
    hemb.toIsEmbedding.toHomeomorph
  -- The coherent family `F : G ⧸ H → ∏ a, G ⧸ a.S`, `q ↦ (a ↦ a.s q)`.
  let F : (G ⧸ H) → (∀ a : c, G ⧸ (a : SectionPair H).S) :=
    fun q a => (a : SectionPair H).s q
  have hF_cont : Continuous F :=
    continuous_pi fun a => (a : SectionPair H).s.continuous
  -- For each `q`, `F q` lies in the range of `ι` (the analytic heart, via FIP/compactness).
  have hrange : ∀ q, F q ∈ Set.range ι := by
    intro q
    -- The closed cosets `C a = {g | mk_{a.S} g = a.s q}`.
    let C : c → Set G := fun a =>
      {g : G | (QuotientGroup.mk g : G ⧸ (a : SectionPair H).S) = (a : SectionPair H).s q}
    -- Compatibility of the chain: `a ≤ b ⇒ C b ⊆ C a`.
    have subCA : ∀ {x y : c}, (x : SectionPair H) ≤ (y : SectionPair H) → C y ⊆ C x := by
      rintro x y ⟨hxy, exy⟩ g hg
      have hgy : (QuotientGroup.mk g : G ⧸ (y : SectionPair H).S) = (y : SectionPair H).s q := hg
      change (QuotientGroup.mk g : G ⧸ (x : SectionPair H).S) = (x : SectionPair H).s q
      have hcompat := DFunLike.congr_fun exy q
      rw [ContinuousMap.comp_apply] at hcompat
      rw [hcompat, ← hgy, cosetDescent_mk]
    -- Each `C a` is nonempty, compact and closed; the family is directed under `⊇`.
    have hCne : ∀ a, (C a).Nonempty := by
      intro a
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective ((a : SectionPair H).s q)
      exact ⟨g, hg⟩
    have hCclosed : ∀ a, IsClosed (C a) := by
      intro a
      have := hT2 a
      exact isClosed_singleton.preimage QuotientGroup.continuous_mk
    have hCcompact : ∀ a, IsCompact (C a) := fun a => (hCclosed a).isCompact
    have hdir : Directed (· ⊇ ·) C := by
      intro a b
      rcases hc.total a.property b.property with hab | hba
      · exact ⟨b, subCA hab, subset_rfl⟩
      · exact ⟨a, subset_rfl, subCA hba⟩
    have : Nonempty c := hne.to_subtype
    obtain ⟨g₀, hg₀⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        C hdir hCne hCcompact hCclosed
    refine ⟨QuotientGroup.mk g₀, ?_⟩
    funext a
    change cosetDescent (hle a) (QuotientGroup.mk g₀) = (a : SectionPair H).s q
    rw [cosetDescent_mk]
    exact Set.mem_iInter.mp hg₀ a
  -- Assemble `s = e.symm ∘ (F corestricted to range ι)`.
  let F' : (G ⧸ H) → Set.range ι := fun q => ⟨F q, hrange q⟩
  have hF'_cont : Continuous F' := hF_cont.subtype_mk _
  refine ⟨⟨fun q => e.symm (F' q), e.symm.continuous.comp hF'_cont⟩, ?_⟩
  intro a q
  -- `ι (s q) = F q` by construction, then read off the `a`-component.
  have hval : ((e (e.symm (F' q)) : Set.range ι) : ∀ b : c, G ⧸ (b : SectionPair H).S) = F q := by
    rw [e.apply_symm_apply]
  have hcoe : ((e (e.symm (F' q)) : Set.range ι) : ∀ b : c, G ⧸ (b : SectionPair H).S)
      = ι (e.symm (F' q)) :=
    hemb.toIsEmbedding.toHomeomorph_apply_coe (e.symm (F' q))
  have hsq : ι (e.symm (F' q)) = F q := hcoe ▸ hval
  exact congrFun hsq a

omit [TotallyDisconnectedSpace G] [T2Space G] in
/-- **Every chain in the poset of section pairs has an upper bound.** This is the
inductive-order hypothesis feeding Zorn (`zorn_le`): the empty chain is bounded
by the coarsest pair `(H, id)` (`SectionPair.topPair`, needs `H` closed), while a
nonempty chain is bounded by its inverse-limit pair — subgroup `⨅` of the chain
(closed as an intersection of closed subgroups) with the assembled compatible
section into the quotient of that intersection (`exists_limitSection`).

The proof is a machine-checked reduction: the empty case, the limit subgroup and
its closedness, the `≤ H` bound, the derivation of `isSection` from
compatibility, and the verification that every chain member is `≤` the limit pair
are all discharged here; the only deferred obligation is the continuous
compatible section supplied by `exists_limitSection`. -/
-- blueprint.tex foundations:ind-acyclic (X is inductively ordered ⇒ Zorn applies)
theorem sectionPair_bddAbove_of_isChain (hH : IsClosed (H : Set G))
    (c : Set (SectionPair H)) (hc : IsChain (· ≤ ·) c) : BddAbove c := by
  rcases c.eq_empty_or_nonempty with rfl | hne
  · exact ⟨SectionPair.topPair H hH, fun a ha => absurd ha (Set.notMem_empty a)⟩
  · obtain ⟨s, hcompat⟩ := exists_limitSection H hH c hc hne
    have hSinf_le : ∀ a : c, (⨅ a : c, (a : SectionPair H).S) ≤ (a : SectionPair H).S :=
      fun a => iInf_le (fun a : c => (a : SectionPair H).S) a
    obtain ⟨a₀, ha₀⟩ := hne
    have hleH : (⨅ a : c, (a : SectionPair H).S) ≤ H := (hSinf_le ⟨a₀, ha₀⟩).trans a₀.le
    have hclosed : IsClosed ((⨅ a : c, (a : SectionPair H).S : Subgroup G) : Set G) := by
      rw [Subgroup.coe_iInf]
      exact isClosed_iInter fun a => (a : SectionPair H).isClosed'
    refine ⟨{ S := ⨅ a : c, (a : SectionPair H).S, le := hleH, isClosed' := hclosed, s := s,
              isSection := ?_ }, ?_⟩
    · intro q
      have hc0 := hcompat ⟨a₀, ha₀⟩ q
      calc cosetDescent hleH (s q)
          = cosetDescent a₀.le (cosetDescent (hSinf_le ⟨a₀, ha₀⟩) (s q)) :=
            (cosetDescent_comp _ _ _).symm
        _ = cosetDescent a₀.le (a₀.s q) := by rw [hc0]
        _ = q := a₀.isSection q
    · intro a ha
      exact ⟨hSinf_le ⟨a, ha⟩, by
        ext q
        rw [ContinuousMap.comp_apply]
        exact (hcompat ⟨a, ha⟩ q).symm⟩

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
/-- `cosetDescent` (the coset-space projection used to define the Route-B poset)
agrees pointwise with Mathlib's `Subgroup.quotientMapOfLE` (used by
`exists_section_lift`). Both are `Quotient.map' id`, so they coincide on every
representative. This bridges the two descent maps in
`isMax_sectionPair_subgroup_eq_bot`. -/
theorem cosetDescent_eq_quotientMapOfLE {S T : Subgroup G} (hST : S ≤ T) (x : G ⧸ S) :
    cosetDescent hST x = Subgroup.quotientMapOfLE hST x :=
  QuotientGroup.induction_on x fun _ => rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [T2Space G] in
/-- **Finite fibres of a descent with finite relative index.** If `S' ≤ S` and the
relative quotient `S ⧸ (S'.subgroupOf S)` is finite, then every fibre of the
descent `quotientMapOfLE : G ⧸ S' → G ⧸ S` is finite. Each fibre over `mk g₀` is
the image of the finite quotient `S ⧸ (S'.subgroupOf S)` under
`h ↦ mk (g₀ * h)`. This is the pure group-theory input to the finite-fibre
hypothesis of `exists_section_lift`. -/
-- blueprint.tex foundations:ind-acyclic (finite relative index ⇒ finite descent fibres)
theorem quotientMapOfLE_preimage_finite {S' S : Subgroup G} (hS'S : S' ≤ S)
    (hfin : Finite (S ⧸ S'.subgroupOf S)) (y : G ⧸ S) :
    (Subgroup.quotientMapOfLE hS'S ⁻¹' {y}).Finite := by
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective y
  -- The map from the finite relative quotient onto the fibre.
  set f : S ⧸ S'.subgroupOf S → G ⧸ S' :=
    fun t => Quotient.liftOn' t (fun h : S => (QuotientGroup.mk (g₀ * (h : G)) : G ⧸ S'))
      (by
        intro a b hab
        have hmem : ((a : S)⁻¹ * b) ∈ S'.subgroupOf S :=
          QuotientGroup.leftRel_apply.mp hab
        rw [Subgroup.mem_subgroupOf] at hmem
        refine (QuotientGroup.eq (s := S')).mpr ?_
        have hcoe : ((((a : S)⁻¹ * b : S)) : G) = (a : G)⁻¹ * (b : G) := by
          simp [Subgroup.coe_mul]
        have hrw : (g₀ * (a : G))⁻¹ * (g₀ * (b : G)) = (a : G)⁻¹ * (b : G) := by
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        rw [hrw]; rw [hcoe] at hmem; exact hmem) with hf
  refine Set.Finite.subset (Set.finite_range f) ?_
  rintro z hz
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Subgroup.quotientMapOfLE_apply_mk] at hz
  -- `hz : (mk w : G ⧸ S) = mk g₀`, so `g₀⁻¹ * w ∈ S`.
  have hw : g₀⁻¹ * w ∈ S := by
    have h1 : w⁻¹ * g₀ ∈ S := (QuotientGroup.eq (s := S)).mp hz
    simpa [mul_inv_rev] using inv_mem h1
  refine ⟨QuotientGroup.mk (⟨g₀⁻¹ * w, hw⟩ : S), ?_⟩
  simp only [hf, Quotient.liftOn'_mk'']
  refine congrArg QuotientGroup.mk ?_
  simp

omit [T2Space G] in
/-- **A Zorn-maximal Route-B section pair has trivial subgroup.** If `(S, s)` is
maximal in the poset `SectionPair H` (finer subgroup + compatible section is
larger), then `S = ⊥`. This is sub-lemma (iii) of the Route-B proof of
`exists_closedTransversal` (NSW Ch. I §1 Ex. 4).

Proof: if `S ≠ ⊥` pick `x ∈ S`, `x ≠ 1`. Profiniteness gives an open normal
subgroup `N ⊴ G` with `x ∉ N` (`ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one`
applied to the open set `{x}ᶜ ∋ 1`). Set `S' = S ⊓ N`: it is closed, `S' ≤ S ≤ H`,
and `S ⧸ S'` is finite because `N` is open in `G` hence `N.subgroupOf S` is open
in the compact group `S` (`Subgroup.quotient_finite_of_isOpen`). The descent
`G ⧸ S' → G ⧸ S` then has finite fibres (`quotientMapOfLE_preimage_finite`), so
`exists_section_lift` lifts the section `s` to a compatible section `s'` of
`G ⧸ S' → G ⧸ H`. The pair `(S', s')` satisfies `(S, s) ≤ (S', s')`, so
maximality forces `(S', s') ≤ (S, s)`, giving `S ≤ S' ≤ N` and hence `x ∈ N` —
contradicting `x ∉ N`. -/
-- blueprint.tex foundations:ind-acyclic (maximal (S,s) ⇒ S = ⊥, NSW Ch. I §1 Ex. 4)
-- Long proof (≈50 lines); three questions (PORT_STANDARD §3 rule 7):
-- * Necessary?  Yes: it is the NSW Ch. I §1 Ex. 4 step and every line contributes — pick
--   `x ≠ 1` in `a.S`, separate it by an open normal `N`, form `S' = a.S ⊓ N` (closed, with
--   `a.S ⧸ S'` finite because `N.subgroupOf a.S` is open in a compact group), lift the section
--   with `exists_section_lift`, then contradict maximality.
-- * Extraction?  The general facts are already lemmas (`exists_section_lift`,
--   `quotientMapOfLE_preimage_finite`, Mathlib's `Subgroup.quotient_finite_of_isOpen`); the rest
--   is this contradiction's own data.
-- * Suboptimal or circular?  Not circular: the lift lemma is proved independently of Zorn.
theorem isMax_sectionPair_subgroup_eq_bot (hH : IsClosed (H : Set G))
    (a : SectionPair H) (hmax : IsMax a) : a.S = ⊥ := by
  by_contra hne
  -- A nontrivial closed subgroup: pick `x ∈ a.S`, `x ≠ 1`.
  obtain ⟨x, hxS, hx⟩ := (a.S.bot_or_exists_ne_one).resolve_left hne
  -- An open normal subgroup `N` of `G` avoiding `x`.
  have hUopen : IsOpen ({x}ᶜ : Set G) := isClosed_singleton.isOpen_compl
  have hUmem : (1 : G) ∈ ({x}ᶜ : Set G) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact fun h => hx h.symm
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUopen hUmem
  have hxN : x ∉ (N.toSubgroup : Set G) := fun h => (hN h) rfl
  -- The finer subgroup `S' = a.S ⊓ N`.
  set S' : Subgroup G := a.S ⊓ N.toSubgroup with hS'def
  have hS'S : S' ≤ a.S := inf_le_left
  -- `N` is closed (open subgroup), so `S'` is closed.
  have hNclosed : IsClosed ((N.toSubgroup : Subgroup G) : Set G) :=
    Subgroup.isClosed_of_isOpen N.toSubgroup N.toOpenSubgroup.isOpen
  have hS'_closed : IsClosed ((S' : Subgroup G) : Set G) := by
    rw [hS'def, Subgroup.coe_inf]; exact a.isClosed'.inter hNclosed
  -- `S ⧸ S'` is finite: `N.subgroupOf a.S` is open in the compact group `a.S`.
  have : CompactSpace (a.S) := isCompact_iff_compactSpace.mp a.isClosed'.isCompact
  have hopen : IsOpen ((N.toSubgroup.subgroupOf a.S : Subgroup a.S) : Set a.S) :=
    Subgroup.subgroupOf_isOpen a.S N.toSubgroup N.toOpenSubgroup.isOpen
  have hfinN : Finite (a.S ⧸ N.toSubgroup.subgroupOf a.S) :=
    Subgroup.quotient_finite_of_isOpen _ hopen
  have heq : (S' : Subgroup G).subgroupOf a.S = N.toSubgroup.subgroupOf a.S := by
    rw [hS'def]; exact Subgroup.inf_subgroupOf_left N.toSubgroup a.S
  have hfin : Finite (a.S ⧸ (S' : Subgroup G).subgroupOf a.S) := heq ▸ hfinN
  -- Lift the section along the finite-fibre descent.
  have hs : ∀ q, Subgroup.quotientMapOfLE a.le (a.s q) = q := by
    intro q; rw [← cosetDescent_eq_quotientMapOfLE]; exact a.isSection q
  obtain ⟨s', hs'1, hs'2⟩ :=
    exists_section_lift H hS'S a.le hH hS'_closed
      (fun y => quotientMapOfLE_preimage_finite hS'S hfin y) a.s hs
  -- The larger pair `b = (S', s')`.
  set b : SectionPair H :=
    { S := S', le := hS'S.trans a.le, isClosed' := hS'_closed, s := s',
      isSection := fun q => by
        rw [cosetDescent_eq_quotientMapOfLE]; exact hs'2 q } with hbdef
  -- `(a) ≤ (b)`.
  have hab : a ≤ b := by
    refine ⟨hS'S, ?_⟩
    ext q
    rw [ContinuousMap.comp_apply, cosetDescent_eq_quotientMapOfLE]
    exact (hs'1 q).symm
  -- Maximality forces `b ≤ a`, giving `a.S ≤ S' ≤ N`, contradicting `x ∉ N`.
  obtain ⟨hba, _⟩ := hmax hab
  have hxS' : x ∈ S' := hba hxS
  exact hxN (Subgroup.mem_inf.mp hxS').2


/-- **Existence of a closed transversal** for the coset partition of a profinite
group `G` by a closed subgroup `H`: a closed subset `T ⊆ G` meeting every left
coset (fibre of `QuotientGroup.mk : G → G ⧸ H`) in exactly one point. This is the
pure point-set/group core of the continuous-section theorem (Ribes–Zalesskii,
"Profinite Groups" §2.2; NSW Ch. I, §1, Ex. 4): once such a `T` exists, the
continuity of the resulting section is automatic (see `exists_continuousSection`),
but producing `T` is the crux that genuinely uses the group structure and total
disconnectedness of `G`. -/
-- blueprint.tex foundations:ind-acyclic (closed transversal for the coset partition)
-- Long proof (≈41 lines); three questions (PORT_STANDARD §3 rule 7):
-- * Necessary?  Yes, marginally over the threshold: Zorn (via `sectionPair_bddAbove_of_isChain`
--   and `isMax_sectionPair_subgroup_eq_bot`) gives a maximal pair with trivial subgroup, and the
--   remaining lines transport its section back along `G ≃ₜ G ⧸ ⊥` and verify the two transversal
--   clauses (a unique representative in each coset).
-- * Extraction?  Both halves of the Zorn input are already separate theorems; the transport is
--   three Mathlib steps (`Continuous.homeoOfEquivCompactToT2`, `Equiv.ofBijective`).
-- * Suboptimal or circular?  Not circular; Route B is the only route proved here.
theorem exists_closedTransversal (hH : IsClosed (H : Set G)) :
    ∃ T : Set G, IsClosed T ∧
      ∀ q : G ⧸ H, ∃! g : G, g ∈ T ∧ (QuotientGroup.mk g : G ⧸ H) = q := by
  -- Route B (NSW Ch. I §1 Ex. 4): Zorn on the poset of `(closed subgroup, section)`
  -- pairs, using that every chain is bounded (`sectionPair_bddAbove_of_isChain`).
  obtain ⟨a, hmax⟩ : ∃ m : SectionPair H, IsMax m :=
    zorn_le (fun c hc => sectionPair_bddAbove_of_isChain H hH c hc)
  -- A maximal pair has trivial subgroup, so `G → G ⧸ a.S` is a bijection.
  have hbot : a.S = ⊥ := isMax_sectionPair_subgroup_eq_bot H hH a hmax
  have : T2Space (G ⧸ a.S) := t2Space_quotient _ a.isClosed'
  -- `mk : G → G ⧸ a.S` is a continuous bijection (surjective always; injective since `a.S = ⊥`).
  have hmk_bij : Function.Bijective (QuotientGroup.mk : G → G ⧸ a.S) := by
    refine ⟨fun x y h => ?_, QuotientGroup.mk_surjective⟩
    have hmem : x⁻¹ * y ∈ a.S := QuotientGroup.eq.mp h
    rw [hbot, Subgroup.mem_bot] at hmem
    exact inv_mul_eq_one.mp hmem
  -- Hence a homeomorphism `G ≃ₜ G ⧸ a.S` (compact-to-Hausdorff continuous bijection).
  let e : G ≃ₜ (G ⧸ a.S) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hmk_bij)
      QuotientGroup.continuous_mk
  -- The continuous section `σ : G ⧸ H → G`, obtained by transporting `a.s` back to `G`.
  set σ : G ⧸ H → G := fun q => e.symm (a.s q) with hσdef
  have hσ_cont : Continuous σ := e.symm.continuous.comp a.s.continuous
  -- `mk (σ q) = a.s q` in `G ⧸ a.S`, and hence `mk (σ q) = q` in `G ⧸ H`.
  have hmkaS : ∀ q, (QuotientGroup.mk (σ q) : G ⧸ a.S) = a.s q := by
    intro q
    change e (e.symm (a.s q)) = a.s q
    exact e.apply_symm_apply (a.s q)
  have hmkH : ∀ q, (QuotientGroup.mk (σ q) : G ⧸ H) = q := by
    intro q
    calc (QuotientGroup.mk (σ q) : G ⧸ H)
        = cosetDescent a.le (QuotientGroup.mk (σ q) : G ⧸ a.S) :=
          (cosetDescent_mk a.le (σ q)).symm
      _ = cosetDescent a.le (a.s q) := by rw [hmkaS]
      _ = q := a.isSection q
  -- The transversal is the range of `σ`: a compact image in the Hausdorff group `G`.
  refine ⟨Set.range σ, (isCompact_range hσ_cont).isClosed, fun q => ?_⟩
  refine ⟨σ q, ⟨⟨q, rfl⟩, hmkH q⟩, ?_⟩
  rintro g ⟨⟨q', rfl⟩, hgq⟩
  -- `mk (σ q') = q` forces `q' = q`, so `g = σ q'` equals the witness `σ q`.
  rw [hmkH q'] at hgq
  rw [hgq]

/-- **Continuous section of a profinite quotient.** For a profinite group `G`
and a closed subgroup `H`, the canonical projection `QuotientGroup.mk : G → G ⧸ H`
admits a continuous section: a continuous `s : G ⧸ H → G` with `mk (s q) = q`.
This is a splitting as a map of spaces; in general it is *not* a homomorphism.

Proof (machine-checked reduction to `exists_closedTransversal`): a closed
transversal `T ⊆ G` is compact, and the corestriction of `QuotientGroup.mk` to
`T` is a continuous bijection `T → G ⧸ H` (injectivity/surjectivity are exactly
the `∃!` clause). Since `T` is compact and `G ⧸ H` is Hausdorff
(`t2Space_quotient`), that bijection is a homeomorphism
(`Continuous.homeoOfEquivCompactToT2`); its inverse, composed with the inclusion
`T ↪ G`, is the desired continuous section. -/
-- blueprint.tex foundations:ind-acyclic (continuous splitting of the profinite quotient)
theorem exists_continuousSection (hH : IsClosed (H : Set G)) :
    ∃ s : C(G ⧸ H, G), ∀ q : G ⧸ H, (QuotientGroup.mk (s q) : G ⧸ H) = q := by
  have : T2Space (G ⧸ H) := t2Space_quotient H hH
  obtain ⟨T, hT_closed, hT⟩ := exists_closedTransversal H hH
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT_closed.isCompact
  set f : T → G ⧸ H := fun t => QuotientGroup.mk (t : G) with hf_def
  have hf_cont : Continuous f :=
    QuotientGroup.isOpenQuotientMap_mk.continuous.comp continuous_subtypeVal
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hmk : (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk b := hab
      obtain ⟨g, _, huniq⟩ := hT (QuotientGroup.mk a)
      have e1 : a = g := huniq a ⟨ha, rfl⟩
      have e2 : b = g := huniq b ⟨hb, hmk.symm⟩
      exact Subtype.ext (e1.trans e2.symm)
    · intro q
      obtain ⟨g, ⟨hgT, hgq⟩, _⟩ := hT q
      exact ⟨⟨g, hgT⟩, hgq⟩
  let e : T ≃ₜ (G ⧸ H) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont
  refine ⟨⟨fun q => (e.symm q : G), continuous_subtypeVal.comp e.symm.continuous⟩, ?_⟩
  intro q
  have hfe : f (e.symm q) = q := e.apply_symm_apply q
  simpa [hf_def] using hfe

/-- A chosen continuous section of `QuotientGroup.mk : G → G ⧸ H`. -/
-- blueprint.tex foundations:ind-acyclic
noncomputable def contSection (hH : IsClosed (H : Set G)) : C(G ⧸ H, G) :=
  (exists_continuousSection H hH).choose

@[simp]
theorem contSection_mk (hH : IsClosed (H : Set G)) (q : G ⧸ H) :
    (QuotientGroup.mk (contSection H hH q) : G ⧸ H) = q :=
  (exists_continuousSection H hH).choose_spec q

/-- The product decomposition of `G` induced by a continuous section of the
profinite quotient, as an `Equiv`: `(h, q) ↦ (contSection q) * (h : G)`, with
inverse `g ↦ (⟨(contSection (mk g))⁻¹ * g, _⟩, mk g)`. The first component of the
inverse lands in `H` because `mk (contSection (mk g)) = mk g`. -/
-- blueprint.tex foundations:ind-acyclic (product splitting H × (G ⧸ H) ≃ G)
noncomputable def quotientProdEquiv (hH : IsClosed (H : Set G)) :
    H × (G ⧸ H) ≃ G where
  toFun p := contSection H hH p.2 * (p.1 : G)
  invFun g :=
    (⟨(contSection H hH (QuotientGroup.mk g))⁻¹ * g, by
        rw [← QuotientGroup.eq]; exact contSection_mk H hH (QuotientGroup.mk g)⟩,
      QuotientGroup.mk g)
  left_inv := by
    rintro ⟨h, q⟩
    have key : (QuotientGroup.mk (contSection H hH q * (h : G)) : G ⧸ H) = q :=
      (QuotientGroup.mk_mul_of_mem (contSection H hH q) h.property).trans (contSection_mk H hH q)
    refine Prod.ext ?_ ?_
    · apply Subtype.ext
      simp only [key]
      rw [inv_mul_cancel_left]
    · exact key
  right_inv := by
    intro g
    simp only [mul_inv_cancel_left]

@[simp]
theorem quotientProdEquiv_apply (hH : IsClosed (H : Set G)) (p : H × (G ⧸ H)) :
    quotientProdEquiv H hH p = contSection H hH p.2 * (p.1 : G) := rfl

/-- **Topological product splitting** of a profinite group over a closed subgroup:
`H × (G ⧸ H) ≃ₜ G`, `(h, q) ↦ (contSection q) * (h : G)`. This is a continuous
bijection between compact Hausdorff spaces (`H` is compact as a closed subset of
the compact group `G`, and `G ⧸ H` is compact), hence a homeomorphism. -/
-- blueprint.tex foundations:ind-acyclic (product splitting H × (G ⧸ H) ≃ₜ G)
noncomputable def quotientProdHomeomorph (hH : IsClosed (H : Set G)) :
    H × (G ⧸ H) ≃ₜ G := by
  haveI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  refine Continuous.homeoOfEquivCompactToT2 (f := quotientProdEquiv H hH) ?_
  change Continuous fun p : H × (G ⧸ H) => contSection H hH p.2 * (p.1 : G)
  exact ((map_continuous (contSection H hH)).comp continuous_snd).mul
    (continuous_subtypeVal.comp continuous_fst)

@[simp]
theorem quotientProdHomeomorph_apply (hH : IsClosed (H : Set G)) (p : H × (G ⧸ H)) :
    quotientProdHomeomorph H hH p = contSection H hH p.2 * (p.1 : G) := rfl

end ContinuousCohomology
