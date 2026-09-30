/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.DeflationChainMapNeg

/-!
# Duality — negative-degree deflation term maps: commutation with the differentials

This module packages the negative-degree deflation term maps
`CFT.Duality.deflNegTermMap` (built in `CFT/Duality/DeflationChainMapNeg.lean`
from `groupHomology.chainsMap` along the projection `π = deflProj hVU : G⧸V ↠ G⧸U`)
into the *commutation / preservation* statements that the concrete degree-0
deflation transition (`dual-3-2-2-2-1-2`) consumes.

Per the re-scoping of `dual-3-2-2-2-1-1-3` (design decision of
`dual-3-2-2-2-1-1-4`), deflation lives only in non-positive degrees, so the
statements provided here are:

* `deflNegTermMap_comm_d_neg` — for every `j = -(n+2) ≤ -2`, `deflNegTermMap`
  commutes with the (chain) differential `tateComplex_d_neg`.  This is the
  chain-map property of `groupHomology.chainsMap` (`HomologicalComplex.Hom.comm`)
  transported to the Tate-complex negative differentials, and it is exactly what
  makes `deflNegTermMap` preserve cocycles and coboundaries at each `j ≤ -1`.

* `deflNegTermMap_seam_mapsTo_ker` — the `-1 → 0` `tateNorm` seam
  (`tateComplex_d_neg_one`, `Rep.tateNorm`): `deflNegTermMap (-1)` (i.e.
  `deflNegTermMap A C hVU 0`, the degree-`0` chains term) carries
  `ker (tateNorm) (coeffM V)` into `ker (tateNorm) (coeffM U)`.  This is
  blueprint clause (iii): the transfer/norm `N_{U/V}` carries `ker N_{G/V}` into
  `ker N_{G/U}`.  NO degree-0 cochain term is required or introduced.

No new abstract deflation object is created; the full-complex
`tateComplex ⟶ tateComplex` `Hom` is intentionally *not* reintroduced (it would
be unfaithful — see `dual-3-2-2-2-1-1-4`).
-/

open CategoryTheory Rep Representation CFT.ProfiniteCohomology CFT.Foundations

namespace CFT.Duality

universe u

variable {G : Type} [Group G]

section Commutation

variable (A C : Rep ℤ G) {V U : Subgroup G} [V.Normal] [U.Normal]
  [Finite (G ⧸ V)] [Finite (G ⧸ U)] (hVU : V ≤ U)

/-- **Commutation with the chain differential** (`j ≤ -2`).  For every `n : ℕ`,
the negative-degree deflation term maps `deflNegTermMap` commute with the Tate
(chain) differential `tateComplex_d_neg` across the seam `-(n+2) → -(n+1)`:

`deflNegTermMap (n+1) ≫ d_U = d_V ≫ deflNegTermMap n`.

Since `deflNegTermMap A C hVU m` is definitionally `(groupHomology.chainsMap π
(deflCoeffNeg A C hVU)).f m` and the Tate negative differential is definitionally
the inhomogeneous-chains differential (`tateComplex_d_neg`), this is precisely the
`HomologicalComplex.Hom.comm` chain-map property of `groupHomology.chainsMap`.
It shows `deflNegTermMap` preserves cocycles/coboundaries at each `j ≤ -1`. -/
-- blueprint.tex profinite-cohom:deflation — deflNegTermMap commutes with the chain differential
theorem deflNegTermMap_comm_d_neg (n : ℕ) :
    deflNegTermMap A C hVU (n + 1) ≫
        (tateComplex (Rep.quotientToInvariants (homRep A C) U)).d (-(n + 2 : ℤ)) (-(n + 1 : ℤ))
      = (tateComplex (Rep.quotientToInvariants (homRep A C) V)).d (-(n + 2 : ℤ)) (-(n + 1 : ℤ)) ≫
          deflNegTermMap A C hVU n := by
  have h := (groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)).comm (n + 1) n
  -- `h : chainsMap.f (n+1) ≫ (inhomogeneousChains U).d (n+1) n
  --        = (inhomogeneousChains V).d (n+1) n ≫ chainsMap.f n`
  rw [tateComplex_d_neg, tateComplex_d_neg]
  exact h

end Commutation

section Seam

variable (A C : Rep ℤ G) {V U : Subgroup G} [V.Normal] [U.Normal]
  [Finite (G ⧸ V)] [Finite (G ⧸ U)] (hVU : V ≤ U)

/-- **Coefficient-level norm-tower (transfer factorisation) kernel-preservation.**
For `y : (coeffM V).V` with vanishing `G/V`-norm `N_{G/V} y = 0`, the `G/U`-norm
of the folded deflation coefficient morphism `deflCoeffNeg` (the layer transfer
`N_{U/V}`) applied to `y` also vanishes: `N_{G/U}(N_{U/V} y) = 0`.  This is the
norm-tower/transfer factorisation `N_{G/U} ∘ N_{U/V} = N_{G/V}` at the coefficient
level; it is the mathematical heart of the `-1 → 0` seam kernel-preservation
(blueprint clause (iii)). -/
-- blueprint.tex profinite-cohom:deflation (iii) — coefficient norm-tower N_{G/U}∘N_{U/V} = N_{G/V}
theorem deflCoeffNeg_norm_mapsTo_ker (y : (Rep.quotientToInvariants (homRep A C) V).V)
    (hy : (Rep.norm (Rep.quotientToInvariants (homRep A C) V)).hom y = 0) :
    (Rep.norm (Rep.quotientToInvariants (homRep A C) U)).hom
      ((deflCoeffNeg A C hVU).hom y) = 0 := by
  have : Fintype (quotOfQuot V U) := Fintype.ofFinite _
  let : Module ℤ (↑(Rep.quotientToInvariants (homRep A C) V)) :=
      (Rep.quotientToInvariants (homRep A C) V).hV2
  let : Module ℤ (↑(Rep.quotientToInvariants (homRep A C) U)) :=
      (Rep.quotientToInvariants (homRep A C) U).hV2
  let : Module ℤ
      (↑((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U))) :=
    ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U)).hV2
  let : Module ℤ
      (↑((Rep.quotientToInvariants (homRep A C) V).quotientToCoinvariants (quotOfQuot V U))) :=
    ((Rep.quotientToInvariants (homRep A C) V).quotientToCoinvariants (quotOfQuot V U)).hV2
  -- `deflCoeffThird` is the identity on underlying `M`-vectors (third-iso transport).
  have hT : ∀
      (z : ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U)).V),
      (((deflCoeffThird A C hVU).hom.toLinearMap z :
          (Rep.res (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
              (Rep.quotientToInvariants (homRep A C) U)).V) : homRep A C)
        = ((z.1 : (Rep.quotientToInvariants (homRep A C) V).V) : homRep A C) := by
    have hEqid : ∀ {W : Rep ℤ ((G ⧸ V) ⧸ quotOfQuot V U)}
        (h : (Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U) = W)
        (z' : ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U)).V),
        HEq ((Hom.hom (eqToHom h)) z') z' := by
      rintro W rfl z'; rfl
    intro z
    rw [deflCoeffThird, Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
      resMap_hom_toLinearMap]
    simp only [infTransCoeffIso, Rep.mkIso_hom_hom_toLinearMap,
      Representation.IntertwiningMap.coe_toLinearMap]
    exact congrArg (fun w => ((infTransCoeffLinearEquiv (homRep A C) V U hVU w :
        (Rep.quotientToInvariants (homRep A C) U).V) : homRep A C)) (eq_of_heq (hEqid _ z))
  -- unfolding: `deflCoeffNeg y` is `N_{U/V} y = normEndo` on underlying `M`-vectors.
  have hunf : (((deflCoeffNeg A C hVU).hom y :
        (Rep.res (deflProj hVU) (Rep.quotientToInvariants (homRep A C) U)).V) : homRep A C)
      = ((normEndo (Rep.quotientToInvariants (homRep A C) V) (quotOfQuot V U) y :
          (Rep.quotientToInvariants (homRep A C) V).V) : homRep A C) := by
    -- kill the outer `eqToHom` relabel (it is the identity on underlying `M`-vectors)
    have hE : ∀ {φ : (G ⧸ V) →* G ⧸ U}
        (hh : (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom.comp
            (QuotientGroup.mk' (quotOfQuot V U)) = φ)
        (z : (Rep.res ((QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom.comp
            (QuotientGroup.mk' (quotOfQuot V U))) (Rep.quotientToInvariants (homRep A C) U)).V),
        ((((eqToHom (congrArg
              (fun m => (Rep.resFunctor m).obj (Rep.quotientToInvariants (homRep A C) U))
                  hh)).hom.toLinearMap z :
            (Rep.res φ (Rep.quotientToInvariants (homRep A C) U)).V)) : homRep A C)
          = ((z : (Rep.quotientToInvariants (homRep A C) U).V) : homRep A C) := by
      rintro φ rfl z; rfl
    rw [show ((deflCoeffNeg A C hVU).hom y :
          (Rep.res (deflProj hVU) (Rep.quotientToInvariants (homRep A C) U)).V)
        = (deflCoeffNeg A C hVU).hom.toLinearMap y from rfl, deflCoeffNeg]
    rw [Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
      hE (infTransEquiv_comp_mk'_eq_deflProj hVU)]
    erw [Rep.hom_comp_toLinearMap]
    rw [LinearMap.comp_apply]
    erw [resMap_hom_toLinearMap]
    rw [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, hT]
    rw [show ((Rep.quotientToInvariants (homRep A C) V).toCoinvariantsMkQ
        (quotOfQuot V U)).hom.toLinearMap y
        = Coinvariants.mk _ y from rfl, coeffNorm_hom_apply_mk]
    -- [Finite migration] under `Fintype.ofFinite` the two `Fintype` instances coincide,
    -- so the former `congrArg _ (Subsingleton.elim _ _)` step is now definitionally closed.
  -- Expansion of the finite-layer norm `N_{G/S}` as a sum over the deck group `G/S`
  -- on underlying `M`-vectors (`fixedRep_ρ_mk_coe`, cf. `layerNorm_coe_sum`).
  have hexpand : ∀ (w : (Rep.quotientToInvariants (homRep A C) U).V),
      ((Representation.norm (Rep.quotientToInvariants (homRep A C) U).ρ w :
          (Rep.quotientToInvariants (homRep A C) U).V) : homRep A C)
        = ∑ t : G ⧸ U, (homRep A C).ρ (Quotient.out t)
            ((w : (Rep.quotientToInvariants (homRep A C) U).V) : homRep A C) := by
    intro w
    rw [Representation.norm, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    conv_lhs => rw [← Quotient.out_eq' t]
    rfl
  -- The coefficient norm-tower (coset decomposition `G/V ≅ (G/U) × (U/V)`):
  -- `N_{G/U}(N_{U/V} y) = N_{G/V} y` on underlying `M`-vectors.
  have hcomb : (∑ t : G ⧸ U, (homRep A C).ρ (Quotient.out t)
        ((normEndo (Rep.quotientToInvariants (homRep A C) V) (quotOfQuot V U) y :
          (Rep.quotientToInvariants (homRep A C) V).V) : homRep A C))
      = ((Representation.norm (Rep.quotientToInvariants (homRep A C) V).ρ y :
          (Rep.quotientToInvariants (homRep A C) V).V) : homRep A C) := by
    -- blueprint.tex profinite-cohom:deflation (iii) — coset decomposition `G/V ≅ (G/U) × (U/V)`
    -- This mirrors `CFT.ClassFormations.layerNorm_comp_normTransition`, specialised to
    -- `M := homRep A C` and the subgroup `Q := quotOfQuot V U ⊆ G ⧸ V` (i.e. `U/V`),
    -- but in a topology-free setting.
    let : Module ℤ (↑(homRep A C)) := (homRep A C).hV2
    -- [Finite migration] pin the coset Fintype to `ofFinite` for the whole block, so every
    -- `∑ τ : quotOfQuot V U` statement below and `normEndo_apply`'s sum share one instance
    -- (Fintype is data; a body-level letI leaves the statement's sum on the ambient one).
    let : Fintype ↥(quotOfQuot V U) := Fintype.ofFinite _
    -- Well-definedness of the `G ⧸ V`-action on `V`-fixed vectors: congruent representatives
    -- (mod `V`) act identically on `y : (Rep.quotientToInvariants _ V).V` (cf.
    -- `ρ_apply_fixed_congr`).
    have hcongr : ∀ {g₁ g₂ : G}, (QuotientGroup.mk g₁ : G ⧸ V) = QuotientGroup.mk g₂ →
        (homRep A C).ρ g₁ (y : homRep A C) = (homRep A C).ρ g₂ (y : homRep A C) := by
      intro g₁ g₂ hg
      have hmem : g₁⁻¹ * g₂ ∈ V := QuotientGroup.eq.mp hg
      have hfix : (homRep A C).ρ (g₁⁻¹ * g₂) (y : homRep A C) = (y : homRep A C) := by
        have := (Representation.mem_invariants ((homRep A C).ρ.comp V.subtype)
          (y : homRep A C)).mp y.2 ⟨g₁⁻¹ * g₂, hmem⟩
        -- [BUMP A.1] `simpa` no longer crosses the `Subgroup.subtype` seam; the two sides are
        -- `rfl`.
        exact this
      have hkey : (homRep A C).ρ g₂ (y : homRep A C) = (homRep A C).ρ g₁ (y : homRep A C) := by
        conv_lhs => rw [show g₂ = g₁ * (g₁⁻¹ * g₂) by group]
        rw [map_mul, Module.End.mul_apply, hfix]
      exact hkey.symm
    -- Expand `N_{U/V} y = normEndo` as a sum over `Q = U/V ⊆ G ⧸ V` on `M`-vectors.
    have hNE : ((normEndo (Rep.quotientToInvariants (homRep A C) V) (quotOfQuot V U) y :
          (Rep.quotientToInvariants (homRep A C) V).V) : homRep A C)
        = ∑ τ : quotOfQuot V U, (homRep A C).ρ (Quotient.out (τ : G ⧸ V)) (y : homRep A C) := by
      rw [normEndo_apply, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      conv_lhs => rw [← Quotient.out_eq' (τ : G ⧸ V)]
      rfl
    -- The left-hand side as a double sum over `(G/U) × Q`.
    have hLHS : (∑ t : G ⧸ U, (homRep A C).ρ (Quotient.out t)
          ((normEndo (Rep.quotientToInvariants (homRep A C) V) (quotOfQuot V U) y :
            (Rep.quotientToInvariants (homRep A C) V).V) : homRep A C))
        = ∑ t : G ⧸ U, ∑ τ : quotOfQuot V U,
            (homRep A C).ρ (Quotient.out t * Quotient.out (τ : G ⧸ V)) (y : homRep A C) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [hNE, map_sum]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      rw [map_mul, Module.End.mul_apply]
    -- The right-hand side `N_{G/V} y` as a sum over `G ⧸ V`.
    have hRHS : ((Representation.norm (Rep.quotientToInvariants (homRep A C) V).ρ y :
          (Rep.quotientToInvariants (homRep A C) V).V) : homRep A C)
        = ∑ σ : G ⧸ V, (homRep A C).ρ (Quotient.out σ) (y : homRep A C) := by
      rw [Representation.norm, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      conv_lhs => rw [← Quotient.out_eq' σ]
      rfl
    -- The coset-decomposition bijection `(G/U) × Q → G/V`.
    set φ : (G ⧸ U) × quotOfQuot V U → G ⧸ V :=
      fun p => QuotientGroup.mk (Quotient.out p.1 * Quotient.out (p.2 : G ⧸ V)) with hφdef
    have hφbij : Function.Bijective φ := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, s⟩ ⟨t', s'⟩ heq
        simp only [hφdef] at heq
        -- `out (s : G/V) ∈ U` because `(s : G/V) ∈ Q` and `Q.comap (mk' V) = U`.
        have hsU : Quotient.out (s : G ⧸ V) ∈ U := by
          have h1 : Quotient.out (s : G ⧸ V)
              ∈ (quotOfQuot V U).comap (QuotientGroup.mk' V) := by
            rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, QuotientGroup.out_eq']; exact s.2
          rwa [comap_quotOfQuot V U hVU] at h1
        have hs'U : Quotient.out (s' : G ⧸ V) ∈ U := by
          have h1 : Quotient.out (s' : G ⧸ V)
              ∈ (quotOfQuot V U).comap (QuotientGroup.mk' V) := by
            rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, QuotientGroup.out_eq']; exact s'.2
          rwa [comap_quotOfQuot V U hVU] at h1
        -- Project to `G/U` to conclude `t = t'`.
        have ht : t = t' := by
          have hmap := congrArg (QuotientGroup.map V U (MonoidHom.id G) hVU) heq
          -- [BUMP A.1] `hVU : V ≤ U` vs `V ≤ U.comap (MonoidHom.id G)`: instantiate explicitly.
          rw [QuotientGroup.map_mk V U (MonoidHom.id G) hVU
              (Quotient.out t * Quotient.out (s : G ⧸ V)),
            QuotientGroup.map_mk V U (MonoidHom.id G) hVU
              (Quotient.out t' * Quotient.out (s' : G ⧸ V))] at hmap
          simp only [MonoidHom.id_apply] at hmap
          rwa [QuotientGroup.mk_mul_of_mem _ hsU, QuotientGroup.mk_mul_of_mem _ hs'U,
            QuotientGroup.out_eq', QuotientGroup.out_eq'] at hmap
        subst ht
        -- Now conclude `s = s'`.
        have hV : (Quotient.out (s : G ⧸ V))⁻¹ * Quotient.out (s' : G ⧸ V) ∈ V := by
          have hh := QuotientGroup.eq.mp heq
          have hsimp : (Quotient.out t * Quotient.out (s : G ⧸ V))⁻¹ *
              (Quotient.out t * Quotient.out (s' : G ⧸ V))
              = (Quotient.out (s : G ⧸ V))⁻¹ * Quotient.out (s' : G ⧸ V) := by group
          rwa [hsimp] at hh
        have hs : s = s' := by
          apply Subtype.ext
          rw [← QuotientGroup.out_eq' (s : G ⧸ V), ← QuotientGroup.out_eq' (s' : G ⧸ V),
            QuotientGroup.eq]
          exact hV
        subst hs
        rfl
      · rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          ← Nat.card_eq_fintype_card, Subgroup.card_eq_card_quotient_mul_card_subgroup
            (quotOfQuot V U)]
        congr 1
        exact (Nat.card_congr
          (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toEquiv).symm
    -- Reindex the `G/V`-sum through `φ` and match term by term.
    rw [hLHS, hRHS,
      ← Fintype.sum_bijective φ hφbij
        (fun p => (homRep A C).ρ (Quotient.out (φ p)) (y : homRep A C))
        (fun σ => (homRep A C).ρ (Quotient.out σ) (y : homRep A C)) (fun _ => rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun s _ => ?_))
    refine hcongr ?_
    rw [QuotientGroup.out_eq', hφdef]
  -- Assemble: reduce to underlying `M`-vectors, expand `N_{G/U}`, substitute `hunf`,
  -- apply the norm-tower `hcomb`, and conclude with `hy` (`N_{G/V} y = 0`).
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero, Rep.norm_apply, hexpand]
  simp only [hunf]
  rw [hcomb, ← Rep.norm_apply]
  have hy' := congrArg (fun z => ((z : (Rep.quotientToInvariants (homRep A C) V).V) : homRep A C))
      hy
  rw [ZeroMemClass.coe_zero] at hy'
  exact hy'

/-- **The `-1 → 0` `tateNorm` seam** (blueprint clause (iii)).  The degree-`0`
chains term `deflNegTermMap A C hVU 0` (the `j = -1` term map) carries the kernel
of the Tate norm of `coeffM V` into the kernel of the Tate norm of `coeffM U`:
if `(tateNorm (coeffM V)).hom x = 0` then
`(tateNorm (coeffM U)).hom (deflNegTermMap A C hVU 0 x) = 0`.

The differential `-1 → 0` of the Tate complex is `Rep.tateNorm`
(`tateComplex_d_neg_one`), so this is exactly the statement that
`deflNegTermMap (-1)` maps `ker N_{G/V}` into `ker N_{G/U}`
(`N_{U/V}` is realised by the coinflation + coefficient norm underlying
`deflNegTermMap 0 = (chainsMap π (deflCoeffNeg)).f 0`).  No degree-0 cochain term
is used. -/
-- blueprint.tex profinite-cohom:deflation (iii) — N_{U/V} carries ker N_{G/V} into ker N_{G/U}
theorem deflNegTermMap_seam_mapsTo_ker
    (x : (groupHomology.inhomogeneousChains (Rep.quotientToInvariants (homRep A C) V)).X 0)
    (hx : (Rep.tateNorm (Rep.quotientToInvariants (homRep A C) V)).hom x = 0) :
    (Rep.tateNorm (Rep.quotientToInvariants (homRep A C) U)).hom
        ((deflNegTermMap A C hVU 0).hom x) = 0 := by
  -- Pin each coefficient carrier's `ℤ`-module instance to the one packaged by the
  -- representation (`hV2`), avoiding the `AddCommGroup.toIntModule` diamond on `Rep ℤ`.
  let : Module ℤ (↑(Rep.quotientToInvariants (homRep A C) V)) :=
      (Rep.quotientToInvariants (homRep A C) V).hV2
  let : Module ℤ (↑(Rep.quotientToInvariants (homRep A C) U)) :=
      (Rep.quotientToInvariants (homRep A C) U).hV2
  -- The degree-0 chains term `w := deflNegTermMap 0 x`, typed as inhomogeneous chains.
  set w : (groupHomology.inhomogeneousChains (Rep.quotientToInvariants (homRep A C) U)).X 0 :=
    (deflNegTermMap A C hVU 0).hom x with hw
  -- The clean degree-0 chain value `y := (chainsIso₀ MV) x` in the coefficients.
  set y := (groupHomology.chainsIso₀ (Rep.quotientToInvariants (homRep A C) V)).hom x with hy
  -- The hypothesis `tateNorm x = 0` says the `G/V`-norm of `y` vanishes
  -- (via `tateNorm_cochains` and the iso `cochainsIso₀`).
  have hV0 : (Rep.norm (Rep.quotientToInvariants (homRep A C) V)).hom y = 0 := by
    have h1 := congrArg (fun m => m x) (CFT.Foundations.tateNorm_cochains
      (Rep.quotientToInvariants (homRep A C) V))
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hx, map_zero, ModuleCat.ofHom_apply] at h1
    rw [Rep.norm_apply]
    exact h1.symm
  -- The degree-0 compatibility `(chainsIso₀ MU) w = deflCoeffNeg y`.
  have hval : (groupHomology.chainsIso₀ (Rep.quotientToInvariants (homRep A C) U)).hom w
      = (deflCoeffNeg A C hVU).hom y := by
    have hwf : w = (groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)).f 0 x := rfl
    rw [hwf, groupHomology.chainsMap_f_0_comp_chainsIso₀_apply]
  -- Kill the goal after applying the iso `cochainsIso₀ MU` (mono).
  have key : (groupCohomology.cochainsIso₀ (Rep.quotientToInvariants (homRep A C) U)).hom
      ((Rep.tateNorm (Rep.quotientToInvariants (homRep A C) U)).hom w) = 0 := by
    have h2 := congrArg (fun m => m w) (CFT.Foundations.tateNorm_cochains
      (Rep.quotientToInvariants (homRep A C) U))
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.ofHom_apply] at h2
    rw [h2, ← Rep.norm_apply, hval]
    exact deflCoeffNeg_norm_mapsTo_ker A C hVU y hV0
  have hfin := congrArg
    (fun z => (groupCohomology.cochainsIso₀ (Rep.quotientToInvariants (homRep A C) U)).inv z) key
  rw [ModuleCat.inv_hom_apply, map_zero] at hfin
  exact hfin

end Seam

end CFT.Duality
