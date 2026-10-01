/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.HomRep
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Group.ZPow
import CFT.ProfiniteCohomology.Deflation
import CFT.Foundations.Annihilation
import CFT.ClassFormations.LevelCompact
import CFT.ClassFormations.UniversalNormLimits

/-!
# Part 10: compact bounded-exponent structure on the finite layers `Ĥⁱ(G/U, Hom(A,C)^U)`

This module formalises the *finite-layer* part of the blueprint proof of
`\label{dual:topological-pairing}`(a) (blueprint.tex lines ~8218–8235): each
finite layer `Ĥⁱ(G/U, Hom(A,C)^U)` is the Tate cohomology of the **finite** group
`G/U` acting on the **compact** module `Hom(A,C)^U = Hom_ℤ(A, C^U)`, hence it is
compact of bounded exponent (annihilated by `#(G/U)`) and profinite.

The three ingredients the profinite-limit assembly (`dual-3-2-3`) consumes are:

1. **bounded exponent** — the layer is annihilated by `#(G/U)`
   (`card_quot_smul_finiteLayer`, this file), a direct application of
   `foundations:annihilation` (`CFT.Foundations.card_smul_tateCohomology`) to the
   finite group `G/U`;
2. **compact Hausdorff topological-group structure** on the layer, built as a
   subquotient `Zⁱ/Bⁱ` of the complete standard complex of `G/U` with compact
   coefficients `Hom(A,C)^U` — deferred to `dual-3-2-2-1`;
3. **continuity of the deflation transition maps** `tateProfiniteTransition`
   between the layers — deferred to `dual-3-2-2-3`.

Only ingredient (1) is discharged here; (2) and (3) are large topology
constructions filed as the covering children of `dual-3-2-2`.
-/

open CategoryTheory CFT.ProfiniteCohomology

namespace CFT.Duality

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/Triviality/PElementary.lean`).
noncomputable local instance instFintypeOfFiniteFiniteLayerCompact (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Bounded exponent of the finite layer** (`dual:topological-pairing`(a),
blueprint.tex ~8231–8234). For `A C : Rep ℤ G`, an open normal subgroup
`U ⊴ G` and any `i : ℤ`, the finite-layer Tate group
`Ĥⁱ(G/U, Hom(A,C)^U) = (tateCohomologyFunctor i).obj (Rep.quotientToInvariants (homRep A C) U)` is
annihilated by the order `#(G/U)` of the finite quotient group.

This is the finite-group annihilation `foundations:annihilation`
(`CFT.Foundations.card_smul_tateCohomology`, the case `U = ⊥` of
`index_smul_tateCohomology`) applied to the finite group `G/U`. It gives the
"finite exponent" input for the structure theorem "a compact Hausdorff abelian
group of finite exponent is profinite" (`dual-3-2-1`) on each layer. -/
-- blueprint.tex dual:topological-pairing (a) (each finite layer killed by #(G/U))
-- [Finite (G⧸U)] migration: the `Fintype` instance behind `Fintype.card` in the statement
-- is found through the topological instances, so only `[TotallyDisconnectedSpace G]`
-- may be omitted.
theorem card_quot_smul_finiteLayer (A C : Rep ℤ G) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ (U : Subgroup G))] (i : ℤ)
    (x : (tateCohomologyFunctor i).obj (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))) :
    Fintype.card (G ⧸ (U : Subgroup G)) • x = 0 :=
  CFT.Foundations.card_smul_tateCohomology
    (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i x

open CFT.ClassFormations

section CoefficientTopology

variable (A C : Rep ℤ G) [Module.Finite ℤ A] (hA : IsDiscrete A)
  (hlc : IsLevelCompact (homRep A C)) (U : OpenNormalSubgroup G)

/-- **Compact Hausdorff topology on the coefficient module** `M = Hom(A,C)^U`
(`dual:topological-pairing`(a), blueprint.tex ~8218–8235). The carrier of
`M := Rep.quotientToInvariants (homRep A C) (U : Subgroup G) = (homRep A C).quotientToInvariants U`
is definitionally `CFT.ClassFormations.invSub (homRep A C) U.toOpenSubgroup`
(both are `invariants ((homRep A C).ρ.comp (U : Subgroup G).subtype)`), so the
compact Hausdorff topological-group layer `hlc.topology U.toOpenSubgroup` of
the level-compact structure transports directly to it. -/
-- blueprint.tex dual:topological-pairing (a) (topology on the coefficient M)
@[reducible] noncomputable def coeffTopology :
    TopologicalSpace ↥(Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) :=
  hlc.topology U.toOpenSubgroup

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- The coefficient module `M = Hom(A,C)^U` is compact for `coeffTopology`,
transported from `hlc.compactSpace U.toOpenSubgroup`. -/
-- blueprint.tex dual:topological-pairing (a) (M compact)
theorem coeffTopology_compactSpace :
    @CompactSpace _ (coeffTopology A C hlc U) :=
  hlc.compactSpace U.toOpenSubgroup

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- The coefficient module `M = Hom(A,C)^U` is Hausdorff for `coeffTopology`,
transported from `hlc.t2Space U.toOpenSubgroup`. -/
-- blueprint.tex dual:topological-pairing (a) (M Hausdorff)
theorem coeffTopology_t2Space :
    @T2Space _ (coeffTopology A C hlc U) :=
  hlc.t2Space U.toOpenSubgroup

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- The coefficient module `M = Hom(A,C)^U` is a topological additive group for
`coeffTopology`, transported from `hlc.topologicalAddGroup U.toOpenSubgroup`. -/
-- blueprint.tex dual:topological-pairing (a) (M topological additive group)
theorem coeffTopology_topologicalAddGroup :
    @IsTopologicalAddGroup _ (coeffTopology A C hlc U) _ :=
  hlc.topologicalAddGroup U.toOpenSubgroup

end CoefficientTopology

section TermTopology

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  (hlc : IsLevelCompact (homRep A C)) (U : OpenNormalSubgroup G)
  [Finite (G ⧸ (U : Subgroup G))]

private abbrev coeffMod : Type :=
  ↥(Rep.quotientToInvariants (homRep A C) (U : Subgroup G))

/-- **Product topology on the Tate-complex terms** (`dual:topological-pairing`(a),
blueprint.tex ~8218–8235). Every term of `tateComplex M`, with
`M := Rep.quotientToInvariants (homRep A C) (U : Subgroup G)` the compact coefficient module
(topology `coeffTopology`), is a finite index set of copies of `M`:
* nonnegative degree `(m : ℕ)`: `(tateComplex M).X (m : ℤ)` is defeq to
  `(inhomogeneousCochains M).X m = ((Fin m → G ⧸ U) → M)`, a genuine `Pi`, so we
  take the product topology directly;
* strictly negative degree `.negSucc m`: `(tateComplex M).X (Int.negSucc m)` is
  defeq to `(groupHomology.inhomogeneousChains M).X m = ((Fin m → G ⧸ U) →₀ M)`, a
  `Finsupp` over the finite index type, whose topology we transport through
  `Finsupp.addEquivFunOnFinite` from the product topology.

(The term shapes are the ones recorded in
`CFT.Foundations.Annihilation.finite_tateComplex_X`.) -/
-- blueprint.tex dual:topological-pairing (a) (product topology on tateComplex terms)
@[reducible] noncomputable def termTopology :
    ∀ j : ℤ,
      TopologicalSpace ((tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).X j)
  | (m : ℕ) =>
      @Pi.topologicalSpace (Fin m → (G ⧸ (U : Subgroup G)))
        (fun _ => coeffMod A C U) (fun _ => coeffTopology A C hlc U)
  | .negSucc m =>
      TopologicalSpace.induced
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ (U : Subgroup G))) →₀ coeffMod A C U) ≃+
            ((Fin m → (G ⧸ (U : Subgroup G))) → coeffMod A C U))
        (@Pi.topologicalSpace (Fin m → (G ⧸ (U : Subgroup G)))
          (fun _ => coeffMod A C U) (fun _ => coeffTopology A C hlc U))

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- Each Tate-complex term is compact for `termTopology`: a product of copies of
the compact coefficient group (nonneg), or its homeomorphic `Finsupp` image (neg). -/
-- blueprint.tex dual:topological-pairing (a) (tateComplex terms compact)
theorem termTopology_compactSpace (j : ℤ) :
    @CompactSpace _ (termTopology A C hlc U j) := by
  let : TopologicalSpace (coeffMod A C U) := coeffTopology A C hlc U
  let : CompactSpace (coeffMod A C U) := coeffTopology_compactSpace A C hlc U
  match j with
  | (m : ℕ) => exact Pi.compactSpace
  | .negSucc m =>
      let : TopologicalSpace ((Fin m → (G ⧸ (U : Subgroup G))) →₀ coeffMod A C U) :=
        termTopology A C hlc U (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.compactSpace

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- Each Tate-complex term is Hausdorff for `termTopology`. -/
-- blueprint.tex dual:topological-pairing (a) (tateComplex terms Hausdorff)
theorem termTopology_t2Space (j : ℤ) :
    @T2Space _ (termTopology A C hlc U j) := by
  let : TopologicalSpace (coeffMod A C U) := coeffTopology A C hlc U
  let : T2Space (coeffMod A C U) := coeffTopology_t2Space A C hlc U
  match j with
  | (m : ℕ) => exact Pi.t2Space
  | .negSucc m =>
      let : TopologicalSpace ((Fin m → (G ⧸ (U : Subgroup G))) →₀ coeffMod A C U) :=
        termTopology A C hlc U (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.t2Space

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- Each Tate-complex term is a topological additive group for `termTopology`. -/
-- blueprint.tex dual:topological-pairing (a) (tateComplex terms topological add group)
theorem termTopology_isTopologicalAddGroup (j : ℤ) :
    @IsTopologicalAddGroup _ (termTopology A C hlc U j) _ := by
  let : TopologicalSpace (coeffMod A C U) := coeffTopology A C hlc U
  let : IsTopologicalAddGroup (coeffMod A C U) :=
    coeffTopology_topologicalAddGroup A C hlc U
  match j with
  | (m : ℕ) => exact Pi.isTopologicalAddGroup
  | .negSucc m =>
      let : TopologicalSpace
          ((tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).X
            (Int.negSucc m)) :=
        termTopology A C hlc U (Int.negSucc m)
      exact Topology.IsInducing.isTopologicalAddGroup
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ (U : Subgroup G))) →₀ coeffMod A C U) ≃+
            ((Fin m → (G ⧸ (U : Subgroup G))) → coeffMod A C U)) ⟨rfl⟩

end TermTopology

section DifferentialContinuity

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  (hlc : IsLevelCompact (homRep A C)) (U : OpenNormalSubgroup G)
  [Finite (G ⧸ (U : Subgroup G))]

private noncomputable abbrev coeffM : Rep ℤ (G ⧸ (U : Subgroup G)) :=
  Rep.quotientToInvariants (homRep A C) (U : Subgroup G)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Module.Finite ℤ A]
    [Finite (G ⧸ (U : Subgroup G))] in
/-- **Continuity of the finite-quotient action on the coefficient module**
(`dual:topological-pairing`(a), blueprint.tex ~8218–8235). For each
`h : G ⧸ U`, the action endomorphism `(Rep.quotientToInvariants (homRep A C) U).ρ h` of the
coefficient module `M = Hom(A,C)^U` is continuous for `coeffTopology`.

Choosing a lift `g : G` of `h`, the action `M.ρ ⟦g⟧` agrees (underlying value
`(homRep A C).ρ g`) with the level-compact action map
`CFT.ClassFormations.sigmaMap (homRep A C) g` from `C^U` to `C^U` (available
because `U` is normal, so `g⁻¹ U g = U`), which is continuous by
`hlc.continuous_sigmaMap`. -/
-- blueprint.tex dual:topological-pairing (a) (coefficient action continuous)
theorem coeffTopology_continuous_rho (h : G ⧸ (U : Subgroup G)) :
    @Continuous _ _ (coeffTopology A C hlc U) (coeffTopology A C hlc U)
      ⇑((coeffM A C U).ρ h) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective h
  have hσ : ∀ v : G, v ∈ U.toOpenSubgroup → g⁻¹ * v * g ∈ U.toOpenSubgroup := by
    intro v hv
    have hconj : g⁻¹ * v * (g⁻¹)⁻¹ ∈ (U : Subgroup G) :=
      (inferInstance : (U : Subgroup G).Normal).conj_mem v hv g⁻¹
    simpa using hconj
  have hfun : ⇑((coeffM A C U).ρ (QuotientGroup.mk g))
      = ⇑(sigmaMap (homRep A C) (U := U.toOpenSubgroup) (V := U.toOpenSubgroup) g hσ) := by
    funext x
    apply Subtype.ext
    rw [fixedRep_ρ_mk_coe, sigmaMap_apply]
  rw [hfun]
  exact hlc.continuous_sigmaMap U.toOpenSubgroup U.toOpenSubgroup g hσ

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Continuity of the nonnegative-degree Tate differential** (cochain
coboundary). For each `n : ℕ`, the inhomogeneous-cochain differential
`(inhomogeneousCochains M).d n (n+1)` — a finite ℤ-linear alternating sum of
reindexed evaluations and the coefficient action `M.ρ (g 0)` — is continuous for
the product topologies. -/
-- blueprint.tex dual:topological-pairing (a) (nonneg differential continuous)
theorem termTopology_continuous_cochain_d (n : ℕ) :
    @Continuous _ _ (termTopology A C hlc U (n : ℤ)) (termTopology A C hlc U ((n : ℤ) + 1))
      ⇑((tateComplex (coeffM A C U)).d (n : ℤ) ((n : ℤ) + 1)).hom := by
  let : TopologicalSpace (coeffMod A C U) := coeffTopology A C hlc U
  let : IsTopologicalAddGroup (coeffMod A C U) :=
    coeffTopology_topologicalAddGroup A C hlc U
  -- On nonnegative degrees the Tate differential is the inhomogeneous-cochain
  -- coboundary (`tateComplex_d_ofNat`, `inhomogeneousCochains.d_def`), and both
  -- terms carry the `Pi` product topology.
  rw [tateComplex_d_ofNat, groupCohomology.inhomogeneousCochains.d_def]
  change @Continuous ((Fin n → (G ⧸ (U : Subgroup G))) → coeffMod A C U)
      ((Fin (n + 1) → (G ⧸ (U : Subgroup G))) → coeffMod A C U)
      Pi.topologicalSpace Pi.topologicalSpace
      ⇑(inhomogeneousCochains.d (coeffM A C U) n).hom
  -- Reduce to continuity in each output coordinate `g : Fin (n+1) → G/U`.
  refine continuous_pi (fun g => ?_)
  -- Each output coordinate is `M.ρ (g 0) (f (·∘succ)) + Σ_j (-1)^(j+1) • f (contractNth …)`.
  simp only [_root_.inhomogeneousCochains.d_hom_apply]
  refine Continuous.add ?_ (continuous_finsetSum _ (fun j _ => ?_))
  · exact (coeffTopology_continuous_rho A C hlc U (g 0)).comp (continuous_apply _)
  -- Each summand `f ↦ (-1)^(j+1) • f (contractNth …)` is continuous: the module
  -- `ℤ`-scalar action agrees with the additive-group `zsmul` (`int_smul_eq_zsmul`),
  -- whose continuity is `continuous_zsmul`.
  · have hev : Continuous (fun a : (Fin n → (G ⧸ (U : Subgroup G))) → coeffMod A C U =>
        a (Fin.contractNth j (· * ·) g)) := continuous_apply _
    have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp hev
    convert hz using 2 with a
    simp only [Function.comp_apply]
    exact int_smul_eq_zsmul (Rep.hV2 (coeffM A C U))
      ((-1 : ℤ) ^ ((j : ℕ) + 1)) (a (Fin.contractNth j (· * ·) g))

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Continuity of the strictly-negative-degree Tate differential** (chain
boundary). For each `m : ℕ`, the inhomogeneous-chain differential
`(inhomogeneousChains M).d (m+1) m` — the `Finsupp` boundary, transported through
`Finsupp.equivFunOnFinite`, again a finite ℤ-linear alternating sum of reindexed
evaluations and inverse coefficient actions — is continuous for the (transported)
product topologies. -/
-- blueprint.tex dual:topological-pairing (a) (neg differential continuous)
theorem termTopology_continuous_chain_d (m : ℕ) :
    @Continuous _ _ (termTopology A C hlc U (-(m + 2 : ℤ))) (termTopology A C hlc U (-(m + 1 : ℤ)))
      ⇑((tateComplex (coeffM A C U)).d (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom := by
  -- Length (~80 lines). Necessary as written: the negative-degree terms are `Finsupp`s whose
  -- topology is transported through `Finsupp.addEquivFunOnFinite`, so continuity goes
  -- coordinatewise, through the singleton decomposition of `x`, and then summand by summand of
  -- `d_single` (the inverse-action face and the alternating `contractNth` faces, the latter
  -- bridged from the `Rep` ℤ-action to `zsmul`). Extractable: "a linear map between finite
  -- `Finsupp`s with the transported product topologies is continuous iff it is on singletons"
  -- — a Mathlib-shaped lemma with this one consumer, not extracted here. Construction: the
  -- non-instance `termTopology` forces the `@Continuous` bookkeeping. Strategy: direct.
  classical
  let τM : TopologicalSpace (coeffMod A C U) := coeffTopology A C hlc U
  have : IsTopologicalAddGroup (coeffMod A C U) :=
    coeffTopology_topologicalAddGroup A C hlc U
  let tDomX : TopologicalSpace ((tateComplex (coeffM A C U)).X (-(m + 2 : ℤ))) :=
    termTopology A C hlc U (-(m + 2 : ℤ))
  let tCodX : TopologicalSpace ((tateComplex (coeffM A C U)).X (-(m + 1 : ℤ))) :=
    termTopology A C hlc U (-(m + 1 : ℤ))
  let tDom : TopologicalSpace ((Fin (m + 1) → (G ⧸ (U : Subgroup G))) →₀ coeffMod A C U) :=
    termTopology A C hlc U (-(m + 2 : ℤ))
  let tCod : TopologicalSpace ((Fin m → (G ⧸ (U : Subgroup G))) →₀ coeffMod A C U) :=
    termTopology A C hlc U (-(m + 1 : ℤ))
  -- The strictly-negative Tate differential is the inhomogeneous-chains boundary `d M m`.
  have hdhom :
      ⇑((tateComplex (coeffM A C U)).d (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom
        = ⇑(groupHomology.inhomogeneousChains.d (coeffM A C U) m).hom := by
    rw [tateComplex_d_neg, groupHomology.inhomogeneousChains.d_def]
    rfl
  -- Abbreviations for the two `Finsupp` index types and their transporting `AddEquiv`s.
  set eD : ((Fin (m + 1) → (G ⧸ (U : Subgroup G))) →₀ coeffMod A C U) ≃+
      ((Fin (m + 1) → (G ⧸ (U : Subgroup G))) → coeffMod A C U) :=
    Finsupp.addEquivFunOnFinite with hEDdef
  set eC : ((Fin m → (G ⧸ (U : Subgroup G))) →₀ coeffMod A C U) ≃+
      ((Fin m → (G ⧸ (U : Subgroup G))) → coeffMod A C U) :=
    Finsupp.addEquivFunOnFinite with hECdef
  -- The two term topologies are (definitionally) the induced product topologies.
  have hDomEq : termTopology A C hlc U (-(m + 2 : ℤ))
      = TopologicalSpace.induced eD Pi.topologicalSpace := rfl
  have hCodEq : termTopology A C hlc U (-(m + 1 : ℤ))
      = TopologicalSpace.induced eC Pi.topologicalSpace := rfl
  -- It suffices to prove continuity of `d M m` for the transported topologies.
  refine Continuous.congr ?_ (fun x => (congrFun hdhom x).symm)
  -- Coordinate evaluations `x ↦ x g` on the induced domain topology are continuous.
  have hDomEval : ∀ g : Fin (m + 1) → (G ⧸ (U : Subgroup G)),
      @Continuous _ _ (termTopology A C hlc U (-(m + 2 : ℤ))) τM
        (fun x : (Fin (m + 1) → (G ⧸ (U : Subgroup G))) →₀ coeffMod A C U => x g) := by
    intro g
    have he : @Continuous _ _ (termTopology A C hlc U (-(m + 2 : ℤ))) Pi.topologicalSpace
        (⇑eD) := by
      rw [hDomEq]; exact continuous_induced_dom
    exact (continuous_apply g).comp he
  -- Continuity into the induced codomain reduces to each coordinate `t`.
  rw [hCodEq]
  refine continuous_induced_rng.mpr (continuous_pi (fun t => ?_))
  -- Reduce `(d M m x) t` to a finite sum of continuous singleton contributions.
  have hcoord : (fun x : (Fin (m + 1) → (G ⧸ (U : Subgroup G))) →₀ coeffMod A C U =>
        (eC ((groupHomology.inhomogeneousChains.d (coeffM A C U) m).hom x)) t)
      = fun x => ∑ g : Fin (m + 1) → (G ⧸ (U : Subgroup G)),
          ((groupHomology.inhomogeneousChains.d (coeffM A C U) m).hom
            (Finsupp.single g (x g))) t := by
    funext x
    change ((groupHomology.inhomogeneousChains.d (coeffM A C U) m).hom x) t = _
    conv_lhs => rw [(Finsupp.univ_sum_single x).symm]
    rw [map_sum, Finsupp.finsetSum_apply]
  refine Continuous.congr ?_ (fun x => (congrFun hcoord x).symm)
  refine continuous_finsetSum Finset.univ (fun g _ => ?_)
  -- Expand the `t`-coefficient of `d (single g (x g))` via `d_single`, in place so the
  -- module scalar action is kept in the form produced by `d_single`.
  -- Expand the `t`-coefficient of `d (single g (x g))` via `d_single` (rewritten under the binder
  -- with `conv`, since `d_single` fires only through the concrete-category coercion).
  conv in ((groupHomology.inhomogeneousChains.d (coeffM A C U) m).hom _) =>
    rw [groupHomology.inhomogeneousChains.d_single]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  -- Each summand is continuous in `x` (through the continuous coordinate `x ↦ x g`).
  refine Continuous.add ?_ ?_
  · by_cases h : (fun i => g i.succ) = t
    · simp only [ite_eq_left h]
      exact (coeffTopology_continuous_rho A C hlc U (g 0)⁻¹).comp (hDomEval g)
    · simp only [ite_eq_right h]; exact continuous_const
  · refine continuous_finsetSum Finset.univ (fun j _ => ?_)
    by_cases h : Fin.contractNth j (· * ·) g = t
    · simp only [ite_eq_left h]
      -- Goal: `Continuous (fun x => (-1)^(j+1) • (x g))`, `•` the coefficient module ℤ-action
      -- carried through `d_single` (the Tate-chain `Rep`-module action `(coeffM A C U).hV2`).
      -- This is only *propositionally* (not definitionally) the additive-group `zsmul`, so we
      -- prove continuity for the `zsmul` action (`continuous_zsmul`, precomposed with the
      -- continuous coordinate map `hDomEval g`) and bridge pointwise to the module action via
      -- `int_smul_eq_zsmul` with the exact module instance `(coeffM A C U).hV2` (all ℤ-module
      -- structures on an `AddCommGroup` agree).
      have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp (hDomEval g)
      refine hz.congr (fun x => ?_)
      -- BUMP (A.1): `Function.comp_apply` is rfl; `simp only` refuses the goal at implicit
      -- transparency, so close it directly.
      exact (int_smul_eq_zsmul (coeffM A C U).hV2 _ _).symm
    · simp only [ite_eq_right h]; exact continuous_const

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Continuity of the norm-seam Tate differential** `d (-1) 0 = Rep.tateNorm M`.
The Tate norm `Σ_{h ∈ G/U} h·(-)` is a finite sum of continuous action maps
(`coeffTopology_continuous_rho`), hence continuous for the product topologies. -/
-- blueprint.tex dual:topological-pairing (a) (norm-seam differential continuous)
theorem termTopology_continuous_tateNorm :
    @Continuous _ _ (termTopology A C hlc U (-1)) (termTopology A C hlc U 0)
      ⇑((tateComplex (coeffM A C U)).d (-1) 0).hom := by
  -- Length (~50 lines). Necessary: the norm seam goes through the `Unique` index
  -- `Fin 0 → G/U`, so the Tate norm is computed on a chain (`hval`) before the transported
  -- topology can be compared with the product one. No general lemma beyond `hnorm` (continuity
  -- of `ρ.norm` from that of each `ρ h`, a one-line `continuous_finsetSum`); no construction
  -- problem; direct strategy.
  let : TopologicalSpace (coeffMod A C U) := coeffTopology A C hlc U
  let : IsTopologicalAddGroup (coeffMod A C U) :=
    coeffTopology_topologicalAddGroup A C hlc U
  -- Pin the `ℤ`-module instance of the coefficient carrier to the one carried by
  -- the representation (its `hV2`), so `Representation.norm` elaborates against the
  -- same instance that `(coeffM A C U).ρ` uses (avoiding the `AddCommGroup.toIntModule`
  -- vs `hV2` clash for `Rep ℤ`).
  let : Module ℤ (coeffMod A C U) := (coeffM A C U).hV2
  -- Continuity of the coefficient norm `M.ρ.norm = ∑_{h ∈ G/U} M.ρ h`.
  have hnorm : @Continuous _ _ (coeffTopology A C hlc U) (coeffTopology A C hlc U)
      ⇑((coeffM A C U).ρ.norm) := by
    have hval : ⇑((coeffM A C U).ρ.norm)
        = fun x => ∑ h : G ⧸ (U : Subgroup G), (coeffM A C U).ρ h x := by
      funext x
      rw [Representation.norm, LinearMap.sum_apply]
    rw [hval]
    exact continuous_finsetSum Finset.univ
      (fun h _ => coeffTopology_continuous_rho A C hlc U h)
  -- Register the domain/codomain topologies as instances so we can use the
  -- instance-based `Continuous` API (`.comp`, `continuous_induced_dom`, `.congr`).
  let tD : TopologicalSpace ((Fin 0 → (G ⧸ (U : Subgroup G))) →₀ coeffMod A C U) :=
    termTopology A C hlc U (-1)
  -- The seam differential is the Tate norm; move to the instance-based `Continuous`.
  rw [tateComplex_d_neg_one]
  change Continuous ⇑((coeffM A C U).tateNorm.hom)
  -- The domain carries the topology induced by `Finsupp.addEquivFunOnFinite`.
  set e := (Finsupp.addEquivFunOnFinite :
      ((Fin 0 → (G ⧸ (U : Subgroup G))) →₀ coeffMod A C U) ≃+
        ((Fin 0 → (G ⧸ (U : Subgroup G))) → coeffMod A C U)) with he
  -- Value of the Tate norm on a finite chain over the singleton index `Fin 0 → G/U`:
  -- the constant function `_ ↦ N_{G/U}(f default)`.
  have hval : ∀ f : (Fin 0 → (G ⧸ (U : Subgroup G))) →₀ coeffMod A C U,
      ⇑((coeffM A C U).tateNorm.hom) f = fun _ : (Fin 0 → (G ⧸ (U : Subgroup G))) =>
        (coeffM A C U).ρ.norm (f default) := by
    intro f
    rw [Rep.tateNorm_eq]
    funext y
    simp only [ModuleCat.hom_ofHom, Finsupp.lsum_apply]
    rw [Finsupp.sum_fintype _ _ (fun _ => map_zero _), Fintype.sum_unique, LinearMap.pi_apply]
    -- `Fintype.sum_unique` and the target lambda pick different `Inhabited` instances
    -- for the singleton index `Fin 0 → G/U`; they agree by `Subsingleton.elim`.
    exact congrArg _ (congrArg _ (Subsingleton.elim _ _))
  -- The transported map `ψ : (Fin 0 → G/U) → M ⟶ ...`, `ψ F = _ ↦ N_{G/U}(F default)`,
  -- is continuous coordinatewise: each coordinate is `N_{G/U} ∘ (eval default)`.
  have hψ : Continuous
      (fun F : (Fin 0 → (G ⧸ (U : Subgroup G))) → coeffMod A C U =>
        fun _ : (Fin 0 → (G ⧸ (U : Subgroup G))) => (coeffM A C U).ρ.norm (F default)) := by
    apply continuous_pi
    intro _
    exact hnorm.comp (continuous_apply default)
  -- `φ = ψ ∘ e`: on `f`, `(e f) default = f default`, so both give `_ ↦ N(f default)`;
  -- transfer continuity of `ψ ∘ e` to the seam via `Continuous.congr` (value-defeq).
  refine (hψ.comp continuous_induced_dom).congr (fun f => ?_)
  rw [hval]
  funext _
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Continuity of every Tate-complex differential** (`dual:topological-pairing`(a),
blueprint.tex ~8218–8235). For all `i j : ℤ`, the differential
`(tateComplex M).d i j`, `M := Rep.quotientToInvariants (homRep A C) U`, is continuous for the
product topologies `termTopology` on the terms.

Differentials off the successor relation vanish (`HomologicalComplex.shape`,
continuous as the constant zero map); on the relation `j = i + 1` the three
nonzero shapes are the cochain coboundary (nonnegative degrees), the chain
boundary (strictly negative degrees), and the norm seam `d (-1) 0`, dispatched to
`termTopology_continuous_cochain_d`, `termTopology_continuous_chain_d`, and
`termTopology_continuous_tateNorm` via `tateComplex_d_ofNat`, `tateComplex_d_neg`,
and `tateComplex_d_neg_one`. -/
-- blueprint.tex dual:topological-pairing (a) (all Tate differentials continuous)
theorem termTopology_continuous_d (i j : ℤ) :
    @Continuous _ _ (termTopology A C hlc U i) (termTopology A C hlc U j)
      ⇑((tateComplex (coeffM A C U)).d i j).hom := by
  by_cases hij : (ComplexShape.up ℤ).Rel i j
  · rw [ComplexShape.up_Rel] at hij
    subst hij
    match i with
    | (n : ℕ) =>
        exact termTopology_continuous_cochain_d A C hlc U n
    | Int.negSucc n =>
        match n with
        | 0 =>
            rw [show (Int.negSucc 0) = (-1 : ℤ) from rfl,
              show ((-1 : ℤ) + 1) = 0 from by ring]
            exact termTopology_continuous_tateNorm A C hlc U
        | Nat.succ m =>
            rw [show (Int.negSucc (m + 1)) = (-(m + 2 : ℤ)) from rfl,
              show (-(m + 2 : ℤ) + 1) = (-(m + 1 : ℤ)) from by ring]
            exact termTopology_continuous_chain_d A C hlc U m
  · rw [HomologicalComplex.shape _ i j hij, ModuleCat.hom_zero]
    exact @continuous_const _ _ (termTopology A C hlc U i) (termTopology A C hlc U j) 0

end DifferentialContinuity

section HomologyModel

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  (hlc : IsLevelCompact (homRep A C)) (U : OpenNormalSubgroup G)
  [Finite (G ⧸ (U : Subgroup G))] (i : ℤ)

/-- **Short complex of the finite Tate complex at degree `i`**
(`dual:topological-pairing`(a), blueprint.tex ~8218–8235). The degree-`i` short
complex `(tateComplex M).sc i`, `M := coeffM A C U`, whose homology *is* (defeq)
the finite Tate layer `(tateCohomologyFunctor i).obj M`. Its maps are
`sc.f = d (i-1) i` and `sc.g = d i (i+1)` (up to the `sc` API), used below to
cut out the concrete cocycles/coboundaries model. -/
-- blueprint.tex dual:topological-pairing (a) (degree-i short complex)
noncomputable abbrev finiteLayerSc : ShortComplex (ModuleCat ℤ) :=
  (tateComplex (coeffM A C U)).sc i

/-- **Cocycles `Zⁱ = ker(sc.g)`** of the finite Tate layer, a submodule of the
degree-`i` term `(tateComplex M).X i`. -/
-- blueprint.tex dual:topological-pairing (a) (concrete cocycles Zⁱ)
noncomputable abbrev finiteLayerCycles :
    Submodule ℤ ((finiteLayerSc A C U i).X₂) :=
  LinearMap.ker (finiteLayerSc A C U i).g.hom

/-- **Concrete subquotient model `Zⁱ/Bⁱ`** of the finite Tate layer
(`dual:topological-pairing`(a), blueprint.tex ~8218–8235): the Mathlib explicit
homology model `ker sc.g ⧸ range sc.moduleCatToCycles`
(`ShortComplex.moduleCatHomologyIso`). The compact-Hausdorff topological-group
structure of the finite layer is built on this concrete quotient (steps 1–3 of
`dual-3-2-2-1-2-1`) and transported across `finiteLayerHomologyEquiv`. -/
-- blueprint.tex dual:topological-pairing (a) (concrete Zⁱ/Bⁱ layer)
noncomputable abbrev finiteLayerQuot : Type :=
  ↑(finiteLayerSc A C U i).moduleCatLeftHomologyData.H

/-- **`AddEquiv` from the abstract finite layer to the concrete model**
(`dual:topological-pairing`(a), blueprint.tex ~8218–8235). The finite Tate layer
`(tateCohomologyFunctor i).obj M` is (defeq) the homology `sc.homology`, and
Mathlib's `ShortComplex.moduleCatHomologyIso` identifies it linearly with the
concrete quotient `Zⁱ/Bⁱ = finiteLayerQuot`. We package that identification as
an additive equivalence, along which `dual-3-2-2-1-2-2` transports the
compact-Hausdorff topological-group instances onto the abstract layer. -/
-- blueprint.tex dual:topological-pairing (a) (abstract layer ≃+ Zⁱ/Bⁱ)
noncomputable def finiteLayerHomologyEquiv :
    (tateCohomologyFunctor i).obj (coeffM A C U) ≃+ finiteLayerQuot A C U i :=
  (ShortComplex.moduleCatHomologyIso (finiteLayerSc A C U i)).toLinearEquiv.toAddEquiv

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Finite (G ⧸ (U : Subgroup G))] in
/-- `finiteLayerHomologyEquiv` evaluates as `moduleCatHomologyIso.hom` (the API consumers
rewrite with instead of unfolding the definition). -/
theorem finiteLayerHomologyEquiv_apply (x : (tateCohomologyFunctor i).obj (coeffM A C U)) :
    finiteLayerHomologyEquiv A C U i x
      = (ShortComplex.moduleCatHomologyIso (finiteLayerSc A C U i)).hom.hom x :=
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **The cocycles `Zⁱ` form a closed subset** of the degree-`i` term
(`dual:topological-pairing`(a), blueprint.tex ~8218–8235). For `termTopology` on
the terms, `finiteLayerCycles = ker (sc.g)` is the preimage of `{0}` under the
continuous additive map `sc.g = (tateComplex M).d i (i+1)`
(`termTopology_continuous_d`) into the Hausdorff term `X₃`
(`termTopology_t2Space`), hence closed. -/
-- blueprint.tex dual:topological-pairing (a) (cocycles Zⁱ closed)
theorem termTopology_isClosed_cycles :
    @IsClosed _ (termTopology A C hlc U i)
      (finiteLayerCycles A C U i : Set ((finiteLayerSc A C U i).X₂)) := by
  let tX₂ : TopologicalSpace ((finiteLayerSc A C U i).X₂) := termTopology A C hlc U i
  let tX₃ : TopologicalSpace ((finiteLayerSc A C U i).X₃) :=
    termTopology A C hlc U ((ComplexShape.up ℤ).next i)
  have hT2 : @T2Space _ tX₃ := termTopology_t2Space A C hlc U _
  have hcont : @Continuous _ _ tX₂ tX₃ ⇑(finiteLayerSc A C U i).g.hom :=
    termTopology_continuous_d A C hlc U i ((ComplexShape.up ℤ).next i)
  have hset : (finiteLayerCycles A C U i : Set ((finiteLayerSc A C U i).X₂)) =
      ⇑(finiteLayerSc A C U i).g.hom ⁻¹' {0} := by
    ext x
    simp only [finiteLayerCycles, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [hset]
  exact @IsClosed.preimage _ _ tX₂ tX₃ _ hcont _
    (@isClosed_singleton _ tX₃ (@T2Space.t1Space _ tX₃ hT2)
      (0 : (finiteLayerSc A C U i).X₃))

/-- The subspace topology on the cocycles `Zⁱ = finiteLayerCycles`, induced from
`termTopology` on the degree-`i` term. Used to state the compact-Hausdorff
topological-group instances that `dual-3-2-2-1-2-1-3` consumes. -/
-- blueprint.tex dual:topological-pairing (a) (subspace topology on Zⁱ)
@[reducible] noncomputable def cyclesTopology :
    TopologicalSpace ↥(finiteLayerCycles A C U i) :=
  TopologicalSpace.induced Subtype.val (termTopology A C hlc U i)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **`Zⁱ` is compact** for `cyclesTopology`: it is a closed subset
(`termTopology_isClosed_cycles`) of the compact term `X₂`
(`termTopology_compactSpace`). -/
-- blueprint.tex dual:topological-pairing (a) (cocycles Zⁱ compact)
theorem termTopology_cycles_compactSpace :
    @CompactSpace _ (cyclesTopology A C hlc U i) := by
  let tX₂ : TopologicalSpace ((finiteLayerSc A C U i).X₂) := termTopology A C hlc U i
  have : @CompactSpace _ tX₂ := termTopology_compactSpace A C hlc U i
  have hcl : @IsClosed _ tX₂ (finiteLayerCycles A C U i : Set _) :=
    termTopology_isClosed_cycles A C hlc U i
  exact isCompact_iff_compactSpace.mp hcl.isCompact

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **`Zⁱ` is Hausdorff** for `cyclesTopology`: a subspace of the Hausdorff term
`X₂` (`termTopology_t2Space`). -/
-- blueprint.tex dual:topological-pairing (a) (cocycles Zⁱ Hausdorff)
theorem termTopology_cycles_t2Space :
    @T2Space _ (cyclesTopology A C hlc U i) := by
  let tX₂ : TopologicalSpace ((finiteLayerSc A C U i).X₂) := termTopology A C hlc U i
  have : @T2Space _ tX₂ := termTopology_t2Space A C hlc U i
  exact inferInstance

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **`Zⁱ` is a topological additive group** for `cyclesTopology`: a submodule
(hence additive subgroup) of the topological additive group term `X₂`
(`termTopology_isTopologicalAddGroup`, `Submodule.isTopologicalAddGroup`). -/
-- blueprint.tex dual:topological-pairing (a) (cocycles Zⁱ topological add group)
theorem termTopology_cycles_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (cyclesTopology A C hlc U i) _ := by
  let tX₂ : TopologicalSpace ((finiteLayerSc A C U i).X₂) := termTopology A C hlc U i
  have : @IsTopologicalAddGroup _ tX₂ _ := termTopology_isTopologicalAddGroup A C hlc U i
  exact Submodule.isTopologicalAddGroup (finiteLayerCycles A C U i)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Continuity of the boundary corestriction `moduleCatToCycles`**
(`dual:topological-pairing`(a), blueprint.tex ~8218–8235). The canonical map
`Bⁱ`-generator `sc.moduleCatToCycles = sc.f.hom.codRestrict (ker sc.g.hom)` from
the degree-`(i-1)` term `X₁ = (tateComplex M).X (prev i)` into the cocycles
`Zⁱ = ker sc.g.hom` is continuous for `termTopology` on `X₁` and the subspace
`cyclesTopology` on `Zⁱ`. Continuity into the induced subtype topology is
equivalent to continuity of the composite with the inclusion `Subtype.val`, and
that composite is (defeq) `sc.f.hom = (tateComplex M).d (prev i) i`, continuous by
`termTopology_continuous_d`. -/
-- blueprint.tex dual:topological-pairing (a) (moduleCatToCycles continuous)
theorem termTopology_continuous_moduleCatToCycles :
    @Continuous _ _ (termTopology A C hlc U ((ComplexShape.up ℤ).prev i))
      (cyclesTopology A C hlc U i)
      ⇑(finiteLayerSc A C U i).moduleCatToCycles := by
  let tX₁ : TopologicalSpace ((finiteLayerSc A C U i).X₁) :=
    termTopology A C hlc U ((ComplexShape.up ℤ).prev i)
  let tX₂ : TopologicalSpace ((finiteLayerSc A C U i).X₂) := termTopology A C hlc U i
  -- Continuity into the induced subtype topology ↔ continuity of `val ∘ (-)`.
  refine continuous_induced_rng.mpr ?_
  -- `Subtype.val ∘ moduleCatToCycles = sc.f.hom = d (prev i) i` (up to sc-API defeq).
  exact termTopology_continuous_d A C hlc U ((ComplexShape.up ℤ).prev i) i

-- blueprint.tex dual:topological-pairing (a) (concrete coboundaries Bⁱ)
/-- **Coboundaries `Bⁱ = range moduleCatToCycles`** as a submodule of the cocycles
`Zⁱ = finiteLayerCycles`. The explicit `.module` argument keeps the `ℤ`-module instance on
the `ker`-carrier consistent with the `Submodule`-`.module` instance used by
`moduleCatToCycles` (avoiding the `AddCommGroup.toIntModule` diamond), matching
`finiteLayerQuot`'s `moduleCatLeftHomologyData` quotient. -/
noncomputable abbrev finiteLayerBoundaries :=
  @LinearMap.range ℤ ℤ _ _ _ _ _ _ _
    (LinearMap.ker (finiteLayerSc A C U i).g.hom).module (RingHom.id ℤ) _
    (finiteLayerSc A C U i).moduleCatToCycles

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **The coboundaries `Bⁱ` are compact, hence closed in the cocycles `Zⁱ`**
(`dual:topological-pairing`(a), blueprint.tex ~8218–8235). The coboundary
submodule `Bⁱ = range sc.moduleCatToCycles ⊆ Zⁱ` is the continuous image
(`termTopology_continuous_moduleCatToCycles`) of the *compact* degree-`(i-1)` term
`X₁` (`termTopology_compactSpace`), hence compact (`isCompact_range`); a compact
subset of the Hausdorff cocycles (`termTopology_cycles_t2Space`) is closed
(`IsCompact.isClosed`).

This is the closed-coboundaries input `dual-3-2-2-1-2-1-3` needs to build the
Hausdorff quotient topology on `Zⁱ/Bⁱ` via `Submodule.t3_quotient_of_isClosed`. -/
-- blueprint.tex dual:topological-pairing (a) (coboundaries Bⁱ closed in Zⁱ)
theorem termTopology_isClosed_boundaries :
    @IsClosed _ (cyclesTopology A C hlc U i)
      (SetLike.coe (finiteLayerBoundaries A C U i)) := by
  let tCyc : TopologicalSpace ↥(finiteLayerCycles A C U i) := cyclesTopology A C hlc U i
  let tX₁ : TopologicalSpace ((finiteLayerSc A C U i).X₁) :=
    termTopology A C hlc U ((ComplexShape.up ℤ).prev i)
  have hcompact : @CompactSpace _ tX₁ :=
    termTopology_compactSpace A C hlc U ((ComplexShape.up ℤ).prev i)
  have hT2 : @T2Space _ tCyc := termTopology_cycles_t2Space A C hlc U i
  have hcont := termTopology_continuous_moduleCatToCycles A C hlc U i
  have hset : SetLike.coe (finiteLayerBoundaries A C U i)
      = Set.range ⇑(finiteLayerSc A C U i).moduleCatToCycles :=
    @LinearMap.coe_range ℤ ℤ _ _ _ _ _ _ _
      (LinearMap.ker (finiteLayerSc A C U i).g.hom).module (RingHom.id ℤ) _
      (finiteLayerSc A C U i).moduleCatToCycles
  rw [hset]
  exact (@isCompact_range _ _ tX₁ tCyc hcompact _ hcont).isClosed

-- blueprint.tex dual:topological-pairing (a) (quotient topology on Zⁱ/Bⁱ)
/-- **Quotient topology on the concrete finite layer `Zⁱ/Bⁱ`**
(`dual:topological-pairing`(a), blueprint.tex ~8218–8235). `finiteLayerQuot A C U i`
is defeq to the `Submodule` quotient `↥(finiteLayerCycles A C U i) ⧸ Bⁱ`, where
`Bⁱ = finiteLayerBoundaries A C U i`; we give it the quotient topology of the
cocycles' subspace topology `cyclesTopology` via
`QuotientModule.Quotient.topologicalSpace`. -/
@[reducible] noncomputable def quotTopology :
    TopologicalSpace (finiteLayerQuot A C U i) :=
  @QuotientModule.Quotient.topologicalSpace ℤ ↥(finiteLayerCycles A C U i) _ _
    (LinearMap.ker (finiteLayerSc A C U i).g.hom).module
    (cyclesTopology A C hlc U i) (finiteLayerBoundaries A C U i)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **The finite layer `Zⁱ/Bⁱ` is compact** for `quotTopology`
(`dual:topological-pairing`(a), blueprint.tex ~8218–8235): the quotient of the
compact cocycles `Zⁱ` (`termTopology_cycles_compactSpace`) by `Bⁱ`
(`Quotient.compactSpace`, since the quotient topology *is* the `Setoid` quotient
topology of the compact cocycles). -/
-- blueprint.tex dual:topological-pairing (a) (finite layer Zⁱ/Bⁱ compact)
theorem quotTopology_compactSpace :
    @CompactSpace _ (quotTopology A C hlc U i) := by
  let tCyc : TopologicalSpace ↥(finiteLayerCycles A C U i) := cyclesTopology A C hlc U i
  have : @CompactSpace _ tCyc := termTopology_cycles_compactSpace A C hlc U i
  exact @Quotient.compactSpace _ tCyc _ _

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **The finite layer `Zⁱ/Bⁱ` is a topological additive group** for `quotTopology`
(`dual:topological-pairing`(a), blueprint.tex ~8218–8235): the quotient of the
topological additive group `Zⁱ` (`termTopology_cycles_isTopologicalAddGroup`) by
the submodule `Bⁱ` (`Submodule.isTopologicalAddGroup_quotient`). -/
-- blueprint.tex dual:topological-pairing (a) (finite layer Zⁱ/Bⁱ topological add group)
theorem quotTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup (finiteLayerQuot A C U i) (quotTopology A C hlc U i) _ := by
  let tCyc : TopologicalSpace ↥(finiteLayerCycles A C U i) := cyclesTopology A C hlc U i
  have : @IsTopologicalAddGroup _ tCyc _ :=
    termTopology_cycles_isTopologicalAddGroup A C hlc U i
  exact @Submodule.isTopologicalAddGroup_quotient ℤ ↥(finiteLayerCycles A C U i) _ _
      (LinearMap.ker (finiteLayerSc A C U i).g.hom).module tCyc
      (finiteLayerBoundaries A C U i) _

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **The finite layer `Zⁱ/Bⁱ` is Hausdorff** for `quotTopology`
(`dual:topological-pairing`(a), blueprint.tex ~8218–8235): the quotient of the
Hausdorff topological additive group `Zⁱ` by the **closed** submodule `Bⁱ`
(`termTopology_isClosed_boundaries`) is `T3Space` by
`Submodule.t3_quotient_of_isClosed`, hence `T2Space`. -/
-- blueprint.tex dual:topological-pairing (a) (finite layer Zⁱ/Bⁱ Hausdorff)
theorem quotTopology_t2Space :
    @T2Space (finiteLayerQuot A C U i) (quotTopology A C hlc U i) := by
  let tCyc : TopologicalSpace ↥(finiteLayerCycles A C U i) := cyclesTopology A C hlc U i
  have : @IsTopologicalAddGroup _ tCyc _ :=
    termTopology_cycles_isTopologicalAddGroup A C hlc U i
  have hcl : IsClosed (SetLike.coe (finiteLayerBoundaries A C U i)) :=
    termTopology_isClosed_boundaries A C hlc U i
  have h3 := @Submodule.t3_quotient_of_isClosed ℤ ↥(finiteLayerCycles A C U i) _ _
      (LinearMap.ker (finiteLayerSc A C U i).g.hom).module tCyc
      (finiteLayerBoundaries A C U i) _ hcl
  exact @T25Space.t2Space (finiteLayerQuot A C U i) (quotTopology A C hlc U i)
    (@T3Space.t25Space (finiteLayerQuot A C U i) (quotTopology A C hlc U i) h3)

/-- **Topology on the abstract finite Tate layer** `(tateCohomologyFunctor i).obj M`,
`M := coeffM A C U` (`dual:topological-pairing`(a), blueprint.tex ~8218–8235).
Transported from the concrete compact-Hausdorff topological-group model `Zⁱ/Bⁱ`
(`quotTopology`) across the additive equivalence `finiteLayerHomologyEquiv`, as the
induced topology `TopologicalSpace.induced ⇑finiteLayerHomologyEquiv quotTopology`.
With this topology `finiteLayerHomologyEquiv` is inducing by `rfl`. Packaged under a
stable name for `dual-3-2-2-2` (transition continuity) and `dual-3-2-3` (limit
assembly). -/
-- blueprint.tex dual:topological-pairing (a) (abstract finite layer topology)
@[reducible] noncomputable def finiteLayerHomologyTopology :
    TopologicalSpace ((tateCohomologyFunctor i).obj (coeffM A C U)) :=
  TopologicalSpace.induced ⇑(finiteLayerHomologyEquiv A C U i) (quotTopology A C hlc U i)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **The abstract finite Tate layer is compact** for `finiteLayerHomologyTopology`
(`dual:topological-pairing`(a), blueprint.tex ~8218–8235). Transported across the
homeomorphism `finiteLayerHomologyEquiv : layer ≃ₜ Zⁱ/Bⁱ` (inducing by `rfl`) from
the compact concrete model (`quotTopology_compactSpace`), same pattern as
`termTopology_compactSpace`. -/
-- blueprint.tex dual:topological-pairing (a) (abstract finite layer compact)
theorem finiteLayerHomologyTopology_compactSpace :
    @CompactSpace _ (finiteLayerHomologyTopology A C hlc U i) := by
  let tQ : TopologicalSpace (finiteLayerQuot A C U i) := quotTopology A C hlc U i
  have : @CompactSpace _ tQ := quotTopology_compactSpace A C hlc U i
  let : TopologicalSpace ((tateCohomologyFunctor i).obj (coeffM A C U)) :=
    finiteLayerHomologyTopology A C hlc U i
  exact (Equiv.toHomeomorphOfIsInducing
    (finiteLayerHomologyEquiv A C U i).toEquiv ⟨rfl⟩).symm.compactSpace

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **The abstract finite Tate layer is Hausdorff** for `finiteLayerHomologyTopology`
(`dual:topological-pairing`(a), blueprint.tex ~8218–8235). Transported across the
homeomorphism `finiteLayerHomologyEquiv` (inducing by `rfl`) from the Hausdorff
concrete model (`quotTopology_t2Space`), same pattern as `termTopology_t2Space`. -/
-- blueprint.tex dual:topological-pairing (a) (abstract finite layer Hausdorff)
theorem finiteLayerHomologyTopology_t2Space :
    @T2Space _ (finiteLayerHomologyTopology A C hlc U i) := by
  let tQ : TopologicalSpace (finiteLayerQuot A C U i) := quotTopology A C hlc U i
  have : @T2Space _ tQ := quotTopology_t2Space A C hlc U i
  let : TopologicalSpace ((tateCohomologyFunctor i).obj (coeffM A C U)) :=
    finiteLayerHomologyTopology A C hlc U i
  exact (Equiv.toHomeomorphOfIsInducing
    (finiteLayerHomologyEquiv A C U i).toEquiv ⟨rfl⟩).symm.t2Space

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **The abstract finite Tate layer is a topological additive group** for
`finiteLayerHomologyTopology` (`dual:topological-pairing`(a), blueprint.tex
~8218–8235). Transported across the inducing additive equivalence
`finiteLayerHomologyEquiv` (inducing by `rfl`) from the topological additive group
concrete model (`quotTopology_isTopologicalAddGroup`) via
`Topology.IsInducing.isTopologicalAddGroup`, same pattern as
`termTopology_isTopologicalAddGroup`. -/
-- blueprint.tex dual:topological-pairing (a) (abstract finite layer topological add group)
theorem finiteLayerHomologyTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (finiteLayerHomologyTopology A C hlc U i) _ := by
  let tQ : TopologicalSpace (finiteLayerQuot A C U i) := quotTopology A C hlc U i
  have : @IsTopologicalAddGroup _ tQ _ := quotTopology_isTopologicalAddGroup A C hlc U i
  let : TopologicalSpace ((tateCohomologyFunctor i).obj (coeffM A C U)) :=
    finiteLayerHomologyTopology A C hlc U i
  exact Topology.IsInducing.isTopologicalAddGroup (finiteLayerHomologyEquiv A C U i) ⟨rfl⟩

end HomologyModel

section DeflZeroInvariants

/-! ## Cross-level degree-0 identity-on-`Hom^G` invariants coefficient map

The degree-0 concrete deflation transition (`dual-3-2-2-2-1-2-2`) is induced on
the invariants `Z⁰ = (coeffM V)^{G/V}` by the coefficient map that realises the
blueprint identity-on-`A^G` deflation `profinite-cohom:deflation` (ii)
(`invariantsInclToFixed` / `deflationTateZero`,
`CFT/ProfiniteCohomology/Deflation.lean`), reindexed across the finite layers.

Both `(coeffM A C V).ρ.invariants = (Hom(A,C)^V)^{G/V}` and
`(coeffM A C U).ρ.invariants = (Hom(A,C)^U)^{G/U}` equal `Hom(A,C)^G` on
underlying `homRep A C` vectors: an element of `(Hom^V)^{G/V}` is fixed by
*every* `g : G` (`coeffM_invariants_rho_eq`), hence lies in `Hom^U` and is
`G/U`-invariant. So the coefficient map is the **identity on `Hom^G` vectors**
(`deflZeroInvMap_coe`) — NOT `layerNormTransition`/transfer. This is the
specialisation of `invariantsInclToFixed (coeffM A C V) (quotOfQuot V U)`
transported through the third-isomorphism identifications `infTransCoeffIso` /
`infTransEquiv V U hVU` (`CFT/Foundations/ChangeOfGroup.lean`); built here
directly on underlying vectors, which is definitionally the same identity map. -/

variable (A C : Rep ℤ G) {V U : OpenNormalSubgroup G}

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Cross-level degree-0 identity-on-`Hom^G` invariants coefficient map**
(`dual-3-2-2-2-1-2-2-1`, blueprint.tex `profinite-cohom:deflation` (ii)).
The ℤ-linear map `(coeffM A C V).ρ.invariants → (coeffM A C U).ρ.invariants`
underlying the degree-0 concrete deflation transition: on underlying
`homRep A C` vectors it is the **identity** on `Hom(A,C)^G`
(`deflZeroInvMap_coe`), well defined because a `(Hom^V)^{G/V}` element is fixed
by every `g : G` (`coeffM_invariants_rho_eq`), hence lands in `Hom^U`
(`coeffM_mem_invariants_U`) and is `G/U`-invariant.

This is `invariantsInclToFixed (coeffM A C V) (quotOfQuot V U)` reindexed across
`infTransCoeffIso` / `infTransEquiv V U hVU` (Noether's third isomorphism); built
directly on underlying vectors, definitionally the same identity map. Faithful:
identity on `Hom^G`, NOT `layerNormTransition`/transfer. -/
-- blueprint.tex profinite-cohom:deflation (ii): degree-0 coefficient map, cross-level
noncomputable def deflZeroInvMap (_hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    letI := (coeffM A C V).hV2
    letI := (coeffM A C U).hV2
    -- Return type uses the `Submodule.module` ℤ-instance on the invariants (the one
    -- `normSubmodule` uses), pinned explicitly via `@LinearMap`, NOT the
    -- `AddCommGroup.toIntModule` `zsmul`-module that `→ₗ[ℤ]` would default to.
    @LinearMap ℤ ℤ _ _ (RingHom.id ℤ)
      ↑((coeffM A C V).ρ.invariants) ↑((coeffM A C U).ρ.invariants)
      _ _ (Submodule.module _) (Submodule.module _) :=
  -- Built via `LinearMap.codRestrict`/`Submodule.subtype` (not an anonymous
  -- `where`-structure, whose field-elaboration re-synthesises the codomain
  -- `Module ℤ` as `AddCommGroup.toIntModule`): every `codRestrict`/`subtype`
  -- carries the `Submodule.module` instance, matching `normSubmodule`.
  letI := (homRep A C).hV2
  letI := (coeffM A C V).hV2
  letI := (coeffM A C U).hV2
  letI : Module ℤ (Representation.invariants (coeffM A C V).ρ) := Submodule.module _
  letI : Module ℤ (Representation.invariants (coeffM A C U).ρ) := Submodule.module _
  LinearMap.codRestrict (coeffM A C U).ρ.invariants
    (LinearMap.codRestrict
      (Representation.invariants ((homRep A C).ρ.comp (U : Subgroup G).subtype))
      ((Representation.invariants ((homRep A C).ρ.comp (V : Subgroup G).subtype)).subtype ∘ₗ
        ((coeffM A C V).ρ.invariants).subtype)
      (fun x => (Representation.mem_invariants _ _).2
        (fun u => by
          -- the underlying vector is fixed by every `g : G` (`fixedRep_rho_coe`),
          -- in particular by `u ∈ U`, so it lies in `Hom(A,C)^U`.
          have h := congrArg (fun y : (coeffM A C V).V => (y.1 : (homRep A C).V))
            (x.2 (QuotientGroup.mk (u : G)))
          exact h)))
    (fun x => (Representation.mem_invariants _ _).2 (fun q =>
      QuotientGroup.induction_on q (fun g => by
        -- and the resulting `Hom^U` vector is `G/U`-invariant (same fixed-by-`G` fact).
        apply Subtype.ext
        rw [fixedRep_rho_coe]
        have h := congrArg (fun y : (coeffM A C V).V => (y.1 : (homRep A C).V))
          (x.2 (QuotientGroup.mk g))
        simpa [fixedRep_rho_coe] using h)))

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`deflZeroInvMap` is the identity on `Hom^G` vectors.** The underlying
`homRep A C` vector of `deflZeroInvMap A C hVU x` is that of `x`. -/
-- blueprint.tex profinite-cohom:deflation (ii): degree-0 coefficient map identity-on-Hom^G
@[simp]
theorem deflZeroInvMap_coe (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (x : letI := (coeffM A C V).hV2;
        letI : Module ℤ (Representation.invariants (coeffM A C V).ρ) := Submodule.module _
        (coeffM A C V).ρ.invariants) :
    (((deflZeroInvMap A C hVU x).1.1 : (homRep A C).V)) = (x.1.1 : (homRep A C).V) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Well-definedness of the degree-0 concrete deflation on the norm submodule**
(`dual-3-2-2-2-1-2-2-2`, blueprint.tex `profinite-cohom:deflation` (ii)). The
cross-level identity-on-`Hom^G` map `deflZeroInvMap` carries the degree-0 norm
submodule `N_{G/V} Hom^V` into `N_{G/U} Hom^U`: on a generator `y = N_{G/V}(w)`,
take `w' = N_{U/V}(w)` (`layerNormTransition`); then `N_{G/U}(w')` has the same
underlying `Hom^G` vector as `y` by norm transitivity
`N_{G/U} ∘ N_{U/V} = N_{G/V}` (`layerNorm_comp_normTransition`). This is the
`Submodule.mapQ` well-definedness input consumed by `dual-3-2-2-2-1-2-2-3`. -/
-- blueprint.tex profinite-cohom:deflation (ii): degree-0 deflation well-defined on N_{G/V}
theorem deflZeroInvMap_normSubmodule_le_comap
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    letI := (coeffM A C V).hV2
    letI := (coeffM A C U).hV2
    letI : Module ℤ (Representation.invariants (coeffM A C V).ρ) := Submodule.module _
    letI : Module ℤ (Representation.invariants (coeffM A C U).ρ) := Submodule.module _
    normSubmodule (coeffM A C V)
      ≤ (normSubmodule (coeffM A C U)).comap (deflZeroInvMap A C hVU) := by
  let := (coeffM A C V).hV2
  let := (coeffM A C U).hV2
  let : Module ℤ (Representation.invariants (coeffM A C V).ρ) := Submodule.module _
  let : Module ℤ (Representation.invariants (coeffM A C U).ρ) := Submodule.module _
  have hle : V ≤ U := hVU
  intro y hy
  rw [normSubmodule, LinearMap.mem_range] at hy
  obtain ⟨w, rfl⟩ := hy
  rw [Submodule.mem_comap, normSubmodule, LinearMap.mem_range]
  refine ⟨CFT.ClassFormations.layerNormTransition (A := homRep A C) hle w, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  rw [deflZeroInvMap_coe]
  exact CFT.ClassFormations.layerNorm_comp_normTransition (A := homRep A C) hle w

/-- **Degree-0 concrete deflation transition on the `Z⁰/B⁰` layer**
(`dual-3-2-2-2-1-2-2`, blueprint.tex `profinite-cohom:deflation` (ii)). The
deliverable degree-0 branch of the concrete deflation transition on the finite
layers `finiteLayerQuot _ 0 = Z⁰/B⁰`: the `Submodule.mapQ` of the identity-on-
`Hom^G` invariants map `deflZeroInvMap A C hVU` (`dual-3-2-2-2-1-2-2-1`,
well defined by `deflZeroInvMap_normSubmodule_le_comap`, `dual-3-2-2-2-1-2-2-2`)
on `(coeffM)^{G / ·}/N`, conjugated through the model identification
`finiteLayerTateZeroModel` (`finiteLayerHomologyEquiv ≫ tateCohomologyZeroIso`).
Faithful: the identity-on-`Hom^G` deflation descended to `Z⁰/B⁰`, NOT a conjugate
of `tateProfiniteTransition` and NOT the transfer map. Consumed by the `i = 0`
branch of `dual-3-2-2-2-1-2-3`. -/
-- blueprint.tex profinite-cohom:deflation (ii): degree-0 concrete deflation on Z⁰/B⁰
noncomputable def deflationTateZeroConcrete
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    finiteLayerQuot A C V 0 → finiteLayerQuot A C U 0 :=
  letI := (coeffM A C V).hV2
  letI := (coeffM A C U).hV2
  letI : Module ℤ (Representation.invariants (coeffM A C V).ρ) := Submodule.module _
  letI : Module ℤ (Representation.invariants (coeffM A C U).ρ) := Submodule.module _
  letI : Module ℤ (Representation.invariants (coeffM A C V).ρ ⧸ normSubmodule (coeffM A C V)) :=
    Submodule.Quotient.module _
  letI : Module ℤ (Representation.invariants (coeffM A C U).ρ ⧸ normSubmodule (coeffM A C U)) :=
    Submodule.Quotient.module _
  -- Conjugate `Submodule.mapQ deflZeroInvMap` through the model identifications
  -- `finiteLayerQuot _ 0 ≅ (tate⁰).obj (coeffM) ≅ (coeffM)^{G/-}/N`
  -- (`moduleCatHomologyIso` ≫ `tateCohomologyZeroIso`), as a `ModuleCat` composite.
  fun x =>
    (((ShortComplex.moduleCatHomologyIso (finiteLayerSc A C V 0)).inv
        ≫ (tateCohomologyZeroIso (coeffM A C V)).hom
        ≫ ModuleCat.ofHom (Submodule.mapQ _ _ (deflZeroInvMap A C hVU)
            (deflZeroInvMap_normSubmodule_le_comap A C hVU))
        ≫ (tateCohomologyZeroIso (coeffM A C U)).inv
        ≫ (ShortComplex.moduleCatHomologyIso (finiteLayerSc A C U 0)).hom).hom) x

omit [TotallyDisconnectedSpace G] in
/-- Pointwise value of `deflationTateZeroConcrete`: its defining conjugate of
`Submodule.mapQ deflZeroInvMap` through `moduleCatHomologyIso` and `tateCohomologyZeroIso`
(the API consumers rewrite with instead of unfolding the definition). -/
theorem deflationTateZeroConcrete_apply
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (x : finiteLayerQuot A C V 0) :
    letI := (coeffM A C V).hV2
    letI := (coeffM A C U).hV2
    letI : Module ℤ (Representation.invariants (coeffM A C V).ρ) := Submodule.module _
    letI : Module ℤ (Representation.invariants (coeffM A C U).ρ) := Submodule.module _
    deflationTateZeroConcrete A C hVU x
      = (ShortComplex.moduleCatHomologyIso (finiteLayerSc A C U 0)).hom.hom
          ((tateCohomologyZeroIso (coeffM A C U)).inv.hom
            ((Submodule.mapQ _ _ (deflZeroInvMap A C hVU)
                (deflZeroInvMap_normSubmodule_le_comap A C hVU))
              ((tateCohomologyZeroIso (coeffM A C V)).hom.hom
                ((ShortComplex.moduleCatHomologyIso (finiteLayerSc A C V 0)).inv.hom x)))) :=
  rfl

end DeflZeroInvariants

section DeflZeroInvariantsContinuity

/-! ## Continuity of the degree-0 identity-on-`Hom^G` coefficient inclusion

The coefficient-level continuity input feeding the degree-0 concrete deflation
transition continuity (`dual-3-2-2-2-2-3-2`). The cross-level map
`deflZeroInvMap A C hVU : (coeffM V)^{G/V} → (coeffM U)^{G/U}`, the identity on
underlying `Hom^G` vectors (`deflZeroInvMap_coe`), is continuous for the
subspace topologies of the layer topologies `coeffTopology`.

Direction subtlety: `hlc.continuous_sigmaMap` only provides continuity of
`sigmaMap 1 : Hom^U → Hom^V` (inclusion into the *finer* `V`-layer, using
`V ≤ U`); it does NOT directly give the needed `Hom^V ⊇ Hom^G → Hom^U` map. We
resolve this by compactness: the restriction of `sigmaMap 1` to `Hom^G` is a
continuous bijection `Hom^G(U-topology) → Hom^G(V-topology)`; since `Hom^G` is
COMPACT for `coeffTopology U` (closed invariants subset of the compact layer)
and HAUSDORFF for `coeffTopology V`, this bijection is a homeomorphism
(`Continuous.homeoOfEquivCompactToT2`), so its inverse — exactly
`deflZeroInvMap` — is continuous. -/

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  (hlc : IsLevelCompact (homRep A C)) {V U : OpenNormalSubgroup G}

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [IsTopologicalGroup G] [CompactSpace G] in
/-- The `G/W`-invariants of the coefficient module `Hom(A,C)^W` form a closed subset for
`coeffTopology`: they are the intersection over `q : G/W` of the equalisers of the continuous
action map `(coeffM A C W).ρ q` (`coeffTopology_continuous_rho`) and the identity. Extracted
from `coeffTopology_continuous_deflZeroInvMap`, where it gives the compactness of `Hom^G`. -/
-- blueprint.tex profinite-cohom:deflation (ii): invariants closed in the compact layer
theorem coeffTopology_isClosed_invariants (W : OpenNormalSubgroup G) :
    letI := (coeffM A C W).hV2
    @IsClosed _ (coeffTopology A C hlc W) (SetLike.coe (coeffM A C W).ρ.invariants) := by
  let := (coeffM A C W).hV2
  let : TopologicalSpace ↥(coeffM A C W) := coeffTopology A C hlc W
  have : T2Space ↥(coeffM A C W) := coeffTopology_t2Space A C hlc W
  have hset : SetLike.coe (coeffM A C W).ρ.invariants
      = ⋂ q, {a : ↥(coeffM A C W) | (coeffM A C W).ρ q a = a} := by
    ext a
    constructor
    · intro ha; exact Set.mem_iInter.2 (fun q => (Representation.mem_invariants _ _).1 ha q)
    · intro ha; exact (Representation.mem_invariants _ _).2 (fun q => Set.mem_iInter.1 ha q)
  rw [hset]
  exact isClosed_iInter (fun q =>
    isClosed_eq (coeffTopology_continuous_rho A C hlc W q) continuous_id)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [IsTopologicalGroup G] [CompactSpace G] in
/-- **Continuity of the degree-0 identity-on-`Hom^G` coefficient inclusion**
(`dual-3-2-2-2-2-3-2-2`, blueprint.tex `profinite-cohom:deflation` (ii)). The
cross-level identity-on-`Hom^G` invariants map `deflZeroInvMap A C hVU` is
continuous from the subspace topology of `coeffTopology V` on
`(coeffM V).ρ.invariants` to the subspace topology of `coeffTopology U` on
`(coeffM U).ρ.invariants`.

Proof (compact→T2 homeomorphism trick): `sigmaMap (homRep A C) 1 : Hom^U → Hom^V`
is continuous (`hlc.continuous_sigmaMap`, using `V ≤ U`) and, restricted to the
invariants, is a continuous bijection from the compact `Hom^G(U-topology)` to the
Hausdorff `Hom^G(V-topology)`; by `Continuous.homeoOfEquivCompactToT2` it is a
homeomorphism, whose inverse is `deflZeroInvMap`. -/
-- blueprint.tex profinite-cohom:deflation (ii): degree-0 coefficient inclusion continuous
theorem coeffTopology_continuous_deflZeroInvMap
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    letI := (coeffM A C V).hV2
    letI := (coeffM A C U).hV2
    @Continuous _ _
      (TopologicalSpace.induced
        (Subtype.val : ↥((coeffM A C V).ρ.invariants) → ↥(coeffM A C V))
        (coeffTopology A C hlc V))
      (TopologicalSpace.induced
        (Subtype.val : ↥((coeffM A C U).ρ.invariants) → ↥(coeffM A C U))
        (coeffTopology A C hlc U))
      ⇑(deflZeroInvMap A C hVU) := by
  -- Length (~80 lines, after extracting `coeffTopology_isClosed_invariants`). Necessary: the
  -- compact→T2 trick needs the bijection `Hom^G(U) ≃ Hom^G(V)` built with both inverse laws on
  -- underlying vectors. The remaining bulk is that `Equiv`; it would vanish if `deflZeroInvMap`
  -- were *defined* as the inverse of the restricted `sigmaMap 1`, but the norm-submodule API
  -- (`deflZeroInvMap_coe`, `…_normSubmodule_le_comap`) wants the identity-on-vectors definition.
  -- Strategy: direct, not circular (the map's continuity is not used to build it).
  let := (coeffM A C V).hV2
  let := (coeffM A C U).hV2
  let := (homRep A C).hV2
  -- Ambient layer topologies on the coefficient modules `Hom^U`, `Hom^V`.
  let τUc : TopologicalSpace ↥(coeffM A C U) := coeffTopology A C hlc U
  let τVc : TopologicalSpace ↥(coeffM A C V) := coeffTopology A C hlc V
  -- Subspace topologies on the invariants.
  let τUi : TopologicalSpace ↥((coeffM A C U).ρ.invariants) :=
    TopologicalSpace.induced Subtype.val τUc
  let τVi : TopologicalSpace ↥((coeffM A C V).ρ.invariants) :=
    TopologicalSpace.induced Subtype.val τVc
  have hcpU : @CompactSpace _ τUc := coeffTopology_compactSpace A C hlc U
  have ht2V : @T2Space _ τVc := coeffTopology_t2Space A C hlc V
  -- `sigmaMap 1 : Hom^U → Hom^V`, using `V ≤ U`.
  have hσ1' : ∀ v : G, v ∈ V.toOpenSubgroup → (1 : G)⁻¹ * v * (1 : G) ∈ U.toOpenSubgroup := by
    intro v hv
    have hvV : v ∈ (V : Subgroup G) := hv
    simpa using hVU hvV
  set s1 : ↥(coeffM A C U) → ↥(coeffM A C V) :=
    ⇑(sigmaMap (homRep A C) (U := U.toOpenSubgroup) (V := V.toOpenSubgroup) (1 : G) hσ1')
    with hs1def
  have hs1cont : @Continuous _ _ τUc τVc s1 :=
    hlc.continuous_sigmaMap U.toOpenSubgroup V.toOpenSubgroup (1 : G) hσ1'
  -- Underlying value of `s1`: the identity on `Hom` vectors.
  have hs1coe : ∀ a : ↥(coeffM A C U),
      ((s1 a : ↥(coeffM A C V)) : (homRep A C)) = (a : (homRep A C)) := by
    intro a
    rw [hs1def]
    change ((sigmaMap (homRep A C) (1 : G) hσ1' a : ↥(coeffM A C V)) : (homRep A C)) = _
    rw [sigmaMap_apply, map_one, Module.End.one_apply]
  -- An element of the `U`-invariants is fixed by every `g : G` on underlying vectors.
  have hfixG : ∀ (x : ↥((coeffM A C U).ρ.invariants)) (g : G),
      (homRep A C).ρ g (((x : ↥(coeffM A C U)) : (homRep A C)))
        = (((x : ↥(coeffM A C U)) : (homRep A C))) := by
    intro x g
    have h := (Representation.mem_invariants _ _).1 x.2 (QuotientGroup.mk g)
    have := congrArg (fun z : ↥(coeffM A C U) => ((z : (homRep A C)))) h
    simpa [fixedRep_rho_coe] using this
  -- The forward inclusion `Hom^G(U) → Hom^G(V)` (restriction of `s1`).
  have hmemV : ∀ x : ↥((coeffM A C U).ρ.invariants),
      s1 (x : ↥(coeffM A C U)) ∈ (coeffM A C V).ρ.invariants := by
    intro x
    refine (Representation.mem_invariants _ _).2 (fun q => ?_)
    refine QuotientGroup.induction_on q (fun g => ?_)
    apply Subtype.ext
    change (((coeffM A C V).ρ (QuotientGroup.mk g) (s1 (x : ↥(coeffM A C U)))) : (homRep A C))
        = ((s1 (x : ↥(coeffM A C U))) : (homRep A C))
    rw [fixedRep_rho_coe, hs1coe]
    exact hfixG x g
  -- The identity-on-`Hom^G` bijection `Hom^G(U) ≃ Hom^G(V)`.
  let e : ↥((coeffM A C U).ρ.invariants) ≃ ↥((coeffM A C V).ρ.invariants) :=
    { toFun := fun x => ⟨s1 (x : ↥(coeffM A C U)), hmemV x⟩
      invFun := fun y => deflZeroInvMap A C hVU y
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext
        change (((deflZeroInvMap A C hVU ⟨s1 (x : ↥(coeffM A C U)), hmemV x⟩)).1.1 : (homRep A C))
            = (((x : ↥(coeffM A C U)) : (homRep A C)))
        rw [deflZeroInvMap_coe]
        exact hs1coe (x : ↥(coeffM A C U))
      right_inv := fun y => by
        apply Subtype.ext; apply Subtype.ext
        change ((s1 ((deflZeroInvMap A C hVU y : ↥((coeffM A C U).ρ.invariants)) :
            ↥(coeffM A C U))) : (homRep A C))
            = (((y : ↥(coeffM A C V)) : (homRep A C)))
        rw [hs1coe, deflZeroInvMap_coe] }
  -- Continuity of `e` from `τUi` to `τVi`.
  have hcont_e : @Continuous _ _ τUi τVi ⇑e := by
    change @Continuous _ _ τUi (TopologicalSpace.induced Subtype.val τVc) ⇑e
    refine continuous_induced_rng.mpr ?_
    have hval : (Subtype.val ∘ ⇑e) = (s1 ∘ Subtype.val) := by funext x; rfl
    rw [hval]
    exact hs1cont.comp continuous_induced_dom
  -- `Hom^G` is compact for `τUi` (closed invariants of the compact `U`-layer).
  have hclosed : @IsClosed _ τUc (SetLike.coe (coeffM A C U).ρ.invariants) :=
    coeffTopology_isClosed_invariants A C hlc U
  have hcpUi : @CompactSpace _ τUi := by
    have hc : IsCompact (X := ↥(coeffM A C U)) (SetLike.coe (coeffM A C U).ρ.invariants) :=
      hclosed.isCompact
    exact isCompact_iff_compactSpace.1 hc
  have ht2Vi : @T2Space _ τVi :=
    @Topology.IsEmbedding.t2Space _ _ τVi τVc _ Subtype.val
      ⟨⟨rfl⟩, Subtype.val_injective⟩
  -- Compact→T2 homeomorphism; its inverse is `deflZeroInvMap`.
  let homeo : @Homeomorph _ _ τUi τVi := hcont_e.homeoOfEquivCompactToT2
  have hinv : @Continuous _ _ τVi τUi ⇑homeo.symm := homeo.symm.continuous
  exact hinv

end DeflZeroInvariantsContinuity

section QuotDescent

variable (A C : Rep ℤ G) (hlc : IsLevelCompact (homRep A C)) {V U : OpenNormalSubgroup G}

omit [TotallyDisconnectedSpace G] in
/-- **Quotient descent for `quotTopology`.** A `Submodule.mapQ` between the concrete
layers `Zⁱ_V/Bⁱ_V → Zⁱ_U/Bⁱ_U` is continuous for `quotTopology` as soon as the underlying
cocycle map is continuous for `cyclesTopology`: a map out of the quotient is continuous
iff its composite with `mkQ` is (`IsQuotientMap.continuous_iff`), and
`mapQ ∘ mkQ_V = mkQ_U ∘ f` (`Submodule.mapQ_apply`). Shared by the degree-`0` and
negative-degree continuity proofs of `concreteLayerTransition`. -/
-- blueprint.tex profinite-cohom:deflation (continuity of the induced quotient map)
theorem quotTopology_continuous_mapQ (i : ℤ) :
    letI : Module ℤ ↑(finiteLayerCycles A C V i) := (finiteLayerCycles A C V i).module
    letI : Module ℤ ↑(finiteLayerCycles A C U i) := (finiteLayerCycles A C U i).module
    ∀ (f : ↥(finiteLayerCycles A C V i) →ₗ[ℤ] ↥(finiteLayerCycles A C U i))
      (hf : finiteLayerBoundaries A C V i ≤ (finiteLayerBoundaries A C U i).comap f),
      @Continuous _ _ (cyclesTopology A C hlc V i) (cyclesTopology A C hlc U i) ⇑f →
      @Continuous _ _ (quotTopology A C hlc V i) (quotTopology A C hlc U i)
        ⇑(Submodule.mapQ (finiteLayerBoundaries A C V i) (finiteLayerBoundaries A C U i) f hf) := by
  intro f hf hc
  let := (finiteLayerCycles A C V i).module
  let := (finiteLayerCycles A C U i).module
  let tCycV : TopologicalSpace ↥(finiteLayerCycles A C V i) := cyclesTopology A C hlc V i
  let tCycU : TopologicalSpace ↥(finiteLayerCycles A C U i) := cyclesTopology A C hlc U i
  let tQV : TopologicalSpace (finiteLayerQuot A C V i) := quotTopology A C hlc V i
  let tQU : TopologicalSpace (finiteLayerQuot A C U i) := quotTopology A C hlc U i
  refine (Submodule.isQuotientMap_mkQ (finiteLayerBoundaries A C V i)).continuous_iff.mpr ?_
  have hcomp : ∀ x, (finiteLayerBoundaries A C U i).mkQ (f x)
      = Submodule.mapQ (finiteLayerBoundaries A C V i) (finiteLayerBoundaries A C U i) f hf
          ((finiteLayerBoundaries A C V i).mkQ x) := fun x => by
    simp only [Submodule.mkQ_apply, Submodule.mapQ_apply]
  exact ((finiteLayerBoundaries A C U i).continuous_mkQ.comp hc).congr hcomp

end QuotDescent

end CFT.Duality
