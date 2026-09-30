/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (task p15-finite-refactor-6-1; operator STANDING
-- generalization commit 2343add70): this file is in the irreducible Tate-norm defeq cone
-- anchored by the kept-[Fintype] Foundations bridges CompleteResolutionTateBridge{Zero,NegOne};
-- migrating it to [Finite]+ofFinite breaks those defeq consumers in-session (machine-checked
-- 2026, TateCohomologyZero->CompleteResolutionTateBridgeZero:93,185). Collected by -6-4/-10 sweep.
import CFT.Foundations.CompleteResolutionComparisonExplicit
import CFT.Foundations.CompleteResolutionTateBridgeCoindNegOne
import CFT.ProfiniteCohomology.TateNegOneShapiro

/-!
# Degree-`(-1)` read-off of the explicit comparison map: the section / Shapiro direction

blueprint.tex `foundations:restr-complete` (Lemma 1.19), `foundations:tate-def`
(Def. 1.11), `foundations:tate-cor-res` (Prop. 1.20).

This module proves the concrete degree-`(-1)` read-off of the explicit
comparison chain map `f : P.complex ⟶ Q.complex`
(`CFT/Foundations/CompleteResolutionComparisonExplicit.lean`,
`P = completeStandardResolutionRestricted H`, `Q = completeStandardResolution ↥H`)
under `Hom_↥H(-, B)` on the opposite complexes.

Concretely, the induced homology map
`homologyMap (G.map (opFunctor.map f.op)) (-1)` (with
`G = (linearYoneda k (Rep k ↥H)).obj B`), conjugated through the two concrete
degree-`(-1)` Hom presentations
`modifiedHomologyZeroIsoCompleteStandardHomNegOne B` (↥H / Q side) and
`modifiedHomologyZeroIsoCompleteRestrictedHomNegOne B` (coind / P side), equals
the `Submodule.mapQ` induced by the Shapiro concentration map
`shapiroNegOneNormKer B` — i.e. the SECTION (Shapiro concentration) direction
`Ĥ₀(↥H, B) → Ĥ₀(G, coind B)`, matching `(homologyIsoOp G P Q (-1)).inv`
(`homologyIsoOp_inv_eq_f`).
-/

open CategoryTheory Opposite
open CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

variable {k : Type u} {G : Type u} [CommRing k] [Group G] [Fintype G] [DecidableEq G]
variable {H : Subgroup G} [Fintype ↥H] [DecidableEq ↥H]

/-- **General degree-`(-1)` presentation-conjugation reduction.**  For any chain
map `Φ` between two `completeStandardHomComplex`es, the induced homology map at
`-1`, conjugated by the concrete degree-`(-1)` presentations
`modifiedHomologyZeroIsoCompleteStandardHomNegOne`, reduces to the
`ShortComplex.homologyMap` of `Φ`'s degree `(-2,-1,0)` short-complex map,
transported onto the two norm short complexes through `completeStandardHomScNegOneIso`.

The proof mirrors `modifiedHomologyZeroIsoTateNegOne_comp_homologyMap`
(`CFT/Foundations/CompleteResolutionTateBridgeNegOne.lean`), but for an arbitrary
chain map between two Hom-complexes (possibly over different groups) rather than a
chain isomorphism transporting the Tate short complex. -/
lemma presentation_conj_homologyMap {Γ₁ Γ₂ : Type u} [Group Γ₁] [Fintype Γ₁] [DecidableEq Γ₁]
    [Group Γ₂] [Fintype Γ₂] [DecidableEq Γ₂] (B₁ : Rep k Γ₁) (B₂ : Rep k Γ₂)
    (Φ : completeStandardHomComplex B₁ ⟶ completeStandardHomComplex B₂) :
    (modifiedHomologyZeroIsoCompleteStandardHomNegOne B₁).hom ≫
        HomologicalComplex.homologyMap Φ (-1) ≫
        (modifiedHomologyZeroIsoCompleteStandardHomNegOne B₂).inv
      = (modifiedHomologyZeroIsoNormShortComplexH B₁).hom ≫
        (normShortComplex B₁).moduleCatHomologyIso.inv ≫
        ShortComplex.homologyMap
          ((completeStandardHomScNegOneIso B₁).inv ≫
            (HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ)
              (-2) (-1) 0).map Φ ≫
            (completeStandardHomScNegOneIso B₂).hom) ≫
        (normShortComplex B₂).moduleCatHomologyIso.hom ≫
        (modifiedHomologyZeroIsoNormShortComplexH B₂).inv := by
  have hprev : (ComplexShape.up ℤ).prev (-1) = -2 := by simp
  have hnext : (ComplexShape.up ℤ).next (-1) = 0 := by simp
  set Φsc := (HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ)
    (-2) (-1) 0).map Φ with hΦsc
  -- Naturality of `homologyIsoSc'`.
  have sqnat : HomologicalComplex.homologyMap Φ (-1) ≫
        ((completeStandardHomComplex B₂).homologyIsoSc' (-2) (-1) 0 hprev hnext).hom
      = ((completeStandardHomComplex B₁).homologyIsoSc' (-2) (-1) 0 hprev hnext).hom ≫
        ShortComplex.homologyMap Φsc :=
    (HomologicalComplex.homologyFunctorIso' (ModuleCat k) (ComplexShape.up ℤ) (-2) (-1) 0
      hprev hnext).hom.naturality Φ
  -- Middle chunk: `isoSc'₁.inv ≫ homologyMap Φ ≫ isoSc'₂.hom = homologyMap Φsc`.
  have hmiddle : ((completeStandardHomComplex B₁).homologyIsoSc' (-2) (-1) 0 hprev hnext).inv ≫
        HomologicalComplex.homologyMap Φ (-1) ≫
        ((completeStandardHomComplex B₂).homologyIsoSc' (-2) (-1) 0 hprev hnext).hom
      = ShortComplex.homologyMap Φsc := by
    rw [Iso.inv_comp_eq]
    exact sqnat
  -- Transport through the two `completeStandardHomScNegOneIso`.
  have htransport : (ShortComplex.homologyMapIso (completeStandardHomScNegOneIso B₁)).inv ≫
        ShortComplex.homologyMap Φsc ≫
        (ShortComplex.homologyMapIso (completeStandardHomScNegOneIso B₂)).hom
      = ShortComplex.homologyMap ((completeStandardHomScNegOneIso B₁).inv ≫ Φsc ≫
          (completeStandardHomScNegOneIso B₂).hom) := by
    simp only [ShortComplex.homologyMapIso_inv, ShortComplex.homologyMapIso_hom,
      ← ShortComplex.homologyMap_comp]
  -- Assemble, unfolding both presentations.
  simp only [modifiedHomologyZeroIsoCompleteStandardHomNegOne, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Category.assoc]
  rw [← htransport, ← hmiddle]
  simp only [Category.assoc]

/-- The composite degree-`(-1)` chain map `Φ` between the two Hom-complexes: the
explicit comparison `G.map (opFunctor.map f.op)` (from `completeStandardHomComplex
B` to the restricted Hom-complex) followed by the `Res ⊣ Coind` adjunction iso
`coindHomComplexIso B` inverse (to `completeStandardHomComplex (coind B)`). -/
noncomputable def readOffChainMap (B : Rep k ↥H) :
    completeStandardHomComplex B ⟶
      completeStandardHomComplex (Rep.coind H.subtype B : Rep.{u, u, u} k G) :=
  (((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).map
      ((HomologicalComplex.opFunctor _ _).map (f (k := k) H).op) ≫
    (coindHomComplexIso B).inv

omit [DecidableEq ↥H] in
/-- **Degree-`(-1)` value of `readOffChainMap`** (the definition's intended unfolding point):
on a degree-`(-1)` cochain `ψ : X₋₁ ⟶ B` of the `↥H`-side Hom-complex, the degree-`(-1)`
component of `readOffChainMap B` precomposes with the explicit comparison component
`fNegNegOne H` and transposes along `Res ⊣ Coind`.  Consumers rewrite with this lemma instead
of unfolding `readOffChainMap`, `f`, `fNeg` and `fNegDown`. -/
lemma readOffChainMap_f_negOne_apply (B : Rep k ↥H)
    (ψ : (CFT.Foundations.dualStandardComplex k ↥H).X 0 ⟶ B) :
    (ModuleCat.Hom.hom ((readOffChainMap B).f (-1))) ψ
      = (Rep.resCoindHomEquiv.{u, u, u, u} H.subtype
          ((CFT.Foundations.dualStandardComplex k G).X 0) B)
          (CFT.Foundations.fNegNegOne H ≫ ψ) :=
  rfl

-- BUMP (Lean v4.31 → v4.35, BUMP.md A.1): `backward.isDefEq.respectTransparency.types` now
-- defaults to `true`, so the `(ComplexShape.down ℤ).symm ≡ up ℤ` seam of the opposite
-- Hom-complex (`modifiedHomologyZeroIsoCompleteRestrictedHomNegOne`) and the
-- `(completeStandardHomComplex B).X (-1) ≡ (linearYoneda …).obj (op (X (-1)))` carrier seam of
-- `standardHomEvalNegOneIso` no longer unify inside `rw` motives.  Per-declaration opt-out, as
-- Mathlib does and as `TateChangeOfGroup` did; the three declarations below carry it.
omit [DecidableEq ↥H] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Step A: collapse the restricted presentation into a single homology map.**
The middle homology map of `f.op` postcomposed with the restricted presentation's
inverse equals the homology map of the composite chain map `readOffChainMap B`
postcomposed with the standard (coind) presentation's inverse. -/
lemma readOff_collapse (B : Rep k ↥H) :
    HomologicalComplex.homologyMap
        ((((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).map
          ((HomologicalComplex.opFunctor _ _).map (f (k := k) H).op)) (-1) ≫
        (modifiedHomologyZeroIsoCompleteRestrictedHomNegOne B).inv
      = HomologicalComplex.homologyMap (readOffChainMap B) (-1) ≫
        (modifiedHomologyZeroIsoCompleteStandardHomNegOne
          (Rep.coind H.subtype B : Rep.{u, u, u} k G)).inv := by
  rw [modifiedHomologyZeroIsoCompleteRestrictedHomNegOne, Iso.trans_inv,
    Functor.mapIso_inv, readOffChainMap, HomologicalComplex.homologyMap_comp,
    Category.assoc]
  rfl

set_option maxRecDepth 4000 in
/-- **Factorization of `fNegNegOne ≫ (dual-bridge singleton)` through `fNegMid`.**
Composing the degree-`(-1)` comparison component `fNegNegOne` with the negative-bridge
transpose `(dualHomChainsXEquiv B 0).symm (single default b)` factors, after the
`↥H`-side self-duality cancellation, through the identity-coset evaluation `fNegMid`
transported only on the `G` side.

This is the genuinely new module-level cancellation isolated by the parent read-off
proof: it is the sole step that must bridge the definitional identification
`(completeStandardComplex k ↥H).X (-1) = (dualStandardComplex k ↥H).X 0` across a
`≫`-reassociation.  The surrounding read-off (`readOffChainMap_negOne_eval`) is
machine-checked modulo this lemma. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-cor-res (Prop. 1.20)
-- LONG PROOF (47 lines, of which ~25 are the reduction log below, PORT_STANDARD rule 6): the
-- length is necessary and already minimal — the tactic script is 9 steps; the two
-- `Subsingleton.elim` instance normalisations in front of them are what keeps the residual
-- `↥H`-side self-duality cancellation syntactic (see the log).  Nothing further to extract: this
-- lemma *is* the extraction of the parent read-off's only reusable step, and the strategy is not
-- circular (it consumes `fNegNegOne_comp_gen` and `dualHomChainsXEquiv_symm_apply` only).
-- NO SEAM MARKER NEEDED (PORT_STANDARD rule 2): the identification above used to need
-- `CFT.Foundations.completeStandardComplex` unfolded; that definition is now
-- `@[implicit_reducible]` on `port/cft`
-- (dashboard/definitions/CFT.Foundations.completeStandardComplex.json, task port-cup-l01-1-1),
-- so the proof typechecks at `.implicit` transparency and the declared seam is gone.
lemma fNegNegOne_comp_dualHomChains_symm (B : Rep k ↥H) (b : B.V) :
    CFT.Foundations.fNegNegOne H
        ≫ (CFT.Foundations.dualHomChainsXEquiv B 0).symm (Finsupp.single default b)
      = (Rep.resFunctor H.subtype).map (CFT.Foundations.dualStandardComplex_xIso k G 0).hom
          ≫ (CFT.Foundations.fNegMid H
              ≫ (Rep.diagonalHomEquiv k ↥H 0 B).symm
                  (fun y : Fin 0 → ↥H => (Finsupp.single (default : Fin 0 → ↥H) b) y)) := by
  -- MACHINE-CHECKED REDUCTION (see task notes for the full 9+-session log).  The entire hard
  -- part is discharged here and verified by `lake build`:
  --   * `fNegNegOne_comp_gen` distributes `fNegNegOne` onto its body against the OPAQUE bridge
  --     transpose `ψ` (avoids the divergent `X(-1)=dualX 0` boundary defeq);
  --   * `simp [completeStandardComplexRestricted.X, completeStandardComplex.X_negOne]` de-poisons
  --     the goal's `Eq`-type domain so the shared `res(dualXIso_G.hom)` factor becomes honestly
  --     typed and `congr 1` peels it (removing the `G`-side / res-boundary entirely);
  --   * `dualHomChainsXEquiv_symm_apply` exposes `ψ = dualXIso_↥H.hom ≫ transpose`;
  --   * `Rep.hom_ext`/`IntertwiningMap.toLinearMap_injective` + `simp [Rep.hom_comp,
  --     IntertwiningMap.comp_toLinearMap, LinearMap.comp_assoc]` descend to the underlying
  --     `LinearMap`s (erasing the res-boundary AddCommGroup `.hV1` annotations), and `congr 1`
  --     peels the shared trailing `transpose`.
  -- The final obligation is the pure `↥H`-side self-duality cancellation
  --   `dualXIso_↥H.hom ∘ₗ (dualXIso_↥H.inv ∘ₗ fNegMid) = fNegMid`
  -- i.e. `dualStandardComplex_xIso_↥H.inv ≫ .hom = 𝟙`.  It is trivially true (`Iso.inv_hom_id`),
  -- but a naive categorical/`exact`/`rw` route diverges/fails: the two
  -- `dualStandardComplex_xIso k ↥H 0` presentations that meet in the residual
  -- `↥H`-side self-duality cancel carry DIFFERENT `Fintype ↥H` instances: the one from
  -- `dualHomChainsXEquiv_symm_apply` is this file's ambient `[Fintype ↥H]` variable, while the
  -- one from `fNegNegOne_comp_gen` is `CFT.Foundations.instFintypeSubgroup`.  They are equal by
  -- `Subsingleton (Fintype _)`, so normalize the ambient instance to the subgroup instance up
  -- front; then both `.inv`/`.hom` share one iso and `Iso.inv_hom_id_assoc` fires syntactically
  -- (avoiding the divergent whnf defeq check that `exact`/`rw` across the mismatch triggers).
  have hFin : (‹Fintype ↥H›) = CFT.Foundations.instFintypeSubgroup H :=
    Subsingleton.elim _ _
  subst hFin
  have hDec : (‹DecidableEq ↥H›) = (Subtype.instDecidableEq : DecidableEq ↥H) :=
    Subsingleton.elim _ _
  subst hDec
  refine (CFT.Foundations.fNegNegOne_comp_gen H
    ((CFT.Foundations.dualHomChainsXEquiv B 0).symm (Finsupp.single default b))).trans ?_
  simp only [CFT.Foundations.completeStandardComplexRestricted.X,
    CFT.Foundations.completeStandardComplex.X_negOne]
  congr 1
  rw [CFT.Foundations.dualHomChainsXEquiv_symm_apply, Iso.inv_hom_id_assoc]

-- Performance: measured proof cost ~500 heartbeats (`hygiene-heartbeats-20`);
-- the former `maxHeartbeats 1600000` override was retired (default budget suffices).
-- LONG PROOF (110 lines, PORT_STANDARD rule 6).  Is the length necessary?  Yes: the proof is a
-- single elementwise read-off of the `Res ⊣ Coind` transpose of the explicit comparison map, and
-- its bulk is the `by_cases g * x 0 ∈ H` computation of both sides at every `g : G` (`hLHSval`,
-- `hRHSval`) plus the adjunction-naturality bookkeeping — there is no repetition to factor out.
-- Is there a general lemma to extract?  The one genuinely reusable step, the
-- `fNegNegOne ≫ (dual-bridge singleton)` cancellation, is already extracted above as
-- `fNegNegOne_comp_dualHomChains_symm` (the extraction rule 6 asks for; done in `port-source`),
-- and the adjunction/naturality steps used here (`Rep.resCoindHomEquiv_apply`,
-- `CFT.Foundations.fNegMid_hom_single_mem/_not_mem`, `diagonalHomEquiv_symm_apply`) are already
-- API lemmas of the upstream modules.  Is the strategy suboptimal or circular?  No: it is the
-- shortest available route (transpose once, evaluate pointwise, transport back); the alternative
-- — comparing chain maps degreewise before transposing — was what forced the divergent
-- `X (-1) = dualX 0` boundary defeq that the extracted lemma now isolates.
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Degree-`(-1)` evaluation-iso reading of the readOff chain map's middle map.**
The degree-`(-1)` component `(readOffChainMap B).f (-1)` of the composite
comparison chain map, read through the two degree-`(-1)` evaluation isos
`standardHomEvalNegOneIso`, is exactly the Shapiro concentration map
`shapiroCoeff B`.  This is the genuinely new module-level "read off `fNegNegOne`"
fact: the degree-`(-1)` comparison component `fNegNegOne` under `Hom_↥H(-, B)`,
followed by the `Res ⊣ Coind` adjunction inverse, dualizes to `shapiroCoeff`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-cor-res (Prop. 1.20) -/
lemma readOffChainMap_negOne_eval (B : Rep k ↥H) :
    (CFT.Foundations.standardHomEvalNegOneIso B).inv
        ≫ (readOffChainMap B).f (-1)
        ≫ (CFT.Foundations.standardHomEvalNegOneIso
            (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom
      = ModuleCat.ofHom (shapiroCoeff B) := by
  classical
  set cB := (Rep.coind H.subtype B : Rep.{u, u, u} k G) with hcB
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    CFT.Foundations.standardHomEvalNegOneIso_inv_apply, ModuleCat.hom_ofHom]
  set ψ : (CFT.Foundations.dualStandardComplex k ↥H).X 0 ⟶ B :=
    (CFT.Foundations.dualHomChainsXEquiv B 0).symm (Finsupp.single default b) with hψ
  set gB : (Fin 0 → ↥H) → B :=
    fun y => (Finsupp.single (default : Fin 0 → ↥H) b) y with hgB
  set gcB : (Fin 0 → G) → cB :=
    fun y => (Finsupp.single (default : Fin 0 → G) (shapiroCoeff B b)) y with hgcB
  have hgBval : ∀ y : Fin 0 → ↥H, gB y = b := by
    intro y; simp only [hgB]
    rw [Finsupp.single_apply, ite_eq_left (Subsingleton.elim (default : Fin 0 → ↥H) y)]
  have hgcBval : ∀ y : Fin 0 → G, gcB y = shapiroCoeff B b := by
    intro y; simp only [hgcB]
    rw [Finsupp.single_apply, ite_eq_left (Subsingleton.elim (default : Fin 0 → G) y)]
  set F : (Rep.resFunctor H.subtype).obj (Rep.ofMulAction k G (Fin 1 → G)) ⟶ B :=
    CFT.Foundations.fNegMid H ≫ (Rep.diagonalHomEquiv k ↥H 0 B).symm gB with hFdef
  -- **Module-level read-off `hkey`**: the degree-(-1) component sends `ψ` to the
  -- Shapiro concentration `shapiroCoeff B b` (transported back through the bridge).
  have hkey : (ModuleCat.Hom.hom ((readOffChainMap B).f (-1))) ψ
      = (CFT.Foundations.dualHomChainsXEquiv cB 0).symm
          (Finsupp.single default (shapiroCoeff B b)) := by
    -- The core self-duality read-off, elementwise over `G`.
    have hX : (Rep.resCoindHomEquiv.{u, u, u, u} H.subtype (Rep.ofMulAction k G (Fin 1 → G)) B) F
        = (Rep.diagonalHomEquiv k G 0 cB).symm gcB := by
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      -- BUMP (B.1): the `Rep.ofMulAction` carrier is now `k[Fin 1 → G]`:
      -- `Finsupp.lhom_ext'`/`Finsupp.single` → `MonoidAlgebra.lhom_ext'`/`MonoidAlgebra.single`.
      refine MonoidAlgebra.lhom_ext' fun (x : Fin 1 → G) => LinearMap.ext_ring ?_
      apply Subtype.ext
      funext g
      change (((Rep.resCoindHomEquiv.{u, u, u, u} H.subtype
              (Rep.ofMulAction k G (Fin 1 → G)) B) F).hom (MonoidAlgebra.single x (1 : k))).1 g
          = (((Rep.diagonalHomEquiv k G 0 cB).symm gcB).hom (MonoidAlgebra.single x (1 : k))).1 g
      have hg0 : (g • x) 0 = g * x 0 := by simp [Pi.smul_apply, smul_eq_mul]
      -- RHS value at `g`.
      have hRHSval :
          (((Rep.diagonalHomEquiv k G 0 cB).symm gcB).hom (MonoidAlgebra.single x (1 : k))).1 g
            = if h : g * x 0 ∈ H then (B.ρ ⟨g * x 0, h⟩ b : B.V) else 0 := by
        rw [CFT.Foundations.diagonalHomEquiv_symm_apply, hgcBval]
        change (shapiroCoeff B b : G → B.V) (g * x 0) = _
        rw [shapiroCoeff_coe_apply]
      -- LHS value at `g`.
      have hLHSval :
          (((Rep.resCoindHomEquiv.{u, u, u, u} H.subtype (Rep.ofMulAction k G (Fin 1 → G)) B) F).hom
              (MonoidAlgebra.single x (1 : k))).1 g
            = if h : g * x 0 ∈ H then (B.ρ ⟨g * x 0, h⟩ b : B.V) else 0 := by
        rw [Rep.resCoindHomEquiv_apply]
        rw [Rep.resCoindToHom_hom_apply_coe]
        rw [hFdef, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
          Representation.ofMulAction_single]
        by_cases hgx : g * x 0 ∈ H
        · rw [dite_eq_left hgx,
            CFT.Foundations.fNegMid_hom_single_mem H (g • x) (by rw [hg0]; exact hgx),
            CFT.Foundations.diagonalHomEquiv_symm_apply, hgBval]
          have hb : (⟨(g • x) 0, by rw [hg0]; exact hgx⟩ : ↥H) = (⟨g * x 0, hgx⟩ : ↥H) :=
            Subtype.ext hg0
          rw [hb]
        · rw [dite_eq_right hgx,
            CFT.Foundations.fNegMid_hom_single_not_mem H (g • x) (by rw [hg0]; exact hgx),
            map_zero]
      rw [hLHSval, hRHSval]
    -- `fNegNegOne ≫ ψ` factors through `F` (isolated sublemma above).
    have hfn : CFT.Foundations.fNegNegOne H ≫ ψ
        = (Rep.resFunctor H.subtype).map (CFT.Foundations.dualStandardComplex_xIso k G 0).hom
            ≫ F :=
      fNegNegOne_comp_dualHomChains_symm B b
    -- The degree-(-1) readoff component is the `Res ⊣ Coind` transpose of `fNegNegOne ≫ ψ`.
    have hmid : (ModuleCat.Hom.hom ((readOffChainMap B).f (-1))) ψ
        = (Rep.resCoindHomEquiv.{u, u, u, u} H.subtype
            ((CFT.Foundations.dualStandardComplex k G).X 0) B) (CFT.Foundations.fNegNegOne H ≫ ψ) :=
      readOffChainMap_f_negOne_apply B ψ
    -- Adjunction naturality in the left (`res`) variable.
    have hnat : (Rep.resCoindHomEquiv.{u, u, u, u} H.subtype
            ((CFT.Foundations.dualStandardComplex k G).X 0) B)
          ((Rep.resFunctor H.subtype).map (CFT.Foundations.dualStandardComplex_xIso k G 0).hom ≫ F)
        = (CFT.Foundations.dualStandardComplex_xIso k G 0).hom
            ≫ (Rep.resCoindHomEquiv.{u, u, u, u} H.subtype (Rep.ofMulAction k G (Fin 1 → G)) B) F :=
      (Rep.resCoindAdjunction k H.subtype).homEquiv_naturality_left _ _
    have hcombine : (ModuleCat.Hom.hom ((readOffChainMap B).f (-1))) ψ
        = (Rep.resCoindHomEquiv.{u, u, u, u} H.subtype
            ((CFT.Foundations.dualStandardComplex k G).X 0) B)
            ((Rep.resFunctor H.subtype).map (CFT.Foundations.dualStandardComplex_xIso k G 0).hom
              ≫ F) :=
      hmid.trans (congrArg _ hfn)
    rw [hcombine, hnat, hX, CFT.Foundations.dualHomChainsXEquiv_symm_apply, hgcB]
  change (ModuleCat.Hom.hom (CFT.Foundations.standardHomEvalNegOneIso cB).hom)
      ((ModuleCat.Hom.hom ((readOffChainMap B).f (-1))) ψ) = shapiroCoeff B b
  rw [CFT.Foundations.standardHomEvalNegOneIso_hom_apply, hkey,
    LinearEquiv.apply_symm_apply, Finsupp.single_eq_same]

section ScNegOneTauTwo

variable {H' : Type u} [Group H'] [Fintype H'] [DecidableEq H'] (C : Rep k H')

set_option backward.isDefEq.respectTransparency.types false in
/-- **Middle component of the degree-`(-1)` Hom short-complex iso is the evaluation
iso.**  The `τ₂` (middle, degree `-1`) component of `completeStandardHomScNegOneIso C`
is the degree-`(-1)` evaluation isomorphism `standardHomEvalNegOneIso C`
(`Hom_H(X₋₁, C) ≅ C`).  Analogue of `completeStandardHomScZeroIso_hom_τ₂`.

Since `completeStandardHomScNegOneIso` is built from the standard Hom bridge
`tateComplexStandardHomIso` (whose degree-`(-1)` component is
`(dualHomChainsXIso C 0).symm`) and `tateComplexScNegOneIso` (whose `τ₂` is
`chainsIso₀`), this is the degree-`(-1)` reading packaged as the eval iso. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-(-1) Hom short complex τ₂ = eval iso
theorem completeStandardHomScNegOneIso_hom_τ₂ :
    (CFT.Foundations.completeStandardHomScNegOneIso C).hom.τ₂
      = (CFT.Foundations.standardHomEvalNegOneIso C).hom := by
  rw [CFT.Foundations.completeStandardHomScNegOneIso, Iso.trans_hom, ShortComplex.comp_τ₂,
    Iso.symm_hom, Functor.mapIso_inv, HomologicalComplex.shortComplexFunctor'_map_τ₂]
  have hτ : (tateComplexScNegOneIso C).hom.τ₂ = (groupHomology.chainsIso₀ C).hom := by
    simp [tateComplexScNegOneIso]
  rw [hτ]
  -- The evaluation core: `(hom.f (-1)) ≫ evalIso = chainsIso₀`.
  have heval : (CFT.Foundations.tateComplexStandardHomIso C).hom.f (-1)
        ≫ (CFT.Foundations.standardHomEvalNegOneIso C).hom
      = (groupHomology.chainsIso₀ C).hom := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change (ModuleCat.Hom.hom (CFT.Foundations.standardHomEvalNegOneIso C).hom)
        ((ModuleCat.Hom.hom ((CFT.Foundations.tateComplexStandardHomIso C).hom.f (-1))) x)
      = (ModuleCat.Hom.hom (groupHomology.chainsIso₀ C).hom) x
    have h2 : (ModuleCat.Hom.hom ((CFT.Foundations.tateComplexStandardHomIso C).hom.f (-1))) x
        = (CFT.Foundations.dualHomChainsXEquiv C 0).symm x := rfl
    rw [CFT.Foundations.standardHomEvalNegOneIso_hom_apply, h2, LinearEquiv.apply_symm_apply]
    rfl
  rw [← heval]
  exact ((HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ) (-1)).mapIso
    (CFT.Foundations.tateComplexStandardHomIso C)).inv_hom_id_assoc _

/-- Inverse form of `completeStandardHomScNegOneIso_hom_τ₂`: the `τ₂` component of
the inverse iso is `(standardHomEvalNegOneIso C).inv`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
theorem completeStandardHomScNegOneIso_inv_τ₂ :
    (CFT.Foundations.completeStandardHomScNegOneIso C).inv.τ₂
      = (CFT.Foundations.standardHomEvalNegOneIso C).inv := by
  have key : (CFT.Foundations.completeStandardHomScNegOneIso C).hom.τ₂
        ≫ (CFT.Foundations.completeStandardHomScNegOneIso C).inv.τ₂ = 𝟙 _ := by
    rw [← ShortComplex.comp_τ₂, Iso.hom_inv_id]; rfl
  rw [completeStandardHomScNegOneIso_hom_τ₂] at key
  have h := (Iso.eq_inv_comp (CFT.Foundations.standardHomEvalNegOneIso C)).mpr key
  exact h.trans (Category.comp_id _)

end ScNegOneTauTwo

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-cor-res (Prop. 1.20)
/-- **Module-level core of the degree-`(-1)` read-off (Shapiro concentration).**
The short-complex map induced on the two norm short complexes by the composite
chain map `readOffChainMap B` has middle (`τ₂`, degree `-1`) component equal to
the Shapiro concentration map `shapiroCoeff B`, via the two degree-`(-1)`
evaluation-iso `τ₂`-formulas and the module-level read-off
`readOffChainMap_negOne_eval`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-cor-res (Prop. 1.20) -/
lemma readOffChainMap_scNegOne_τ₂ (B : Rep k ↥H) :
    ((completeStandardHomScNegOneIso B).inv ≫
        (HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ)
          (-2) (-1) 0).map (readOffChainMap B) ≫
        (completeStandardHomScNegOneIso
          (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom).τ₂
      = ModuleCat.ofHom (shapiroCoeff B) := by
  rw [ShortComplex.comp_τ₂, ShortComplex.comp_τ₂,
    HomologicalComplex.shortComplexFunctor'_map_τ₂,
    completeStandardHomScNegOneIso_inv_τ₂, completeStandardHomScNegOneIso_hom_τ₂]
  exact readOffChainMap_negOne_eval B

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-cor-res (Prop. 1.20) -/
-- LONG PROOF (79 lines, PORT_STANDARD rule 6).  Is the length necessary?  Yes: it is the
-- assembly of the degree-`(-1)` read-off out of four already-isolated pieces (`readOff_collapse`,
-- `presentation_conj_homologyMap`, the two `completeStandardHomScNegOneIso_*_τ₂` component
-- lemmas) plus the `Submodule.mapQ`/left-homology-data identification of the resulting
-- `ShortComplex.homologyMap`, and every step is used once.  Is there a general lemma to extract?
-- The reusable part was already extracted: `presentation_conj_homologyMap` above is the general
-- presentation-conjugation reduction for an arbitrary chain map, and the τ₂ read-offs are
-- separate lemmas.  Is the strategy suboptimal or circular?  No: conjugate once, reduce to the
-- norm short complexes, then compare the two `mapQ`s on representatives — the direct route.
theorem shapiroNegOne_readOff_core (B : Rep k ↥H) :
    (modifiedHomologyZeroIsoNormShortComplexH B).hom ≫
        (normShortComplex B).moduleCatHomologyIso.inv ≫
        ShortComplex.homologyMap
          ((completeStandardHomScNegOneIso B).inv ≫
            (HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ)
              (-2) (-1) 0).map (readOffChainMap B) ≫
            (completeStandardHomScNegOneIso
              (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom) ≫
        (normShortComplex (Rep.coind H.subtype B : Rep.{u, u, u} k G)).moduleCatHomologyIso.hom ≫
        (modifiedHomologyZeroIsoNormShortComplexH
          (Rep.coind H.subtype B : Rep.{u, u, u} k G)).inv =
      ModuleCat.ofHom (Submodule.mapQ
        ((Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype)
        ((Representation.Coinvariants.ker (Rep.coind H.subtype B).ρ).comap
          (normKer (Rep.coind H.subtype B)).subtype)
        (shapiroNegOneNormKer B)
        (shapiroNegOneNormKer_augmentation_le B)) := by
  set cB := (Rep.coind H.subtype B : Rep.{u, u, u} k G) with hcB
  set ψ : normShortComplex B ⟶ normShortComplex cB :=
    (completeStandardHomScNegOneIso B).inv ≫
      (HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ)
        (-2) (-1) 0).map (readOffChainMap B) ≫
      (completeStandardHomScNegOneIso cB).hom with hψ
  -- The genuinely new fact (deferred to the child): the middle component is `shapiroCoeff`.
  have hτ₂ : ψ.τ₂ = ModuleCat.ofHom (shapiroCoeff B) := readOffChainMap_scNegOne_τ₂ B
  -- The induced map on cycles `ker N_H → ker N_G`, built via `shapiroCoeff` so
  -- its (co)domain instances agree with the `moduleCatLeftHomologyData` kernels.
  have hker : ∀ x ∈ LinearMap.ker (normShortComplex B).g.hom,
      shapiroCoeff B x ∈ LinearMap.ker (normShortComplex cB).g.hom := by
    intro x hx
    have hxk : x ∈ normKer B := hx
    have hmem : (shapiroNegOneNormKer B ⟨x, hxk⟩ : cB.V) ∈ normKer cB :=
      (shapiroNegOneNormKer B ⟨x, hxk⟩).2
    rw [shapiroNegOneNormKer_coe] at hmem
    exact hmem
  set fKlin : LinearMap.ker (normShortComplex B).g.hom →ₗ[k]
      LinearMap.ker (normShortComplex cB).g.hom :=
    LinearMap.codRestrict _ ((shapiroCoeff B).comp
      (LinearMap.ker (normShortComplex B).g.hom).subtype) (fun x => hker x.1 x.2) with hfKlin
  have hrange : LinearMap.range (normShortComplex B).moduleCatToCycles ≤
      Submodule.comap fKlin
        (LinearMap.range (normShortComplex cB).moduleCatToCycles) := by
    rintro c ⟨y, rfl⟩
    have hmem : shapiroCoeff B ((normShortComplex B).f.hom y)
        ∈ Representation.Coinvariants.ker cB.ρ := by
      apply shapiroCoeff_coinvariantsKer_le
      rw [← groupHomology.range_d₁₀_eq_coinvariantsKer]
      exact ⟨y, rfl⟩
    rw [← groupHomology.range_d₁₀_eq_coinvariantsKer] at hmem
    obtain ⟨w, hw⟩ := hmem
    refine ⟨w, ?_⟩
    apply Subtype.ext
    exact hw
  -- The left-homology map data for `ψ`.
  set γ : ShortComplex.LeftHomologyMapData ψ
      (normShortComplex B).moduleCatLeftHomologyData
      (normShortComplex cB).moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom fKlin
      φH := ModuleCat.ofHom (Submodule.mapQ _ _ fKlin hrange)
      commi := by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun x => ?_
        have h := congr($(hτ₂) (x.1))
        change shapiroCoeff B x.1 = ModuleCat.Hom.hom ψ.τ₂ x.1
        exact h.symm
      commf' := by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun y => ?_
        apply Subtype.ext
        have h := congr($(ψ.comm₁₂) y)
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h
        change shapiroCoeff B ((normShortComplex B).f.hom y)
          = (normShortComplex cB).f.hom (ψ.τ₁ y)
        rw [h, hτ₂]
        rfl
      commπ := by
        apply ModuleCat.hom_ext
        ext x
        rfl } with hγ
  -- The homology-level commutation square of `γ`.
  have sq3 : ShortComplex.homologyMap ψ ≫ (normShortComplex cB).moduleCatHomologyIso.hom
      = (normShortComplex B).moduleCatHomologyIso.hom ≫ γ.φH :=
    γ.homologyMap_comm
  rw [reassoc_of% sq3, Iso.inv_hom_id_assoc]
  -- Match the quotient maps on representatives.
  rw [hγ]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun z => ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

/-- **Degree-`(-1)` concrete read-off of the explicit comparison map (section
direction).**  The induced homology map of the explicit `f.op` under
`Hom_↥H(-, B)`, conjugated through the two concrete degree-`(-1)` Hom
presentations, equals the `Submodule.mapQ` induced by the Shapiro concentration
map `shapiroNegOneNormKer B`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-cor-res (Prop. 1.20) -/
theorem shapiroNegOne_readOff (B : Rep k ↥H) :
    (modifiedHomologyZeroIsoCompleteStandardHomNegOne B).hom ≫
        HomologicalComplex.homologyMap
          ((((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).map
            ((HomologicalComplex.opFunctor _ _).map (f (k := k) H).op)) (-1) ≫
        (modifiedHomologyZeroIsoCompleteRestrictedHomNegOne B).inv =
      ModuleCat.ofHom (Submodule.mapQ
        ((Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype)
        ((Representation.Coinvariants.ker (Rep.coind H.subtype B).ρ).comap
          (normKer (Rep.coind H.subtype B)).subtype)
        (shapiroNegOneNormKer B)
        (shapiroNegOneNormKer_augmentation_le B)) := by
  have h1 := readOff_collapse B
  have h2 := presentation_conj_homologyMap B
    (Rep.coind H.subtype B : Rep.{u, u, u} k G) (readOffChainMap B)
  have h3 := shapiroNegOne_readOff_core B
  refine (congrArg
    (fun t => (modifiedHomologyZeroIsoCompleteStandardHomNegOne B).hom ≫ t) h1).trans ?_
  exact h2.trans h3

end CFT.ProfiniteCohomology
