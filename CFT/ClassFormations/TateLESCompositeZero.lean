/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateLESBoundary
import CFT.ClassFormations.FlexibilityConeLegProjection
import CFT.ClassFormations.UNSurjectivityColumnCompositeZero
import CFT.ClassFormations.TateProfiniteZeroSnakeTargetProjection

/-!
# Part 9: the composite-zero halves of the level-compact Tate LES connecting map

Task `class-formations-6-1`.  This module discharges the two `ShortComplex.mk`
composite-zero obligations of the boundary nodes of the level-compact Tate long
exact sequence `\label{cf:tate-les-lc}`(i) (`TateLESStatement.lean`):

* `tateLESMapj_comp_tateδLES` — `Θⁿ(G,A) →ʲ Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A')` composes to
  zero (`tateLESMapj A A'' j n ≫ tateδLES … n hn = 0`, `n ≤ -1`).
* `tateδLES_comp_tateLESMapι` — `Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A') →ⁱ Θⁿ⁺¹(G,A)` composes
  to zero (`tateδLES … n hn ≫ tateLESMapι A' A i (n+1) = 0`, `n ≤ -1`).

## Route

Both split on the position of `n` in `n ≤ -1` (mirroring `tateδLES`):

* **`n ≤ -2`** (negative-range flexibility route, `tateδLESNeg`): the connecting
  map is `flexA''.hom ≫ limit.lift (unSurjColumnδCone) ≫ limitIso.hom ≫ flexA'.inv`.
  The composite-zero reduces, layer by layer over the cofinal `UNNormImageSurjAt`
  subcategory, to the finite-layer composite-zero facts
  `unSurjColumnδFlex'_gmap_comp` / `unSurjColumnδFlex'_comp_fmap`
  (`UNSurjectivityColumnCompositeZero.lean`, `class-formations-6-1-2-2`), bridged
  from `tateProfiniteMap` through the cone-leg projection-naturality lemmas
  `tateProfiniteMap_comp_flexibilityLimitπ_bridge(Residual)`
  (`FlexibilityConeLegProjection.lean`, `class-formations-6-1-3`).

* **`n = -1`** (terminal snake `δ⁻¹`, `tateδZero`): the connecting map is the
  snake `δ⁻¹` of `TateLESBoundaryZeroSnake.lean`, not a finite-layer flexibility
  cone.  Its two composite-zero facts follow from snake naturality; they are
  deferred to `class-formations-6-1-4` (source `j`-side) and
  `class-formations-6-1-5` (residual `i`-side), which are the terminal-segment
  analogues of the `n ≤ -2` layer facts.

## Reuse

`tateLESMapj` / `tateLESMapι` (`TateLESDefs.lean`); `tateδLES` / `tateδLESNeg` /
`tateδLES_of_lt` / `tateδLESNeg_eq` / `tateδLES_neg_one` / `tateδZero`
(`TateLESBoundary.lean`); `unSurjColumnδCone` / `unSurjColumnδFlex'`
(`UNSurjectivityColumnBoundaryCone.lean`);
`unSurjColumnδFlex'_gmap_comp` / `unSurjColumnδFlex'_comp_fmap`
(`UNSurjectivityColumnCompositeZero.lean`);
`tateProfiniteMap_comp_flexibilityLimitπ_bridge(Residual)`,
`unSurjColumnResidualCoeff` (`FlexibilityConeLegProjection.lean`);
`unNormImageSurjProperty_ι_initial` (`UNSurjectivityColumnCofinal.lean`);
`Functor.Initial.limitIso`, `limit.pre_π`, `limit.lift_π`, `limit.hom_ext`.
-/

open CategoryTheory CategoryTheory.Limits Representation CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable {A' A A'' : Rep k G} (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap)
  (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
  (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
  (h : UNSurjHyp A A'' j)

/-! ## Abstract iso/leg combinators

The negative-range glue is reduced to a handful of purely categorical
reassociation facts stated over *abstract* morphisms.  This is essential
(ELABORATION technique 5): instantiating an abstract lemma forces the
`univNormFamily`/`unUnivNormFamily` flexibility-limit identification exactly once,
whereas a `rw`/`conv`/`slice` inside the concrete goal re-`whnf`s that
cross-family defeq on every step and diverges. -/

/-- Leg composite-zero, source `j`-side shape: with the cone leg written
`q ≫ δ`, the bridge `P ≫ Fh ≫ q = Fa ≫ qa ≫ g` and the layer fact `g ≫ δ = 0`
force `(P ≫ Fh) ≫ q ≫ δ = 0`. -/
private theorem legCompZero {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {W X L R S Xa La : C}
    (P : W ⟶ X) (Fh : X ⟶ L) (q : L ⟶ R) (δ : R ⟶ S)
    (Fa : W ⟶ Xa) (qa : Xa ⟶ La) (g : La ⟶ R)
    (hb : P ≫ Fh ≫ q = Fa ≫ qa ≫ g) (hz : g ≫ δ = 0) :
    (P ≫ Fh) ≫ q ≫ δ = 0 := by
  have e : (P ≫ Fh) ≫ q ≫ δ = (P ≫ Fh ≫ q) ≫ δ := by simp only [Category.assoc]
  rw [e, hb, Category.assoc, Category.assoc, hz, comp_zero, comp_zero]

/-- Post-composition cancellation: if `f ≫ e₁ ≫ e₂ = 0` and `e₁`, `e₂` are split
by right inverses (`e₁ ≫ e₁inv = 𝟙`, `e₂ ≫ e₂inv = 𝟙`), then `f = 0`. -/
private theorem eqZero_of_postcomp {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {W Y Z T : C} (f : W ⟶ Y) (e1 : Y ⟶ Z) (e2 : Z ⟶ T)
    (e1inv : Z ⟶ Y) (e2inv : T ⟶ Z)
    (h1 : e1 ≫ e1inv = 𝟙 Y) (h2 : e2 ≫ e2inv = 𝟙 Z)
    (hz : f ≫ e1 ≫ e2 = 0) : f = 0 := by
  have hkey : (f ≫ e1 ≫ e2) ≫ e2inv ≫ e1inv = f := by
    simp only [Category.assoc]
    rw [← Category.assoc e2 e2inv e1inv, h2, Category.id_comp, h1, Category.comp_id]
  rw [← hkey, hz, zero_comp]

/-- Leg composite-zero, residual `i`-side shape.  After testing the codomain
limit projection `πAU` (identified with `qa` via `hpreA`), the residual bridge
`tp ≫ fah ≫ qa = fa'h ≫ qres ≫ resCoeff`, the flexibility retraction
`fa'inv ≫ fa'h = 𝟙`, the cofinality identity `lir ≫ qres = πresU`, the cone leg
`LL ≫ πresU = q'' ≫ δ`, and the layer fact `δ ≫ resCoeff = 0` force the whole
per-`U` leg to vanish. -/
private theorem legCompZero2 {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {P0 Lres Mres TA' TA MA Na RAU RresU L2'' : C}
    (LL : P0 ⟶ Lres) (lir : Lres ⟶ Mres) (fa'inv : Mres ⟶ TA') (tp : TA' ⟶ TA)
    (fah : TA ⟶ MA) (riAinv : MA ⟶ Na) (πAU : Na ⟶ RAU)
    (qa : MA ⟶ RAU) (fa'h : TA' ⟶ Mres) (qres : Mres ⟶ RresU) (resCoeff : RresU ⟶ RAU)
    (πresU : Lres ⟶ RresU) (q'' : P0 ⟶ L2'') (δ : L2'' ⟶ RresU)
    (hpreA : riAinv ≫ πAU = qa)
    (hbridge : tp ≫ fah ≫ qa = fa'h ≫ qres ≫ resCoeff)
    (hinv : fa'inv ≫ fa'h = 𝟙 Mres)
    (hpreRes : lir ≫ qres = πresU)
    (hlift : LL ≫ πresU = q'' ≫ δ)
    (hcomp : δ ≫ resCoeff = 0) :
    ((LL ≫ lir ≫ fa'inv ≫ tp) ≫ fah ≫ riAinv) ≫ πAU = 0 := by
  simp only [Category.assoc]
  rw [hpreA, hbridge, reassoc_of% hinv, reassoc_of% hpreRes,
    reassoc_of% hlift, hcomp, comp_zero]

/-! ## Terminal-segment (`n = -1`) per-layer snake fact -/

/-- Epi-cancellation reduction, stated over *abstract* morphisms (ELABORATION
technique 5).  To prove `a ≫ b = 0` it suffices to precompose with an epi `q` and
factor: with `q ≫ a = gMap ≫ q''` (naturality), `q'' ≫ b = δU` (factorization), and
`gMap ≫ δU = 0` (exactness), one gets `q ≫ (a ≫ b) = 0`, hence `a ≫ b = 0`.  Stating
this abstractly forces the functorial-`.map` Hom-instance diamond on the intermediate
object to be unified once, at instantiation, rather than re-checked by `rw`. -/
private theorem cancelEpiFactorZero {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {W X Y Z T : C} (q : W ⟶ X) [Epi q] (a : X ⟶ Y) (b : Y ⟶ T)
    (gMap : W ⟶ Z) (q'' : Z ⟶ Y) (δU : Z ⟶ T)
    (hnat : q ≫ a = gMap ≫ q'') (hfac : q'' ≫ b = δU) (hex : gMap ≫ δU = 0) :
    a ≫ b = 0 := by
  refine (cancel_epi q).1 ?_
  rw [comp_zero, ← Category.assoc, hnat, Category.assoc, hfac, hex]

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex cf:tate-les-lc(i) (terminal snake per-layer j-side composite-zero)
/-- **Per-layer terminal-snake composite-zero, source `j`-side** (terminal segment
of `cf:tate-les-lc`(i)).  At each cofinal layer `U` (with `UNNormImageSurjAt A A'' j U`),
the degree-`(-1)` layer `j`-map `(unSurjColumn A A'' j U).g` on Tate cohomology,
followed by the *factored* terminal snake connecting map `δ̄_U`
(`unSnakeδFactored_U`), composes to zero.  This is the finite-layer snake-lemma
exactness at `Θ⁻¹(X₃)` (the image of the `H⁻¹` map induced by `j : X₂ → X₃` lies in
the kernel of the snake connecting map `δ⁻¹`), the terminal-segment (`n = -1`)
analogue of the negative-range finite-layer fact `unSurjColumnδFlex'_gmap_comp`
(`class-formations-6-1-2-2`).  It is proved from the finite-layer snake API
(`unSnakeδFactored_U`, `unSnakeδ_U`, `normSnakeInputUN`), NOT from the
flexibility-limit cone used for `n ≤ -2`. -/
theorem gmap_comp_unSnakeδFactored (U : OpenNormalSubgroup G)
    (hU : UNNormImageSurjAt A A'' j U) :
    (tateCohomologyFunctor (-1)).map (unSurjColumn A A'' j U).g
        ≫ unSnakeδFactored_U A' A A'' i j hij hexact hmono U hU = 0 := by
  -- `q_A = unSnakeQ A U` is epi (`unSnakeQ_epi`); precompose with it and cancel.  The
  -- reduction consumes the `q`-naturality `unSnakeQ_comp_gmap` (`…-4-1-1`), the
  -- factorization `q_{A''} ≫ δ̄_U = δ_U` (`unSnakeδFactored_q_comp`), and the honest-
  -- kernel snake exactness `unSnakeSourceGMap ≫ δ_U = 0`
  -- (`unSnakeSourceGMap_comp_unSnakeδ_U`, the conjugated `SnakeInput.L₀_g_δ`).
  -- Reduce via the abstract `cancelEpiFactorZero` with `q := unSnakeQ A U` (epi):
  --   naturality `unSnakeQ_comp_gmap` (`…-4-1-1`), factorization
  --   `unSnakeδFactored_q_comp`, exactness `unSnakeSourceGMap_comp_unSnakeδ_U`.
  exact cancelEpiFactorZero (unSnakeQ A U) _ _
    (unSnakeSourceGMap A' A A'' i j hij hexact hmono U hU)
    (unSnakeQ A'' U) (unSnakeδ_U A' A A'' i j hij hexact hmono U hU)
    (unSnakeQ_comp_gmap A' A A'' i j hij hexact hmono U hU)
    (unSnakeδFactored_q_comp A' A A'' i j hij hexact hmono U hU)
    (unSnakeSourceGMap_comp_unSnakeδ_U A' A A'' i j hij hexact hmono U hU)

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex cf:tate-les-lc(i) (terminal snake per-layer i-side composite-zero)
/-- **Per-layer terminal-snake composite-zero, residual `i`-side** (terminal segment
of `cf:tate-les-lc`(i)).  At each cofinal layer `U` (with `UNNormImageSurjAt A A'' j U`),
the *factored* terminal snake connecting map `δ̄_U` (`unSnakeδFactored_U`) followed by
the shared `i`-induced snake-target cokernel-row map `snakeTargetInducedMap`
(`= unSnakeL₃X₁Iso.inv ≫ (normSnakeInputUN …).L₃.f ≫ snakeTargetπ₂Iso.hom`) composes to
zero.  This is the terminal-segment (`n = -1`) analogue of the negative-range
finite-layer fact `unSurjColumnδFlex'_comp_fmap` (`class-formations-6-1-2-2`).

Proof: precompose with the source quotient epi `q_U = unSnakeQ A'' U` (`unSnakeQ_epi`),
which recovers the unfactored `δ_U = unSnakeδ_U` via `unSnakeδFactored_q_comp`; the
residual leg is then the per-layer terminal snake exactness `δ_U ≫ (unSnakeL₃X₁Iso.inv ≫
L₃.f) = 0` (`unSnakeδ_U_comp_L₃_f`, `class-formations-6-1-5-1`) with the trailing
`snakeTargetπ₂Iso.hom` carried through by `reassoc_of%`. -/
theorem unSnakeδFactored_U_comp_snakeTargetInducedMap (U : OpenNormalSubgroup G)
    (hU : UNNormImageSurjAt A A'' j U) :
    unSnakeδFactored_U A' A A'' i j hij hexact hmono U hU
        ≫ snakeTargetInducedMap A' A A'' i j hij hexact hmono U hU = 0 := by
  refine (cancel_epi (unSnakeQ A'' U)).1 ?_
  rw [comp_zero, ← Category.assoc,
    unSnakeδFactored_q_comp A' A A'' i j hij hexact hmono U hU, snakeTargetInducedMap,
    reassoc_of% (unSnakeδ_U_comp_L₃_f A' A A'' i j hij hexact hmono U hU), zero_comp]

/-- Peel the final iso off a right-associated triple composite: from `f ≫ a = 0`
conclude `f ≫ a ≫ b ≫ c = 0` (`b ≫ c` being the tail that carries the zero).
Stated over abstract morphisms so the associativity normalisation happens once,
away from the cross-family flexibility-limit defeq. -/
private theorem peelLastZero {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {W X Y Z T : C} (f : W ⟶ X) (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (h : f ≫ (a ≫ b) = 0) : f ≫ a ≫ b ≫ c = 0 := by
  have e : f ≫ a ≫ b ≫ c = (f ≫ (a ≫ b)) ≫ c := by simp only [Category.assoc]
  rw [e, h, zero_comp]

/-- Residual `i`-side leg-vanishing combinator, stated over *abstract* morphisms
(ELABORATION technique 5, mirroring `peelLastZero`).  With the limit connecting map
written `a ≫ b ≫ cIso` (source cofinality iso, `limMap`, target cofinality iso) and
the snake-target projection written `pInv ≫ pi`, the `cIso ≫ pInv = 𝟙` cancellation and
the per-layer vanishing `b ≫ pi ≫ s = 0` force the whole leg to vanish.  Instantiating
this abstractly forces the `unSnakeδFactoredLimit`/`unSnakeTargetProj`
flexibility-limit defeq to be unified once, avoiding the re-`whnf` divergence of a
direct `simp`/`rw` unfolding. -/
private theorem legTargetZero {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {P0 M0 L0 R0 D0 T0 : C}
    (a : P0 ⟶ M0) (b : M0 ⟶ L0) (cIso : L0 ⟶ R0) (pInv : R0 ⟶ L0)
    (pi : L0 ⟶ D0) (s : D0 ⟶ T0)
    (hpi : b ≫ pi ≫ s = 0) (hc : cIso ≫ pInv = 𝟙 L0) :
    (a ≫ b ≫ cIso) ≫ (pInv ≫ pi) ≫ s = 0 := by
  have e : (a ≫ b ≫ cIso) ≫ (pInv ≫ pi) ≫ s = a ≫ b ≫ (cIso ≫ pInv) ≫ pi ≫ s := by
    simp only [Category.assoc]
  rw [e, hc, Category.id_comp, hpi, comp_zero]

/-! ## Goal 1: `tateLESMapj ≫ tateδLES = 0` -/

/-- **Restricted-limit leg vanishing at `n = -1`** (source `j`-side): the map into the
*restricted* target limit `limit (ι ⋙ tgt)` (before the trailing cofinality/target isos)
vanishes, layer by layer over the cofinal `UN`-surjectivity subcategory.  Each layer is
discharged by the abstract `legCompZero` (instantiated once, ELABORATION technique 5),
consuming the source `j`-side bridge `tateProfiniteMap_comp_flexibilityLimitπ_bridge` and
the finite-layer snake fact `gmap_comp_unSnakeδFactored` (`class-formations-6-1-4-1`).
Extracted from `tateLESMapj_comp_tateδLES` (PORT_STANDARD.md §3 rule 6). -/
-- Long proof (≈52 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Necessary?  Mostly statement bulk: one `limit.hom_ext`, then the two term-mode
--   associativity transports `hlp`/`step` that restate the leg with the full
--   `Functor.Initial.limitIso`/`limMap` terms, then one `legCompZero` instance.
-- * Lemma to extract / construction to fix?  The layer content is already extracted
--   (`legCompZero`, `gmap_comp_unSnakeδFactored`, the `j`-side bridge); what is left is
--   the restatement of long categorical terms, which `simp`/`rw` re-`whnf` badly here.
-- * Suboptimal or circular?  No; a direct `simp [limMap_π]` was the diverging alternative.
private theorem tateProfiniteMap_comp_limMap_unSnakeδFactored_zero (hA : IsLevelCompact A)
    [(unNormImageSurjProperty A A'' j).ι.Initial] :
  (tateProfiniteMap A A'' j (-1) ≫ (tateδZeroSnakeSourceIso A'' hA'').hom)
        ≫ (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)))).inv
          ≫ limMap (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono) = 0 := by
  apply limit.hom_ext
  intro U
  rw [zero_comp]
  have hmm := limMap_π (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono) U
  have hpre : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)))).inv
        ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
            (univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1))) U
      = (univNormFamily A'').flexibilityLimitπ (-1) (le_refl (-1)) U.obj :=
    limit.pre_π ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)))
      (unNormImageSurjProperty A A'' j).ι U
  have hlp :=
    (Category.assoc
        (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)))).inv
        (limMap (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono))
        (limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U)).trans
      ((congrArg (fun m =>
          (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)))).inv ≫ m) hmm).trans
        (((Category.assoc
            (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
              ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)))).inv
            (limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
              (univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1))) U)
            ((unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono).app U)).symm).trans
          (congrArg (fun m =>
            m ≫ (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono).app U) hpre)))
  have hleg := legCompZero
    (tateProfiniteMap A A'' j (-1))
    (flexibility hA'' (univNormFamily A'')
      (fun V => layerUniversalNorms_isClosed hA'' V) (le_refl (-1))).hom
    ((unUnivNormFamily A'').flexibilityLimitπ (-1) (le_refl (-1)) U.obj)
    (unSnakeδFactored_U A' A A'' i j hij hexact hmono U.obj U.2)
    (flexibility hA (univNormFamily A)
      (fun V => layerUniversalNorms_isClosed hA V) (le_refl (-1))).hom
    ((unUnivNormFamily A).flexibilityLimitπ (-1) (le_refl (-1)) U.obj)
    ((tateCohomologyFunctor (-1)).map (unSurjColumn A A'' j U.obj).g)
    (tateProfiniteMap_comp_flexibilityLimitπ_bridge A A'' j hA hA'' (-1) (le_refl (-1)) U.obj)
    (gmap_comp_unSnakeδFactored i j hij hexact hmono U.obj U.2)
  have step := (Category.assoc
      (tateProfiniteMap A A'' j (-1) ≫ (tateδZeroSnakeSourceIso A'' hA'').hom)
      ((Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)))).inv
        ≫ limMap (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono))
      (limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U)).trans
    (congrArg (fun m =>
        (tateProfiniteMap A A'' j (-1) ≫ (tateδZeroSnakeSourceIso A'' hA'').hom) ≫ m) hlp)
  exact step.trans hleg

-- blueprint.tex cf:tate-les-lc(i) (composite-zero at the node Θⁿ(G,A''), n ≤ -1)
/-- **Composite-zero at `Θⁿ(G,A'')`** (`cf:tate-les-lc`(i)): the same-degree map
`Θⁿ(G,A) →ʲ Θⁿ(G,A'')` followed by the connecting map `δⁿ` composes to zero
(`n ≤ -1`).  In the negative range `n ≤ -2` this reduces layer-by-layer to the
finite-layer fact `N_U(j) ≫ δⁿ_U = 0`; at `n = -1` it is the snake terminal fact
(`class-formations-6-1-4`). -/
-- Long proof (≈74 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Necessary?  It is a two-case split (`n = -1` snake branch, `n ≤ -2` flexibility branch)
--   whose leg facts are extracted (`tateProfiniteMap_comp_limMap_unSnakeδFactored_zero`,
--   `legCompZero`); each branch only unfolds `tateδLES` and peels the trailing isos.
-- * Lemma to extract?  The `n ≤ -2` leg (`key`) is ~30 lines of term-mode transports of the
--   same shape as the extracted `n = -1` leg; extracting it would only move the statement.
-- * Suboptimal or circular?  No.
theorem tateLESMapj_comp_tateδLES (n : ℤ) (hn : n ≤ -1) :
    tateLESMapj A A'' j n
        ≫ tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn = 0 := by
  by_cases hne : n = -1
  · subst hne
    have := unNormImageSurjProperty_ι_initial A A'' j h
    rw [tateδLES_neg_one]
    have key0 := tateProfiniteMap_comp_limMap_unSnakeδFactored_zero i j hij hexact hmono hA'' hA
    -- Peel the trailing cofinality/target iso `limIso.hom` off `unSnakeδFactoredLimit`
    -- through the abstract `peelLastZero` (whose associativity normalisation is done on
    -- abstract morphisms, avoiding the cross-family flexibility-limit defeq trap).
    have key : (tateProfiniteMap A A'' j (-1) ≫ (tateδZeroSnakeSourceIso A'' hA'').hom)
          ≫ unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h = 0 :=
      peelLastZero
        (tateProfiniteMap A A'' j (-1) ≫ (tateδZeroSnakeSourceIso A'' hA'').hom)
        (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)))).inv
        (limMap (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono))
        (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).hom
        key0
    -- Conclude: unfold `tateLESMapj`/`tateδZero`, cancel the identity source `eqToHom`,
    -- and carry `key`'s zero through the trailing target `eqToHom`.
    have hz1 : tateδZero A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h
        = (tateδZeroSnakeSourceIso A'' hA'').hom
          ≫ unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h
          ≫ (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom := rfl
    simp only [tateLESMapj, hz1, eqToHom_refl, Category.id_comp, Category.assoc]
    rw [reassoc_of% key]
    rw [zero_comp]
  · have hn1 : n + 1 ≤ -1 := by
      have hlt : n < -1 := lt_of_le_of_ne hn hne
      omega
    have := unNormImageSurjProperty_ι_initial A A'' j h
    simp only [tateLESMapj]
    rw [tateδLES_of_lt A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1,
      tateδLESNeg_eq A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1]
    -- The map into the *restricted* residual limit already vanishes; the trailing
    -- isos (`limitIso.hom`, `flexA'.inv`) then carry the zero through via
    -- `reassoc_of% key`.  `key` is stated left-associated for that.
    have key : (tateProfiniteMap A A'' j n
          ≫ (flexibility hA'' (univNormFamily A'')
              (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom)
          ≫ limit.lift _ (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1) = 0 := by
      apply limit.hom_ext
      intro U
      -- Consume `limit.lift_π` (which owns the cross-family defeq) in term mode, then
      -- discharge the leg via the abstract `legCompZero` (instantiated once).
      have hlp := limit.lift_π
        (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1) U
      have step := (Category.assoc
          (tateProfiniteMap A A'' j n
            ≫ (flexibility hA'' (univNormFamily A'')
                (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom)
          (limit.lift _ (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1))
          (limit.π _ U)).trans
        (congrArg (fun m =>
            (tateProfiniteMap A A'' j n
              ≫ (flexibility hA'' (univNormFamily A'')
                  (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom) ≫ m) hlp)
      have hleg := legCompZero
        (tateProfiniteMap A A'' j n)
        (flexibility hA'' (univNormFamily A'')
          (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom
        ((unUnivNormFamily A'').flexibilityLimitπ n hn U.obj)
        (unSurjColumnδFlex' A' A A'' i j hij hexact hmono U.obj U.2 n)
        (flexibility hA (univNormFamily A)
          (fun V => layerUniversalNorms_isClosed hA V) hn).hom
        ((unUnivNormFamily A).flexibilityLimitπ n hn U.obj)
        ((tateCohomologyFunctor n).map (unSurjColumn A A'' j U.obj).g)
        (tateProfiniteMap_comp_flexibilityLimitπ_bridge A A'' j hA hA'' n hn U.obj)
        (unSurjColumnδFlex'_gmap_comp A' A A'' i j hij hexact hmono U.obj U.2 n)
      rw [zero_comp]
      exact step.trans hleg
    rw [reassoc_of% key]
    simp

/-! ## Goal 2: `tateδLES ≫ tateLESMapι = 0` -/

omit [TotallyDisconnectedSpace G] in
/-- **Joint monicity of the `A`-side layer projections** over the cofinal
`UNNormImageSurjAt` family.  Via the universal-norm presentation
`tateProfiniteZeroIsoQuot A hA : Θ⁰(G,A) ≅ A^G/N_G A`, a map into `Θ⁰(G,A)` vanishes iff
every representative lands in `N_G A = ⋂_U N_{G/U}A(U)`; the cofinal subfamily suffices
because `N_G A = ⨅ normImage` and (by `normImage_mono` + cofinality of `UNSurjHyp`) the
intersection over the cofinal layers equals the full intersection.  Each cofinal
projection detects `c ∈ range (unLayerNorm A V) ⊆ normImage A V ⊆ normImage A U`.
Extracted from `tateδLES_comp_tateLESMapι` (PORT_STANDARD.md §3 rule 6). -/
private theorem tateProfinite_zero_eq_zero_of_projA_U (j : A ⟶ A'') (hA : IsLevelCompact A)
    (h : UNSurjHyp A A'' j) {Z : ModuleCat.{u} k} (fmap : Z ⟶ tateProfinite A 0)
    (hfm : ∀ (U : OpenNormalSubgroup G), UNNormImageSurjAt A A'' j U →
      fmap ≫ projA_U A hA U = 0) : fmap = 0 := by
  have key : fmap ≫ (tateProfiniteZeroIsoQuot A hA).hom = 0 → fmap = 0 := by
    intro hk
    have hrw : fmap = (fmap ≫ (tateProfiniteZeroIsoQuot A hA).hom)
        ≫ (tateProfiniteZeroIsoQuot A hA).inv := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hrw, hk, zero_comp]
  apply key
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply]
  obtain ⟨S, hcof, hSsurj⟩ := h
  set w := (tateProfiniteZeroIsoQuot A hA).hom.hom (fmap.hom z) with hw
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective
    ((universalNorms A).comap (invariants A.ρ).subtype) w
  rw [← hc, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, mem_universalNorms]
  intro U
  obtain ⟨V, hVS, hVU⟩ := hcof U
  have hg : (fmap ≫ (tateProfiniteZeroIsoQuot A hA).hom)
      ≫ ModuleCat.ofHom (projA_U_quot A hA V) = 0 := by
    have h0 := hfm V (hSsurj V hVS)
    rw [projA_U] at h0
    have h0' := congrArg
      (· ≫ (ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom (unLayerNorm A V))).hom) h0
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, zero_comp] using h0'
  have hgz := congrArg (fun m : Z ⟶ _ => m.hom z) hg
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    ModuleCat.hom_zero, LinearMap.zero_apply] at hgz
  rw [← hw, ← hc, projA_U_quot, Submodule.mapQ_apply, LinearMap.id_apply,
    Submodule.Quotient.mk_eq_zero] at hgz
  obtain ⟨y, hy⟩ := hgz
  refine normImage_mono hVU ?_
  rw [normImage, Submodule.mem_map]
  refine ⟨layerNorm A V ((layerUniversalNorms A V).subtype y),
    LinearMap.mem_range_self _ _, ?_⟩
  rw [← hy]
  rfl

/-- **Terminal-snake core composite-zero** `tateδZero ≫ Θ⁰(i) = 0` (residual `i`-side):
the limit connecting map vanishes after every cofinal snake-target projection
(`unSnakeδFactored_U_comp_snakeTargetInducedMap`), and the `A`-side layer projections are
jointly monic (`tateProfinite_zero_eq_zero_of_projA_U`).  Extracted from
`tateδLES_comp_tateLESMapι` (PORT_STANDARD.md §3 rule 6). -/
-- Long proof (≈52 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Necessary?  Two steps: the per-layer vanishing `hzero` (one `limMap_π` rewrite and the
--   abstract `legTargetZero`, whose argument list is the bulk) and the joint-monicity
--   reduction through `tateProfinite_zero_eq_zero_of_projA_U` (already extracted).
-- * Lemma to extract / construction to fix?  No further general lemma: `legTargetZero` is
--   the abstract core; the remaining text names the limit isos explicitly.
-- * Suboptimal or circular?  No.
private theorem tateδZero_comp_tateProfiniteMap_zero :
    tateδZero A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h
        ≫ tateProfiniteMap A' A i 0 = 0 := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  -- **Per-layer vanishing** of the limit connecting map into the snake target,
  -- post-composed with the shared `i`-induced cokernel-row map.  The limit-level `δ̄`
  -- projects (`limMap_π`) to the per-layer factored `δ̄_U` (`unSnakeδFactoredNatTrans`),
  -- whose composite with `snakeTargetInducedMap` vanishes
  -- (`unSnakeδFactored_U_comp_snakeTargetInducedMap`); the leading cofinality iso and
  -- source projection are carried through by `comp_zero`.
  have hzero : ∀ (U : OpenNormalSubgroup G) (hU : UNNormImageSurjAt A A'' j U),
      unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h
          ≫ unSnakeTargetProj A' A A'' i j hij hexact hmono h ⟨U, hU⟩
          ≫ snakeTargetInducedMap A' A A'' i j hij hexact hmono U hU = 0 := by
    intro U hU
    have hleg' : (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono).app ⟨U, hU⟩
        ≫ snakeTargetInducedMap A' A A'' i j hij hexact hmono U hU = 0 :=
      unSnakeδFactored_U_comp_snakeTargetInducedMap i j hij hexact hmono U hU
    -- per-layer vanishing of `limMap δ̄ ≫ π ⚫ ≫ s` (no `unSnakeδFactoredLimit` unfolding)
    have hpi : limMap (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono)
        ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
            unSnakeTargetDiagram A' A A'' i j hij hexact hmono) ⟨U, hU⟩
        ≫ snakeTargetInducedMap A' A A'' i j hij hexact hmono U hU = 0 := by
      rw [← Category.assoc, limMap_π, Category.assoc, hleg', comp_zero]
    -- assemble via the abstract leg combinator; the conclusion defeq-matches
    -- `unSnakeδFactoredLimit ≫ unSnakeTargetProj ⟨U,hU⟩ ≫ snakeTargetInducedMap`.
    exact legTargetZero
      (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)))).inv
      (limMap (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono))
      (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).hom
      (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).inv
      (limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          unSnakeTargetDiagram A' A A'' i j hij hexact hmono) ⟨U, hU⟩)
      (snakeTargetInducedMap A' A A'' i j hij hexact hmono U hU)
      hpi (Iso.hom_inv_id _)
  have hz : tateδZero A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h
      = (tateδZeroSnakeSourceIso A'' hA'').hom
        ≫ unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h
        ≫ (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom :=
    rfl
  have hmid : unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h
      ≫ (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom
        ≫ tateProfiniteMap A' A i 0 = 0 := by
    refine tateProfinite_zero_eq_zero_of_projA_U j hA h _ (fun U hU => ?_)
    have hbridge := tateδZeroSnakeTargetIso_hom_comp_tateProfiniteMap_comp_projA_U
      A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h ⟨U, hU⟩
    rw [Category.assoc, Category.assoc, hbridge]
    exact hzero U hU
  rw [hz]
  simp only [Category.assoc]
  rw [hmid, comp_zero]

/-- **Residual leg vanishing for `n ≤ -2`** (`i`-side): the residual composite out of the
boundary cone `unSurjColumnδCone` vanishes; checked on the cofinal `A`-side projections
through `eqZero_of_postcomp` and the abstract `legCompZero2`.  Extracted from
`tateδLES_comp_tateLESMapι` (PORT_STANDARD.md §3 rule 6). -/
-- Long proof (≈63 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Necessary?  Statement bulk: `eqZero_of_postcomp` and `legCompZero2` are the abstract
--   cores and take 6 resp. 17 explicit morphisms/facts; `hpreA`/`hpreRes` are the two
--   cofinality projection laws (`limit.pre_π`).
-- * Lemma to extract?  The two `limit.pre_π` laws are instances of one Mathlib lemma; a
--   wrapper would not shorten the call.  Construction: none of ours is unfolded.
-- * Suboptimal or circular?  No.
private theorem unSurjColumnδCone_lift_comp_tateProfiniteMap_zero (n : ℤ) (hn : n ≤ -1)
    (hn1 : n + 1 ≤ -1) [(unNormImageSurjProperty A A'' j).ι.Initial] :
    limit.lift
        ((unNormImageSurjProperty A A'' j).ι ⋙
          (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)
        (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1)
      ≫ (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)).hom
        ≫ (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
            (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).inv
        ≫ tateProfiniteMap A' A i (n + 1) = 0 := by
  set LL := limit.lift
    ((unNormImageSurjProperty A A'' j).ι ⋙
      (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)
    (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1) with hLL
  set lir := Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
    ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) with hlir
  refine eqZero_of_postcomp _
    (flexibility hA (univNormFamily A)
      (fun V => layerUniversalNorms_isClosed hA V) hn1).hom
    (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
      ((unUnivNormFamily A).flexibilityDiagram (n + 1) hn1)).inv
    (flexibility hA (univNormFamily A)
      (fun V => layerUniversalNorms_isClosed hA V) hn1).inv
    (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
      ((unUnivNormFamily A).flexibilityDiagram (n + 1) hn1)).hom
    (Iso.hom_inv_id _) (Iso.inv_hom_id _) ?_
  apply limit.hom_ext
  intro U
  rw [zero_comp]
  have hpreA : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
        ((unUnivNormFamily A).flexibilityDiagram (n + 1) hn1)).inv
        ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          (unUnivNormFamily A).flexibilityDiagram (n + 1) hn1) U
      = (unUnivNormFamily A).flexibilityLimitπ (n + 1) hn1 U.obj :=
    limit.pre_π ((unUnivNormFamily A).flexibilityDiagram (n + 1) hn1)
      (unNormImageSurjProperty A A'' j).ι U
  have hpreRes : lir.hom
        ≫ (unResidualFamily A' A A'' i j hij).flexibilityLimitπ (n + 1) hn1 U.obj
      = limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) U := by
    have hpre : lir.inv
          ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
            (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) U
        = (unResidualFamily A' A A'' i j hij).flexibilityLimitπ (n + 1) hn1 U.obj := by
      rw [hlir]
      exact limit.pre_π ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)
        (unNormImageSurjProperty A A'' j).ι U
    exact (Iso.eq_inv_comp _).mp hpre.symm
  exact legCompZero2 LL lir.hom
    (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
      (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).inv
    (tateProfiniteMap A' A i (n + 1))
    (flexibility hA (univNormFamily A)
      (fun V => layerUniversalNorms_isClosed hA V) hn1).hom
    (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
      ((unUnivNormFamily A).flexibilityDiagram (n + 1) hn1)).inv
    (limit.π _ U)
    ((unUnivNormFamily A).flexibilityLimitπ (n + 1) hn1 U.obj)
    (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
      (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).hom
    ((unResidualFamily A' A A'' i j hij).flexibilityLimitπ (n + 1) hn1 U.obj)
    (unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U.obj (n + 1))
    (limit.π _ U)
    ((unUnivNormFamily A'').flexibilityLimitπ n hn U.obj)
    (unSurjColumnδFlex' A' A A'' i j hij hexact hmono U.obj U.2 n)
    hpreA
    (tateProfiniteMap_comp_flexibilityLimitπ_bridgeResidual A' A A'' i j hij hexact hmono
      hA' hA (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) (n + 1) hn1
      U.obj)
    (Iso.inv_hom_id _) hpreRes
    (limit.lift_π (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1) U)
    (unSurjColumnδFlex'_comp_fmap A' A A'' i j hij hexact hmono U.obj U.2 n)

-- blueprint.tex cf:tate-les-lc(i) (composite-zero at the node Θⁿ⁺¹(G,A'), n ≤ -1)
/-- **Composite-zero at `Θⁿ⁺¹(G,A')`** (`cf:tate-les-lc`(i)): the connecting map
`δⁿ` followed by the same-degree map `Θⁿ⁺¹(G,A') →ⁱ Θⁿ⁺¹(G,A)` composes to zero
(`n ≤ -1`).  In the negative range `n ≤ -2` this reduces layer-by-layer to the
finite-layer fact `δⁿ_U ≫ (A'(U) ↪ UN_U(A)) = 0`; at `n = -1` it is the snake
terminal fact (`class-formations-6-1-5`). -/
-- Long proof (≈56 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Necessary?  After extracting the joint monicity, the core composite-zero and the
--   `n ≤ -2` residual leg into the private lemmas above, what remains is the case split, the
--   `eqToHom` degree transport `(-1) + 1 = 0` and the trailing-iso `calc`.
-- * Lemma to extract?  No: the `suffices` degree transport is specific to `tateLESMapι`.
-- * Suboptimal or circular?  No.
theorem tateδLES_comp_tateLESMapι (n : ℤ) (hn : n ≤ -1) :
    tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn
        ≫ tateLESMapι A' A i (n + 1) = 0 := by
  by_cases hne : n = -1
  · subst hne
    have := unNormImageSurjProperty_ι_initial A A'' j h
    have core := tateδZero_comp_tateProfiniteMap_zero i j hij hexact hmono hA' hA hA'' hi hj h
    -- Transport `core` across the `eqToHom` degree identifications `(-1)+1 = 0`.
    rw [tateδLES_neg_one]
    simp only [tateLESMapι]
    suffices H : ∀ (m : ℤ), m = 0 →
        ∀ (e1 : tateProfinite A'' (-1) = tateProfinite A'' (-1))
          (e2 : tateProfinite A' 0 = tateProfinite A' m),
        (eqToHom e1 ≫ tateδZero A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h
            ≫ eqToHom e2) ≫ tateProfiniteMap A' A i m = 0 by
      exact H ((-1) + 1) (by norm_num) _ _
    intro m hm
    subst hm
    intro e1 e2
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact core
  · have hn1 : n + 1 ≤ -1 := by
      have hlt : n < -1 := lt_of_le_of_ne hn hne
      omega
    have := unNormImageSurjProperty_ι_initial A A'' j h
    simp only [tateLESMapι]
    rw [tateδLES_of_lt A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1,
      tateδLESNeg_eq A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1]
    set LL := limit.lift
      ((unNormImageSurjProperty A A'' j).ι ⋙
        (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)
      (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1) with hLL
    set lir := Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
      ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) with hlir
    have Mkey : LL ≫ lir.hom
          ≫ (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
              (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).inv
          ≫ tateProfiniteMap A' A i (n + 1) = 0 :=
      unSurjColumnδCone_lift_comp_tateProfiniteMap_zero i j hij hexact hmono hA' hA hA'' hi hj
        n hn hn1
    -- Collapse the trailing iso `flexA''.hom` against `Mkey`.
    calc ((flexibility hA'' (univNormFamily A'')
            (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom
            ≫ LL ≫ lir.hom
              ≫ (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
                  (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).inv)
          ≫ tateProfiniteMap A' A i (n + 1)
        = (flexibility hA'' (univNormFamily A'')
            (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom
            ≫ (LL ≫ lir.hom
              ≫ (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
                  (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).inv
              ≫ tateProfiniteMap A' A i (n + 1)) := by simp only [Category.assoc]
      _ = (flexibility hA'' (univNormFamily A'')
            (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom ≫ 0 :=
        congrArg (fun m => (flexibility hA'' (univNormFamily A'')
          (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom ≫ m) Mkey
      _ = 0 := comp_zero

end CFT.ClassFormations
