# Suggested upstream (Mathlib) changes — the L0 `respectTransparency` debt that has no *local* lever

**Status: LOCAL tracking document, not yet filed upstream.** A running list of Mathlib changes that
would let CFT_clean retire `respectTransparency` flags (and related defeq debt) which the local
`implicit_reducible` seal **cannot** reach. Maintained alongside `dashboard/g20-l0-catalogue.md` (the
§G21 L0 lever-candidate catalogue) on the held `debt/g20-build-certifiable` branch (PR #58).

**Filing policy (catalogue §7, binding).** Do **not** open a Mathlib PR from this list on spec. Each
entry must first acquire an **in-tree Mathlib beneficiary** (a Mathlib decl, not just a CFT one, that
the change improves) — a reducibility/API ask with only a downstream-project beneficiary gets deflected
by maintainers. Entries here are *candidates for design*, ranked by how much CFT L0 debt they would
unblock. Edison greenlights before anything leaves the repo.

---

## 0. What does NOT belong here — sealed locally, no upstream change needed

The §G21 breakthrough ([[implicit-reducible-lever-reach]]) is that `attribute [local implicit_reducible]
<carrier> in` on an **upstream named `def`/`abbrev`** is accepted by Lean and seals the flag, build-
certified — **no Mathlib change required**. So the following are **not** upstream asks (filing them would
be wrong); they are handled by the per-carrier reshape PRs on #58:

`Rep.quotientToInvariantsFunctor` (landed, §G21), `CharacterModule` (landed, §G22), `CategoryTheory.ihom`
(landed, §G23 — 3 sealed, 2 of the catalogue "sole" rows were DEAD easy-removals; **§G31** certified 2 *more*
`CategoryTheory.ihom`-carrier rows **DEAD** — `profiniteLayerCup_evalPairing_swapped_eq_nakayamaPairing`@FiniteLayerCupTNAgreementPos:196
and `tateCup_delta_both_eval_step_shiftUp`@Duality:3458 — V2 green, flag not load-bearing, **no upstream change
needed**, left as counted debt per *no-easy-removals*; row-dependent even though the carrier is sealable, cf. §G19),
`groupCohomology.shortComplexH0` (landed, §G24 — 2 sealed, both sole rows LEVER-WIN),
`FiniteGrp.of` (landed, §G25 — 2 sealed, both sole rows LEVER-WIN, plain bundled-category constructor),
`groupCohomology` (landed §G26 single-carrier + §G27/§G28 multi-carrier — 2 single-carrier sole rows + 4 of its 6
multi-carrier in≤3 bundle rows sealed, all LEVER-WIN; **only 2 remain** counted debt, the `groupCohomology.functor`
/ `tateComplexFunctor`-touching ones), `isoOfQuasiIsoAt`, `HomotopyEquiv.ofIso`, `HomologicalComplex.homologyMapIso`
(landed §G28 as co-carriers in 3-carrier seals — all plain `def`s, sealable, no upstream change needed),
`Representation.trivial` (landed §G29 — sole row + 3-carrier in≤3), `Representation.tprod` (landed §G29 — 2
`[LinearMap.ofClass, Representation.tprod]` in≤3 rows; its *sole* row is NOT-CLEAN-SEAL, see §3; **+§G35** the
single-carrier sole row `tateCup_res_bottomBridge`@ResCupCompat:245 — a *different* row, LEVER-WIN, V2 red / V1 green),
`LinearMap.ofClass`
and `CategoryTheory.Functor.mapProjectiveResolution` (landed §G29 as co-carriers — plain `def`s, no upstream change needed;
**both +§G31** co-carriers in 5/1 more multi-carrier Shapiro-descent rows),
`Rep.ihom` (landed §G20 Cycle 6 + §G30 — `ihom_apply_eq_self_of_apply_eq_one` sole row), `HomologicalComplex.single`
(landed §4 + **§G31** sole `groupHomologyIso_completeStandardRestricted_standardResolution_eq_homologyMap`),
`Rep.barResolution` (landed §4 + §G27 multi-carrier + **§G31** sole `cochainsMap_unit_comp_shPhi` + 5 multi-carrier
+ **§G35** 2 single-carrier sole rows `groupHomologyIso_barResolution_inv`@HomologyBarResolutionBridge:85 and
`H0Iso_hom_eq_groupHomologyIso`@:201, both LEVER-WIN),
and — **§G32, the first sealable carrier found beyond the original 16** — the pair **`CategoryTheory.linearYoneda`**
(`Mathlib/CategoryTheory/Linear/Yoneda.lean:38`) **`+ ChainComplex.linearYonedaObj`** (`Mathlib/CategoryTheory/Abelian/Ext.lean:56`),
both plain upstream `def`s: 5 pure-pair `.types` rows sealed (CompatDeltaBothPosDiscStage2{NegFactor,NegFactorNegOne,Pass,PassNegOne},
TateExplicit), V2 red / V1 g / committed-bytes cert g 3530j. (For these `.types` seals seamcheck `--assume` corroboration is
partial — 2/4 cleared, the rest an `.implicit`-oracle blind spot — so the **committed-bytes build is the sole arbiter**, cf. [[implicit-reducible-honest-seam]].)
And — **§G34, the first post-#45589 vein under v4.36** — the Tate-functor family **`HomologicalComplex.homologyFunctor`
`+ tateCohomologyFunctor + tateComplexFunctor`** (all plain upstream `def`s): 12 flags sealed across 5 modules
(11 pure-dominant 3-carrier rows + 1 `[groupCohomology.cochainsFunctor, tateComplexFunctor]` 2-carrier row),
all LEVER-WIN, full build 10654 jobs green. No Mathlib change needed to seal locally; the #45589-analogue
upstream tag is the *optional* convenience in §0b above. (`#45589` dropping its carriers out of the `needs`
sets is what EXPOSED these rows as pure Tate-functor signatures.)
And — **§G36, the frontier-mining third increment (v4.36, 2026-11-07) — 29 flags sealed across 10 modules**,
build-certified (10654 jobs green, 0 sorries, `respectTransparency` 478 → 449). This increment **broadened the
sealable landscape dramatically** and certified (all locally, **no upstream change needed**): the CFT-local
functors `groupCohomology.cochainsFunctor` / `groupCohomology.infNatTrans` / `tateComplexConnectData` /
`Rep.coinvariantsMk` / `Rep.mkIso`; the bifunctor/graded defs `HomologicalComplex₂.ofGradedObject` /
`CategoryTheory.Functor.mapBifunctorHomologicalComplex{,Obj}` / `CategoryTheory.GradedObject.mapBifunctor`;
and the upstream defs `LinearMap.range` / `Set.range` / `Submodule.copy` / `Representation.{norm,linHom}` /
`Equiv.inv` / `Function.Involutive.toPerm` / `LinearMap.{compLeft,intertwiningMap_of_isIntertwiningMap}` /
`Representation.IntertwiningMap.comp`.
**MAJOR correction to the boundary claim.** §G36 build-certified that **structure projections DO seal — in
combination with their companion defs**: `CochainComplex.ConnectData.{X,d}`, `CategoryTheory.ConcreteCategory.hom`,
`CategoryTheory.ShortComplex.SnakeInput.{L₁',L₂'}`, `CategoryTheory.ShortComplex.π₃`,
`CategoryTheory.ShortComplex.ShortExact.δ`, `HomologicalComplex.HomologySequence.snakeInput`, `Submodule.subtype`
all seal when named alongside the row's other carriers. So the old boundary "plain `def` vs structure-projection"
is **superseded**: the real boundary is **per-row proof-brittleness** (a seam that over-unfolds and breaks `rw`)
and **DEAD-ness** — both arbitrated by the committed-bytes build, not by a static def/projection distinction. The
genuinely-blocked carriers (§1 below) narrow to the **tensor-product / quotient / coercion core** (`Quotient.mk`,
`AddCon.lift`, `DFunLike.coe`, `TensorProduct.mk`, `LinearMap.mk₂'`), whose reducibility over-unfolds elaboration.
See TechDebt §G36, [[implicit-reducible-lever-reach]].

And — **§G37, the frontier-mining tail (v4.36, 2026-11-07) — 2 more flags sealed, build-certified (449 → 447)**,
all locally (**no upstream change needed**): `stepCLhsComm`@HomologyRestrictionShapiroDesc:2312 and
`res_eq_top_comp`@InflationRestriction:84. The latter certified three further upstream carriers as sealable —
**`MonoidHom.mk'`** (a bundled-structure *constructor*, not just a projection), **`Subgroup.inclusion`**, and
**`Representation.IntertwiningMap.id`** — reinforcing the §G36 correction that the def/projection distinction is
superseded (constructors seal too). **The clean-win frontier is now exhausted**: all remaining live rows are either
known-DEAD easy-removals (kept as counted debt per *no-easy-removals*), the one NOT-CLEAN-SEAL over-solve row
(`TateResCorBridge:304`, §3 below), or residual ≥ 4 on the tensor/quotient/`DFunLike` core (§1). Further local wins
need high-cost per-row maximal-seal probes against that core. See TechDebt §G37, [[implicit-reducible-lever-reach]].

And — **§G38, the "hard boundary" falls (v4.36, 2026-11-07) — 10 more flags sealed, build-certified (447 → 437)**,
all locally (**no upstream change needed**). The high-cost maximal-seal probes §G37 called for were run against the
residual-≥4 rows, and **the build falsified the "genuinely blocked" claim.** 10 flags retired across 5 modules
(`HomologyRestrictionShapiroDesc` ×5, `TateResCorBridge` ×2, `TateCohomologyZeroCoind`/`CochainDescent`/`TateCorGroupIso`
×1), all LEVER-WIN (V2 red / V1 green, no over-solve), full build 10654 jobs green, 0 sorries.
**MAJOR correction — §1's "genuinely-unreachable" core SEALS.** The tensor-product / quotient / coercion carriers §G36
narrowed §1 to (`Quotient.mk`, `AddCon.lift`, `DFunLike.coe`, `TensorProduct.mk`, `LinearMap.mk₂'`) are now
build-certified sealable: **`TensorProduct.mk`, `LinearMap.mk₂'`/`mk₂'ₛₗ`/`mk₂`, `Finsupp.lsingle`/`singleAddHom`,
`DFunLike.coe`** all seal when named in the row's full `needs` set (so do the projections `Quiver.Hom`,
`Inhabited.default`, `HMul.hMul`). The "over-unfolds elaboration" story was an untested assumption; the committed-bytes
build — the sole arbiter — accepts them. §1 below is accordingly **superseded**: the genuine residual blocker is no longer
*which carrier* but a row whose maximal seal still leaves `unsolved goals`
(`tateCoindStd_transport_hom_f_zero_single`@TateResCorBridge:204, restored, counted debt) or a DEAD row
(`CochainDescent:910`, restored, counted debt). **No upstream ask arises from §G38** — every win was a pure local seal.
See TechDebt §G38, [[freewin-build-is-arbiter]], [[implicit-reducible-lever-reach]].

And — **§G39, the v4.36.0-master bump (2026-11-16) — `respectTransparency` debt-NEUTRAL (437 → 437)**,
build-certified green (10674 jobs, 0 sorries). The `#44011`/`#45277` homology `implicit_reducible` work (the exact
§G34–§G38 lever, now upstream) did **not** dissolve any CFT flag; it only forced carrier-set edits to ~43 existing
seals (dropping now-redundant upstream-`[implicit_reducible]` carriers — no flag added/removed), a DecidableEq-API
migration (upstream dropped `[DecidableEq G]` from the `groupHomology` API), and 3 bump-dissolution tactic removals
(erw 172 → 170, the sole debt delta; strict 800 → 798). The 307 v4.36.0 deprecation warnings
(`Module.End.mul_apply`/`one_apply` → `mul_apply_eq_comp`/`one_apply_eq_self`, propositionally identical) were cleared
across 83 files per Edison's elective call. **No upstream ask arises from §G39.** Catalogued for a later pass: 99
`unusedDecidableInType` warnings on CFT lemmas still declaring a now-unused `[DecidableEq G]` (held for an Edison call).
See TechDebt §G39, [[master-bump-deferred-deprecations]], [[implicit-reducible-lever-reach]].

### 0a. `#45589` **LANDED** — a carrier family went from *local seal* to *no seal needed* (v4.36.0-rc2 bump, §G33, 2026-11-06)

Edison's own Mathlib PR **#45589** (merged; in master as of pin `6d23dfb543`) **upstreams the
`implicit_reducible` lever** for a whole carrier family — it tags `Rep.quotientToInvariantsFunctor`, the
`groupCohomology` family (`groupCohomology`, `groupCohomology.functor`, `groupCohomology.shortComplexH0`),
and ShortComplex/HomologicalComplex cycles/homology (`moduleCatLeftHomologyData`) as upstream
`@[implicit_reducible]`. The consequence on the v4.36.0-rc2 bump: once a carrier is upstream-reducible,
**Lean REFUSES the redundant `attribute [local implicit_reducible] <carrier> in`**, so the local seals
these carriers carried (landed §G21/§G24/§G26–§G28 above) are **removed — and the build stays green**, i.e.
they need neither a flag *nor* a local seal any more. The bump retired **29 such local seal
carrier-instances** (`quotientToInvariantsFunctor` ×15, `groupCohomology` ×9, `shortComplexH0` ×2,
`moduleCatLeftHomologyData` ×2, `functor` ×1), net **23 seal lines (83→60)**, with `respectTransparency`
**unchanged at 493** and 0 sorries. Non-#45589 co-carriers that shared a multi-carrier `… in` line
(`Rep.barResolution`, `cochainsFunctor`, `isoOfQuasiIsoAt`, `HomotopyEquiv.ofIso`,
`HomologicalComplex.homologyMapIso`) are preserved on re-added seal lines as **honest counted debt**. This
is the lever Edison prototyped locally paying back the debt it was built on — build-certified, not hiding.
See TechDebt §G33, [[implicit-reducible-lever-reach]], [[implicit-reducible-honest-seam]].

### 0b. Tate-functor family — the natural `#45589` follow-up (sealed LOCALLY §G34; candidate upstream tag, **HELD for greenlight**)

**§G34 (2026-11-07) build-certified** that the Tate-cohomology functor family is locally sealable exactly as
#45589's family was: `attribute [local implicit_reducible] HomologicalComplex.homologyFunctor
tateCohomologyFunctor tateComplexFunctor in` retired **12** `respectTransparency` flags across 5 modules
(`Tate`, `TateResCorBridge`, `TateCohomologyZeroCoind`, `TateCorGroupIso`, `Deflation`), all LEVER-WIN (V2
red / V1 green, full build 10654 jobs); plus a 2-carrier `[groupCohomology.cochainsFunctor,
tateComplexFunctor]` seal. All plain upstream `def`s — **no Mathlib change is required to seal them locally**
(they belong in §0, below). The *candidate upstream ask* is the #45589 analogue: tag
**`tateComplexFunctor`**, **`tateCohomologyFunctor`**, **`TateCohomology.isoGroupCohomology`** (all in
Mathlib `RepresentationTheory/Homological/TateCohomology/Basic.lean`) as upstream `@[implicit_reducible]`, so
these 12 local seals are absorbed upstream (seal → no-seal, exactly the §G33 payoff).

- **In-tree Mathlib beneficiary (to pin before filing).** Mathlib's own Tate-cohomology API — any naturality /
  functoriality lemma about `tateComplexFunctor` / `tateCohomologyFunctor` (the §G34 wins are all Tate
  res/cor/δ naturality squares; Mathlib will want the identical squares as its Tate theory grows). This is the
  same beneficiary shape #45589 used for the `groupCohomology` family.
- **`HomologicalComplex.homologyFunctor` — hold separately.** It is a general, high-frequency carrier (133
  catalogue §6 sites) — tagging it `@[implicit_reducible]` upstream has broad unification reach and needs its
  own spot-design + Mathlib beneficiary; **do not bundle it** into the Tate-family ask.
- **Status: HELD for Edison's greenlight** before anything leaves the repo (filing policy §7). Sealed locally
  and build-certified now; the upstream tag is a *convenience* (debt absorbed upstream), not a correctness need.
  See TechDebt §G34, [[implicit-reducible-lever-reach]].

---

## 1. Structure projections / bundled-structure fields — `attribute [local implicit_reducible]` is REJECTED

> **⚠️ LARGELY SUPERSEDED (§G36 + §G38, 2026-11-07).** The premise of this section — "Lean refuses the
> `implicit_reducible` attribute on a structure projection, so there is no local seal" — is **false in
> combination**. §G36/§G38 build-certified that projections and the tensor/quotient/coercion core **DO seal**
> when named alongside the row's companion carriers in a *maximal* `attribute [local implicit_reducible] … in`:
> `Quiver.Hom`, `ConcreteCategory.hom`, `DFunLike.coe`, `Inhabited.default`, `HMul.hMul`, `CochainData.{X,d}`,
> `SnakeInput.{L₁',L₂'}`, `π₃`, `ShortExact.δ`, plus `TensorProduct.mk` / `LinearMap.mk₂'`/`mk₂'ₛₗ`/`mk₂` /
> `Finsupp.lsingle` are all now LANDED local seals, no upstream change needed. What remains genuinely blocked
> is **per-row proof-brittleness** (maximal seal still leaves `unsolved goals`) and **DEAD-ness**, arbitrated
> by the committed-bytes build — NOT a static "which carrier" distinction. The rows below are retained only as
> the historical attempt-log; do **not** file them upstream without re-testing a maximal seal first. See §0's
> §G36/§G38 notes, [[freewin-build-is-arbiter]].

These are the genuinely-unreachable carriers (build-certified §G21 §3): Lean refuses the local
`implicit_reducible` attribute on a structure projection, so there is no local seal. The `.implicit`
defeq blocker is a projection field (`.X` / `.d` / `.hom` / `.op`), and the `respectTransparency` flag
is load-bearing (V2 red) — it stays as counted debt until an upstream change makes the projection
reduce at reducible/implicit transparency, or provides a reducible bridge lemma.

| carrier (Mathlib) | kind | CFT blocker example | candidate upstream change | Mathlib beneficiary |
|---|---|---|---|---|
| `HomologicalComplex.op` (+ `.X`, `.d`) | opposite-complex structure + projections | `standardCochain` → `(HomologicalComplex.op …).X` (V1 red both forms) | reducible `@[simp]` unfolding lemma for `(op K).X n` / `(op K).d` to `K.X _` / `K.d _` usable by `rfl` at reducible transparency, or a `@[reducible]` def alias | any opposite-category homology proof (broad) |
| `Functor.mapHomologicalComplex` | bundled functor on complexes | Tate/complex naturality squares | reducible accessor lemma for `(F.mapHomologicalComplex _).obj`/`.map` components | `Functor.mapHomologicalComplex` API users |
| `MonoidalClosed.pre` | bundled internal-hom precomposition | `ihom`/internal-hom naturality seams | reducible component lemma for `MonoidalClosed.pre` | monoidal-closed category users |
| `ConcreteCategory.hom` | forgetful-coercion projection | module/rep concrete-category defeqs | reducible `ConcreteCategory.hom` coercion lemma | all `ConcreteCategory` reasoning |
| `Quiver.Hom` | hom-type projection | hom-type defeq under bundled wrappers | (hard — core quiver field) likely needs a reducible wrapper, not a field change | category-theory core |
| `CategoryStruct.id` / `CategoryStruct.comp` | id/comp projections | identity/composition defeqs in long diagram chases | reducible unfolding usable at reducible transparency, or stronger `simp` normal form | category-theory core |

**Caveat (do not over-promise):** making a structure projection literally `@[reducible]` is unusual and
can destabilize unification elsewhere; the realistic ask is usually a **reducible bridge/unfolding lemma**
the proof can `rw`/`rfl` through at reducible transparency, not a reducibility change to the field itself.
Each entry needs a spot-design before filing. Site counts are per the catalogue §6 needs-frequency tail
(`HomologicalComplex.homologyFunctor` 133, `tateComplexFunctor` 112, `tateCohomologyFunctor` 105 are the
high-frequency bundled heads that recur across these projection seams) — **to be pinned per carrier**
before any upstream ask.

---

## 2. Category-law / reflexivity defeqs — no carrier to tag

V2 red (load-bearing) but the `.implicit` blocker is a `comp_id` / `id_comp` / `Eq.refl`-headed
category law, not a named carrier — `seamcheck --assume <anything>` still FAILs, and there is nothing to
seal. Example cluster: `ResCupCompat` `profiniteCup_compat_res` &c. (§G20 RT-triage pilot: LEVER-REFUTED
0/3; real block = reflexivity defeq). **Candidate upstream change:** stronger `@[simp]`/defeq normal
form for the relevant category laws so the goal closes at reducible transparency without the flag — but
this is diffuse and low-yield; likely stays counted debt. Pin the exact laws before proposing anything.

**`CategoryTheory.eqToHom` / `Eq.mpr`-poisoned rows (§G32 frontier residue).** The §G32 re-screen found 2 row-clusters
that carry the `[linearYoneda, linearYonedaObj]` sealable pair *plus* `eqToHom`/`Eq.mpr`: the 6-row
`[eqToHom, linearYoneda, linearYonedaObj, Eq.mpr]` and the 5-row `[eqToHom, Eq.mpr]`. `CategoryTheory.eqToHom`
(transport-along-equality morphism) and `Eq.mpr` (the propositional-equality eliminator) are not plain `def`s one can
usefully tag — the real blocker is the same reflexivity/transport defeq as the `ResCupCompat` cluster above. These stay
counted debt; the realistic ask is a stronger reducible normal form for `eqToHom` composites. Pin the exact sites before
any upstream proposal.

---

## 3. NOT-CLEAN-SEAL (attr accepted, proof over-solves) — per-decl surgery, greenlight-gated

### 3a. `groupCohomology.functor`

V2 red, and `attribute [local implicit_reducible] groupCohomology.functor in` **is accepted**, but the
seal makes a downstream tactic over-solve (`groupCohomology.functor@Compat:598` → `637:7: No goals to be
solved`). Retirable locally only with per-decl proof surgery (greenlight-gated), **not** a pure one-line
seal. Carrier leverage (catalogue §5): 4 sole / 8 in≤3 / 16 total; mirror `groupHomology.functor`
projected the same (1 sole / 14 total). **Candidate upstream change:** an API shape for
`groupCohomology.functor` / `groupHomology.functor` whose stored term is defeq-clean at reducible
transparency (so the flag is unneeded without the over-solve). Needs a Mathlib beneficiary + design;
until then, per-decl proof surgery is the only local route and is held.

### 3b. `botFwdCoeff_cochainCup` (`Representation.tprod` sole row, §G29)

`CompatDeflLayerBothProfinite::botFwdCoeff_cochainCup` (decl@349, flag@345 `.types`). V2 red (load-bearing),
`attribute [local implicit_reducible] Representation.tprod in` **is accepted**, but with the flag removed +
seal the preceding `rw [DiagonalApprox.botRelabel]`@386 now fully closes the goal, so the **trailing `rfl`@387
over-solves** (`387:2: No goals to be solved`). Unlike §3a this is a *redundant terminal `rfl`*: the honest
retirement is `seal + drop the now-dead rfl` (the seal — not the `rfl` — is the lever, so this is **not** the
reverted §G20-Cycle-5 "add-a-rfl-to-hide" pattern). A 2-line edit, not a pure 1-line seal ⇒ **greenlight-gated
per-decl surgery**; kept as counted debt until Edison greenlights. No upstream change needed if greenlit.

---

## 4. `DEFAULT-FAIL` seams — no transparency lever at all

Where default transparency *also* cannot close the defeq (`seamcheck` DEFAULT-FAIL), no reducibility
lever — local or upstream — helps; these need a genuinely different stored term. Not an upstream-
reducibility ask. Recorded here only so they are not mistaken for projection cases. (Reducibility
levers `implicit_reducible`/`local irreducible` cannot clear a DEFAULT-FAIL, see
[[intrinsic-seam-keep-flag-in-source]].)

**Pinned sites (§G30, `CofinalLayerHomTNNonposResidualPrimalMatch.lean`).** Of this module's four
`respectTransparency` flags, one (`ihom_apply_eq_self_of_apply_eq_one` flag@391) was the `Rep.ihom` sole
LEVER-WIN landed §G30; the other three stay as **counted debt**, each for a *build-certified* reason — and
the §G30 investigation corrected two population-screen labels (the `default` field is a prediction, the
**build is the arbiter**, [[freewin-build-is-arbiter]]):

| decl | flag@ | build verdict | disposition |
|---|---:|---|---|
| `cofinalNonposHomSideLayerResidualPrimalMatch` | 1015 | **DEAD** (V2 flag-removed builds GREEN 3971j — not load-bearing) | left as counted debt per the operator *no-easy-removals* rule; population mislabelled it DEFAULT-FAIL, caught by V2-FIRST (the §G19 over-count trap) |
| `cofinalNonposHomSideLayerResidualPrimalMatchPRE` | 641 | **V2 RED + V1 RED** (§G30c — load-bearing; `Rep.ihom` seal leaves `unsolved goals` @730) | counted debt — load-bearing but not single-carrier `Rep.ihom`-sealable (population DEFAULT-FAIL, ~95-carrier seam) |
| `cofinalNonposHomSideLayerResidualPrimalMatchPOST` | 819 | **V2 RED + V1 RED** (§G30c — load-bearing; `Rep.ihom` seal leaves `unsolved goals` + type-mismatch @879/955) | counted debt — load-bearing but not single-carrier `Rep.ihom`-sealable (population DEFAULT-FAIL, ~75-carrier seam) |

**§G40 re-run (post-v4.36.0, 3 formerly-unscanned modules) — no new upstream ask.** The re-run's 6 clean
seals (`HomologicalComplex.iCycles`, `Submodule.subtype`, `CategoryTheory.NatTrans.mapHomologicalComplex`,
`HomologicalComplex.stupidTruncXIso`/`restrictionXIso`) all retire **locally** via
`attribute [local implicit_reducible] … in` — none needs an upstream reducibility change (TechDebt §G40). The
**11 NOT-CLEAN** rows in those modules are *not* upstream-reducibility candidates either: the
`Eq.mpr`/`eqToHom`/`eqToIso` motive-cast glue (`stupidTruncXIso_hom_d`, `outerTruncStepTotalSES_δ_…`) is kernel
cast machinery, not a plain def anyone should tag; the `tateNegIsoHomology_{hom,inv}_mkQ` seams rest on
**CFT-local** carriers (`tateComplexFunctor`, `tateCohomologyFunctor`, `TateCohomology.isoGroupHomology`) plus
`Function.Injective`; and the 5 `CompleteResolutionTateBridge` seams are large multi-carrier
(`linearYoneda` + Finsupp/MonoidAlgebra/ConnectData storms). They stay as counted debt, clearable only by
greenlit proof-surgery — recorded here so they are not re-filed as reducibility asks.

---

## §5. Review-round upstream asks (PR #58 review, 2026-11-17) — NOT respectTransparency

> A **separate category** from §§0–4 above (which catalogue the L0 respectTransparency debt that has no
> local lever). These three surfaced while answering Edison's PR #58 review comments: each is an honest
> load-bearing workaround that a Mathlib change would retire. Same filing bar as the rest of this file —
> find the in-tree beneficiary and get Edison's go before filing anything upstream.

| # | Mathlib gap | Where it bites (CFT) | Suggested upstream change |
|---|---|---|---|
| 5.1 | `HasFiniteBiproducts` is **not** a synthesizable instance for an arbitrary `Abelian` category at the universe/defeq shape we hit — Mathlib has the fact (`HasFiniteBiproducts.of_hasFiniteProducts`) but no registered instance, so a local `attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts` is required. | `ContinuousCohomologyBiproductZero.lean` (Pattern H, comment 4599497666) — build-proved non-synthesizable (removing it fails synthesis). | Register a **low-priority global instance** `HasFiniteBiproducts` for `Abelian` (or `HasFiniteProducts`) categories so downstream need not re-derive it locally. |
| 5.2 | `Module ℤ` **diamond** on `↥(Representation.invariants ρ)` for `ρ : Rep ℤ G`. Root cause (diagnosed idx-64): `Rep ℤ G` bundles its own `hV2 : Module k V` field (Mathlib **PR #44219**, priority 1100) that is only **propositionally**, not **definitionally**, equal to `AddCommGroup.toIntModule` at `k = ℤ`. So `Submodule.module _` (the restricted action the code wants, matching `normSubmodule`) and the default `AddCommGroup.toIntModule` (via `hV2`) are two non-defeq `Module ℤ` paths, forcing an explicit `letI` to pin the intended one. | `FiniteLayerCompact.lean` (idx-64, comment 4599458532 at `:697`). Local consolidation applied: new section-scoped `instModuleInvariantsCoeffMFiniteLayer` (`:637`) pins `Submodule.module _` once per layer, retiring **6 proof-body `letI`** (35→29). Residual `letI` are genuine: statement-signature pins (signatures can't be changed) + the distinct `finiteLayerCycles.module` carrier. | **Two concrete asks.** (a) Construct `Rep`'s `hV2 : Module k V` field so that at `k = ℤ` its `zsmul` is **defeq-inherited from `AddCommGroup V`** (i.e. `hV2 = AddCommGroup.toIntModule` definitionally), killing the diamond at the source. (b) Add a **priority-1100 instance in `Mathlib/RepresentationTheory/Invariants.lean`** supplying `Module k ↥(Representation.invariants ρ)` via `Submodule.module`, so the restricted action is the canonically-synthesized one and no `letI` is needed downstream. |
| 5.3 | `moduleCatCyclesIso_inv_iCycles_apply` does not `rw`-key against goals that mix `ConcreteCategory.hom` and `ModuleCat.Hom.hom` spellings, forcing a goal-shaped `have` as the only bridge. | `Deflation.lean:6828` (Pattern E, comment 4599619007) — `have` KEPT (rw-keying a genuine lemma, not defeq abuse) + explained. | Add a **ModuleCat-normalised `@[simp]`** form of `moduleCatCyclesIso_inv_iCycles_apply` (stated in the `ModuleCat.Hom.hom` spelling) so the direct `rw`/`simp` closes without the `have`. |

*(The 4th candidate raised in the review sweep — `GroupHomologyIsoComparison:64` vestigial `DecidableEq` —
is the §C25 UDIT residual and is **deliberately NOT filed**: it is CFT-local with no in-tree Mathlib
beneficiary, per TechDebt §C25/§5418. Recorded here so it is not re-triaged.)*

---

## Provenance & next steps

- Source: `dashboard/g20-l0-catalogue.md` §3 (build-certified NON-sealable set) + the §G20 RT-triage
  pilot (`dashboard/g20-triage-pilot.md`) + the per-site surgery #1 finding (upstream `Rep.ihom` — now
  moot, sealed locally §G20 Cycle 6).
- **Next:** as each per-carrier reshape PR lands (CharacterModule → ihom → …), any carrier that turns
  out NON-sealable (projection / category-law / proof-brittle) gets appended here with its pinned site
  count and a concrete candidate change. Before filing ANY entry upstream, find the in-tree Mathlib
  beneficiary and get Edison's go.

<!-- links: [[implicit-reducible-lever-reach]] [[l0-actual-removal-landscape]] [[intrinsic-seam-keep-flag-in-source]] [[verify-debt-reduction-before-claiming]] -->
