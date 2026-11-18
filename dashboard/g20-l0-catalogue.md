# §G21 — The L0 `respectTransparency` lever-candidate catalogue

**Status: LOCAL-ONLY investigation deliverable — a DRAFT PR for review, not a merge request.**
No code changes, no debt movement: this PR is the *map*. Per-candidate reshape PRs (each moving
the debt count + dashboard + ledger) follow only for build-certified lever-wins that are greenlit.

Authored on `debt/g20-build-certifiable` evidence (PR #58, held for the Lean v4.36.0 bump on both
CFT_clean and local-cft). Supersedes the ad-hoc candidate notes in `g20-triage-pilot.md` and
`g20-upstream-carrier-reducibility-proposal.md` by unifying them into one classified enumeration.

> **UPDATE — `#45589` LANDED (v4.36.0-rc2 bump, §G33, 2026-11-06).** The catalogue's single
> highest-leverage carrier, **`Rep.quotientToInvariantsFunctor`** (15 sole-blocker rows, row below marked
> **LEVER-WIN**), plus the `groupCohomology` family (`groupCohomology`, `.functor`, `.shortComplexH0`) and
> `moduleCatLeftHomologyData`, are now tagged **upstream `@[implicit_reducible]`** by Edison's merged
> Mathlib PR #45589. On the bump to mathlib `6d23dfb543`, Lean **rejects** the now-redundant local
> `attribute [local implicit_reducible] <carrier> in` seals and they were **removed, build green** — so
> these carriers need **neither a flag nor a local seal**. Net: **29 local seal carrier-instances retired,
> 23 seal lines (83→60)**, `respectTransparency` unchanged at 493, 0 sorries. The rows below are kept for
> the historical map; treat the quotientToInvariantsFunctor / groupCohomology-family rows as **absorbed
> upstream**. See TechDebt §G33 and `upstream-suggestions.md` §0a.

> **UPDATE — §G34: first post-#45589 vein harvested (v4.36, 2026-11-07).** #45589 dropping its carriers out
> of the `needs` sets **exposed previously-mixed rows as pure Tate-functor signatures**. The dominant
> 3-carrier seal `[HomologicalComplex.homologyFunctor, tateCohomologyFunctor, tateComplexFunctor]` (+ one
> 2-carrier `[groupCohomology.cochainsFunctor, tateComplexFunctor]`) retired **12 flags, all LEVER-WIN**
> (V2 red / V1 green), across `Tate` (×3), `TateResCorBridge` (×4), `TateCohomologyZeroCoind` (×2),
> `TateCorGroupIso` (×2), `Deflation` (×1); full build 10654 jobs green. `respectTransparency` **493 → 481**,
> strict total 856 → 844. **1 NOT-CLEAN-SEAL** (`tateCoindStd_barShapiro_opcyclesSeam`@TateResCorBridge:592 —
> attr accepted but seal insufficient, build overrules the `.implicit` oracle) and **2 DEAD** (Compat L345/L440
> `.types`, V2 green = not load-bearing) left as counted debt. See TechDebt §G34, `upstream-suggestions.md`
> §0b (the HELD #45589-followup ask).

> **UPDATE — §G35: second post-#45589 increment (v4.36, 2026-11-07).** A carrier-frequency re-scan surfaced
> two more single-carrier veins: `attribute [local implicit_reducible] Rep.barResolution in` retired 2 flags
> in `HomologyBarResolutionBridge` (`groupHomologyIso_barResolution_inv`@85, `H0Iso_hom_eq_groupHomologyIso`@201),
> and `attribute [local implicit_reducible] Representation.tprod in` retired 1 in `Cup/ResCupCompat`
> (`tateCup_res_bottomBridge`@245 — distinct from the §3b `botFwdCoeff_cochainCup` NOT-CLEAN-SEAL row). All
> **3 LEVER-WIN** (V2 red / V1 green, no over-solve); full build 10654 jobs green. `respectTransparency`
> **481 → 478**, strict total 844 → 841. Both carriers already in `upstream-suggestions.md` §0 (plain upstream
> `def`s, no upstream change needed). See TechDebt §G35.

> **UPDATE — §C28 / idx-65: seal carrier-minimization (v4.36, 2026-11-18).** A PR #58 reviewer ask (idx-65)
> to re-audit every `attribute [local implicit_reducible] … in` seal for its *minimal* carrier set. A per-seal
> build-bisection (whole-dead → remove-one-rebuild → joint-confirm; `lake env lean` single-file recompile is a
> complete file-local oracle) over all **99 seals / 255 carriers** retired **82 carriers across 11 files: 7 whole
> seals deleted, 19 trimmed, 73 fully load-bearing kept** (0 mutual-redundancy fallback). Seal carrier-instances
> **255 → 173**, seal lines **99 → 92**. One induced `unusedSimpArgs` warning (a trimmed carrier changed simp
> keying in `stepCLhsComm`) fixed genuinely by dropping the dead simp arg. Authoritative full-census rebuild:
> 10674 jobs green, 0 errors, **exactly the 7 documented residuals, zero new**. `respectTransparency` **unchanged**
> (this is the carrier layer, not the `set_option` layer). See TechDebt §C28.
>
> **UPDATE — §G36: frontier-mining sweep, third increment (v4.36, 2026-11-07) — the big one.** A tight
> V2-FIRST mining loop (probe → certify → expand sealable set → re-scan) retired **29 flags** across 10 modules:
> `Tate` ×9, `Nakayama/Duality` ×4, `CochainDescent` ×3, and ×2 each in `HomologyBarResolutionBridge`,
> `TateCohomologyZeroCoind`, `AcyclicResolution`, `InflationRestriction`, `TateCorGroupIso`, `TateResCorBridge`,
> ×1 `HomologyRestrictionShapiroDesc`. Full build **10654 jobs green, 0 sorries**. `respectTransparency`
> **478 → 449**, strict total 841 → 812 (−29, mechanically recounted). **Key finding:** the sealable landscape
> is far broader than §G34/§G35 believed — **structure projections seal in combination** (`ConnectData.{X,d}`,
> `ConcreteCategory.hom`, `SnakeInput.{L₁',L₂'}`, `π₃`, `ShortExact.δ`), and a **maximal-seal probe proved the
> deep `Representation.IntertwiningMap.comp` vein (a 20-row carrier) IS sealable**. DEAD rows (`ResCupCompat:927`
> et al.) correctly restored. The genuine remaining boundary: 37 residual-≥4 rows on the tensor/quotient/`DFunLike`
> core (proof-brittle). See TechDebt §G36.

> **UPDATE — §G37: frontier-mining tail (v4.36, 2026-11-07).** Completing the scan's SEALABLE set with the
> historical §G20–§G33 carriers exposed **2 more clean rows** — `stepCLhsComm`@HomologyRestrictionShapiroDesc:2312
> (the `comp` suffix had masked `HomologicalComplex.comp`) and `res_eq_top_comp`@InflationRestriction:84 (last
> clean residual-3 row; new carriers **`MonoidHom.mk'`, `Subgroup.inclusion`, `Representation.IntertwiningMap.id`**
> certified). Both LEVER-WIN (V2 red / V1 green). Full build **10654 jobs green, 0 sorries**. `respectTransparency`
> **449 → 447**, strict 812 → 810. **Frontier now exhausted for clean wins**: remaining residual-1/2/3 rows are all
> known-DEAD easy-removals or the one over-solve row (`TateResCorBridge:304`), left as counted debt; every other
> live row is residual ≥ 4 on the tensor/quotient/`DFunLike` core. Cumulative since §G20: **+46**. See TechDebt §G37.

> **UPDATE — §G38: the "hard boundary" falls (v4.36, 2026-11-07) — 10 more flags sealed, build-certified
> (447 → 437).** §G37's "frontier exhausted / residual-≥4 is genuinely blocked" was an **untested assumption,
> and the build falsified it.** Running V2-FIRST *maximal seals* (the full `needs` list named together) against
> the residual-≥4 rows retired **10 flags** across 5 modules: `HomologyRestrictionShapiroDesc` ×5
> (`barPi_f0_single`@2247, `indChangeOfGroup_chainNaturality`@942, `indIso_chainNaturality`@983,
> `barPi_f0_tensorStep`@2196, `barPi_f0_muStep`@2227), `TateResCorBridge` ×2 (`tateRes_iso_bridge`@755,
> `tateCoindStd_barShapiro_opcyclesSeam_component`@524), and ×1 each in `TateCohomologyZeroCoind`
> (`standardHomEval_transported_zero_eq_shEval1Underlying`@522), `CochainDescent`
> (`iCycles_comp_tateComplexIsoLinearYoneda_hom_f_zero`@235), `TateCorGroupIso`
> (`tateComplexCoindHomIso_relabel_compat`@638). All LEVER-WIN (V2 red / V1 green, no over-solve). Full build
> **10654 jobs green, 0 sorries**. `respectTransparency` **447 → 437**, strict 810 → 800 (−10, generate.py recount).
> **MAJOR boundary correction:** the tensor/quotient/`DFunLike` core §G36/§G37 called "genuinely blocked"
> **SEALS** — build-certified carriers now include **`TensorProduct.mk`, `LinearMap.mk₂'`/`mk₂'ₛₗ`/`mk₂`,
> `Finsupp.lsingle`/`singleAddHom`, `DFunLike.coe`, `Quiver.Hom`, `Inhabited.default`, `HMul.hMul`**. The real
> residual blocker is not *which carrier* but a row whose maximal seal still leaves `unsolved goals`
> (`tateCoindStd_transport_hom_f_zero_single`@TateResCorBridge:204 — restored, counted debt) or a DEAD row
> (`CochainDescent:910` — restored, counted debt). Cumulative since §G20: **+56**. See TechDebt §G38,
> `upstream-suggestions.md` §0/§1, [[freewin-build-is-arbiter]], [[implicit-reducible-lever-reach]].

---

## 0. The one-line answer — the vein is NOT dry; it is carrier-clustered

The prior screening called the L0 lever "nearly exhausted." **A full-population measurement disproves
that.** There are **407 flag-guarded, load-bearing, default-ok `respectTransparency` lever-candidate
declarations** (428 declared-seam rows across the 245 RT-flagged modules; 407 carry a removable flag).
They are not independent — they **cluster around a small set of recurring upstream carriers**, so the
real work is to build-certify ~15–20 *carriers*, not 407 individual sites.

The prior "nearly dry" verdict was wrong for one concrete reason: it mis-classified the single
highest-leverage carrier — **`Rep.quotientToInvariantsFunctor`** (15 sole-blocker rows, 58 rows total)
— as an un-taggable *structure projection*. Build-certification this cycle shows it **IS tag-sealable**
(V2 red / V1 green / `--assume` clears with no relocation) — and so are **seven** more upstream-`def`
carriers tested this cycle: `CharacterModule`, `FiniteGrp.of`, `CategoryTheory.ihom`, `Rep.ihom`,
`groupCohomology`, `groupCohomology.shortComplexH0` (all LEVER-WIN), with only `groupCohomology.functor`
(proof over-solves) and one `linearYoneda` row (DEAD) falling out. **The honest boundary is plain `def`
vs structure-projection — not ours-vs-upstream.** Upstream *named defs* (functors, internal-homs,
character modules, group constructors) seal; only genuine structure projections / category-laws /
proof-brittle seals / `DEFAULT-FAIL` seams don't.

Deletion of any CFT-local flag remains hiding and out of scope (standing §G19 finding). This catalogue
enumerates the candidates **by carrier**, gives each carrier a build-certified verdict, and ranks the
sealable carriers by leverage for the follow-up reshape PRs.

---

## 1. The population (measured)

Two population counts, reconciled:

**Flags in source** (`dashboard/SUMMARY.md`, generated, on the #58 tree):

| `respectTransparency` | flags |
|---|---:|
| strict total (in source) | **543** |
| — justified / not removable (upstream-mirrored) | **16** |
| — removable-in-principle | **527** |

**`.implicit` stored-term screen** (`seamcheck.py --repo /tmp/g20scratch`, min-mode, all 245 RT-flagged
modules — `/tmp/g21-population.json`):

| seamcheck population | decls |
|---|---:|
| Prop decls checked | 3793 |
| OK at `.implicit` (no seam) | 1818 |
| FAIL (has an `.implicit` seam) | 1968 |
| — **declared & default-ok** (lever-*candidate* rows) | **428** |
| &nbsp;&nbsp; — of which **flag-guarded** (true removable-flag candidates) | **407** |
| &nbsp;&nbsp; — declared seam but no adjacent flag (not a flag-removal target) | 21 |
| — hidden (seamcheck blind-spot) | 1540 |
| &nbsp;&nbsp; — `hidden_needs_ours` | 171 |
| &nbsp;&nbsp; — `hidden_needs_upstream_only` | 1369 |

A **lever-candidate row** = `declared:true` (seamcheck can see the seam) **and** `default:true` (the
obstruction lives in the reducible→default band, so a reducibility lever *can* reach it). 407 of the
428 are guarded by a removable `respectTransparency` flag (nearest-flag-above-with-no-decl-between);
the 21 others are decls whose seam seamcheck attributes but which carry no adjacent flag.

Context: `respectTransparency false` is **not a CFT smell** — it is a Mathlib-grade idiom. Mathlib
master carries **4184** such flags across **1469** files (the `backward.*` compatibility options from
lean4#12179). A flag reverts the Lean-4.35 default so `isDefEq` ignores ambient transparency while
comparing carrier-typed arguments buried in bundled structures. "Removable-in-principle" is the
*starting* classification, not a to-do list.

### The 16 justified (upstream-mirrored) — NOT candidates
All 16 live in `TateCohomology/Tate.lean` (the §G18 ConnectData module); each guards a Tate-cohomology
homology-iso naturality lemma whose identical carrier Mathlib itself guards with the identical flag.
`dashboard/annotations.json` records `removable:false, cause:"upstream-mirrored"`. Counted-but-justified.

---

## 2. The classification framework

Each candidate is classified on measured dimensions, then into one verdict.
Tooling (all LOCAL-ONLY, never in `ci.yml`, never `git add`ed): `seamcheck.py` (the `.implicit`
stored-term oracle), `g20_rt_triage.py`, `scan_flag_seams.py`, and the §G21 harness
(`g21_makevariant.py` line-targeted variant maker + `g21_certify.sh` V2/V1 driver).

- **floor** — `DEFAULT-FAIL` (default transparency *also* can't close the defeq ⇒ no reducibility lever
  can help) vs **default-ok** (obstruction in the reducible→default band ⇒ a lever *can* reach it).
- **locus** — where the `needs` set lives: `ours` (`CFT.*`), `upstream` (Mathlib), `convention`, `unknown`.
- **carrier kind** — the refinement this catalogue adds: is the blocker a plain `def`/`abbrev`
  (`attribute [local implicit_reducible]` **accepts** it) or a structure projection / category-law
  (Lean **rejects** the attribute, or there is no carrier to tag)?

### The verdicts
- **LEVER-WIN** — load-bearing (V2 red) **and** the sole/all blockers are taggable plain `def`s whose
  seal builds green (V1 green). The only honest reduction class. Build-certified by §3's gate.
- **DEAD** — V2 green: removing the flag with no seal still builds ⇒ the flag is not load-bearing (an
  "easy removal"). **Left in place** (operator decision): a free −1 for zero structural insight, and
  the §G19 over-count trap. `declared&default` is *necessary, not sufficient* — one certified example,
  `linearYoneda@TateNegModel:706`, is a declared&default row that is DEAD. V2 is what separates the two.
- **NOT-CLEAN-SEAL** — V2 red, attribute accepted, but the seal makes a downstream tactic over-/under-solve
  (e.g. `groupCohomology.functor@Compat:598` → `637:7: No goals to be solved`). Retirable only with
  per-decl proof surgery, not a pure one-line seal. Keep as debt unless the proof edit is greenlit.
- **UPSTREAM-BLOCKED** — V2 red but a blocker is a structure projection / bundled field (Lean refuses
  the attribute) or a category-law/`Eq.refl` defeq (no carrier). Keep as counted debt.
- **INTRINSIC-FLOOR** — `DEFAULT-FAIL`. No reducibility lever applies. Keep as counted debt.

---

## 3. The decisive finding — the boundary is `def` vs structure-projection

> **The `implicit_reducible` lever reaches upstream *named defs* broadly — not just our thin wrappers.
> It fails only on genuine structure projections, category-laws, proof-brittle seals, and `DEFAULT-FAIL`
> seams.** This overturns the prior "sealable ⇔ our-thin-wrapper-sole-blocker" thesis.

**Build-certified SEALABLE carriers (V2 red / V1 green, this cycle + prior):**

| carrier | kind | verdict | evidence |
|---|---|---|---|
| `Rep.quotientToInvariantsFunctor` | upstream functor `def` | **LEVER-WIN** | crux: V0 g / V2 red (seam mismatch) / V1 g 3463 jobs / `--assume` 1→0 no reloc / poscontrol red |
| `CharacterModule` | upstream `def` | **LEVER-WIN** | V2 red / V1 g 3877 jobs (DeflationForwardMorphismNTNat:193) |
| `FiniteGrp.of` | upstream `def` | **LEVER-WIN** | **landed §G25** (2 sole sealed on #58); V2 red / V1 g 3894 jobs (CofinalLayerHomTNPos:491) + 3887 jobs (LayerHomTNPosPerU:469) |
| `CategoryTheory.ihom` | upstream internal-hom `def` | **LEVER-WIN** | V2 red / V1 g 4606 jobs (TateLESDeltaRungOneSquare:149) |
| `Rep.ihom` | upstream `def` | **LEVER-WIN** | §G20 Cycle-6 `hApp_nsmul` + **landed §G30** `ihom_apply_eq_self_of_apply_eq_one` CofinalLayerHomTNNonposResidualPrimalMatch:402 (V2 red / V1 g 3971j) |
| `groupCohomology` | upstream `def` | **LEVER-WIN** | **landed §G26** (2 single-carrier sole sealed on #58); V2 red / V1 g 2490 jobs (ShapiroGlue:452 + :432) |
| `groupCohomology.shortComplexH0` | upstream `def` | **LEVER-WIN** | V2 red / V1 g 3620 jobs (Inflation:173) |
| `isoOfQuasiIsoAt`, `HomotopyEquiv.ofIso` | upstream `def`s (co-carriers) | **LEVER-WIN** | **landed §G28** as part of a 3-carrier seal with `groupCohomology` (ShapiroGlue:374, V2 red / V1 g 2490 jobs) |
| `HomologicalComplex.homologyMapIso` | upstream `def` (co-carrier) | **LEVER-WIN** | **landed §G28** as part of a 3-carrier seal with `groupCohomology`+`Rep.barResolution` (TateResCorBridge:129, V2 red / V1 g 2573 jobs) |
| `Representation.trivial` | upstream `def` | **LEVER-WIN** | **landed §G29** — sole `indTraceCoinv_mk_indVMk` (HomologyMackeyCoinvariantsBaseChar:223, V2 red / V1 g 3281j) + 3-carrier in≤3 `stepCRhsComm` |
| `Representation.tprod` | upstream `def` | **LEVER-WIN** (in≤3) | **landed §G29** — 2 in≤3 rows `[LinearMap.ofClass, Representation.tprod]` (DeflationCupProjectionNegOne:331 + NegSucc:471, V2 red / V1 g 3860j); sole row NOT-CLEAN-SEAL (below) |
| `LinearMap.ofClass` | upstream `def` (co-carrier) | **LEVER-WIN** | **landed §G29** as co-carrier in the two `Representation.tprod` in≤3 seals; **+§G31** co-carrier in the 3-carrier `barChangeOfGroupComp_comm`@ShapiroGlue:581 seal (V2 red / V1 g 2490j) |
| `CategoryTheory.Functor.mapProjectiveResolution` | upstream `def` (co-carrier) | **LEVER-WIN** | **landed §G29** as co-carrier in the 3-carrier `stepCRhsComm` seal (HomologyRestrictionShapiroDesc:2407, V2 red / V1 g 2513j); **+§G31** co-carrier in 5 `[mapProjectiveResolution, Rep.barResolution(, LinearMap.ofClass)]` rows (Desc:716/2032, ShapiroStdBarReshape:98, ShapiroStdChangeOfGroup:87, ShapiroGlue:581) |
| `CategoryTheory.linearYoneda` | upstream `def`@`Linear/Yoneda.lean:38` | **LEVER-WIN** (pair) | **landed §G32** — **first sealable carrier beyond the original 16**; 5 pure `[linearYoneda, ChainComplex.linearYonedaObj]` `.types` rows, V2 red / V1 g 3020–3527j (CompatDeltaBothPosDiscStage2{NegFactor,NegFactorNegOne,Pass,PassNegOne}, TateExplicit:1269); committed-bytes cert g 3530j. One *other* row `@TateNegModel:706` is DEAD (§3). |
| `ChainComplex.linearYonedaObj` | upstream `def`@`Abelian/Ext.lean:56` (co-carrier) | **LEVER-WIN** | **landed §G32** — paired with `linearYoneda` in all 5 seals |
| 7-carrier bundle | our thin wrappers | **LEVER-WIN** | §G candidate #2 CompleteStandardComplexContractible (V2 red / V1 g) |
| ladderMapF1/F3/F4, `residualNonposHomLayerCompatMor` | our `def`s | **LEVER-WIN** | `@[implicit_reducible]`-on-def, landed §G4+ |

**Build-certified NON-sealable (kept as debt):**

| carrier / site | why | verdict |
|---|---|---|
| `groupCohomology.functor@Compat:598` | attr accepted, proof over-solves (`No goals`) | NOT-CLEAN-SEAL |
| `botFwdCoeff_cochainCup@CompatDeflLayerBothProfinite:349` (`Representation.tprod` sole) | attr accepted, seal makes `rw`@386 close the goal → trailing `rfl`@387 over-solves (`No goals`) | NOT-CLEAN-SEAL (§G29; greenlight candidate — seal + drop redundant `rfl`) |
| `standardCochain` → `(HomologicalComplex.op …).X` | bundled-structure projection; V1 red both forms | UPSTREAM-BLOCKED |
| `linearYoneda@TateNegModel:706` | V2 green — flag not load-bearing | DEAD (easy-removal) |
| ResCupCompat `profiniteCup_compat_res` &c. | `comp_id`/`Eq.refl` category-law; `--assume` still FAIL | UPSTREAM-BLOCKED |
| `ladderMapF2` (GeneralBijectivityNonposPrimaryRows) | flags are on a *different* def and DEAD | DEAD |
| `profiniteLayerCup_evalPairing_swapped_eq_nakayamaPairing@FiniteLayerCupTNAgreementPos:196` (`CategoryTheory.ihom` carrier) | V2 green 4313j — flag not load-bearing, even though `CategoryTheory.ihom` *is* a sealable carrier (row-dependent, cf. §G19) | DEAD (easy-removal, §G31) |
| `tateCup_delta_both_eval_step_shiftUp@Duality:3458` (`CategoryTheory.ihom` carrier, `.types` flag) | V2 green 3009j — flag not load-bearing (row-dependent) | DEAD (easy-removal, §G31) |

**The genuinely-unreachable set:** structure projections (`.X`/`.d`/`.hom`/`.op` fields, e.g.
`HomologicalComplex.op`, `Functor.mapHomologicalComplex`, `MonoidalClosed.pre`, `ConcreteCategory.hom`,
`Quiver.Hom`, `CategoryStruct.id/comp`); category-law / reflexivity defeqs; and `DEFAULT-FAIL` seams.
Lean rejects `attribute [local implicit_reducible]` on structure projections outright.

**The V2-FIRST build-certification gate** (every claimed win passes all four, on the frozen-safe
`/tmp/g20scratch` symlink-mirror, operator-run — never on the frozen substrate):
1. **V0** flag present → GREEN (baseline).
2. **V2 FIRST** — flag removed, NO seal → **MUST go RED** (red = load-bearing; **GREEN ⇒ DEAD**, not a
   lever case — do V2 before wasting a seal).
3. **V1** — flag removed + seal the sole blocker → GREEN = honest seal; RED = not sealable → debt.
4. **Harness positive control** — inject `theorem _ : False := by trivial`, rebuild, confirm RED
   (proves the toolchain re-elaborates; a surprising green is not a cache hit). Then
   `seamcheck --assume <carrier>` must clear the site with **no relocation** (no new FAIL rows).

`implicit-reducible-honest-seam` is the binding rule: a sealed proof that builds green with the flag
removed **is** an honest retirement — `seamcheck`'s `declared:false` is a blind spot, not hiding — and
the BUILD is the arbiter, corroborated by `--assume`.

---

## 4. Already-landed lever-wins (the proven positives)

Decl-scoped `attribute [local implicit_reducible] … in` seals already in the tree: `Shapiro.lean`
(`groupCohomology`, `Rep.barResolution`, `groupCohomology.functor`), `ShapiroGlue.lean` /
`CorestrictionBar.lean` (`Rep.barResolution`), `ChainComplexConnectHomotopy.lean` /
`ShapiroGlueHomology.lean` (`HomologicalComplex.single`), `ModuleCat.lean`, `HomRepPrimeToPTorsion.lean`
(`Rep.ihom`). Plus `@[implicit_reducible]`-on-our-def wins (ladderMapF1/F3/F4,
`residualNonposHomLayerCompatMor`, the ClassFormations thin-wrapper cluster).

Genuine flag *retirements* banked by the §G debt track (each build-certified; TechDebt §G4–G20):

| pass | retirements | carrier class | `respectTransparency` |
|---|---|---|---|
| §G4 | 3 seams + 1 dead | `[local implicit_reducible]` generalizes | 573→569 |
| §G5/G7/G8/G9 | 1+1+5+1 | scattered DEAD + simp-tail | 569→559 |
| §G18 | 13 seals + 2 dead | ConnectData upstream-mirrored carriers | 559→544 |
| §G20 Cycle-6 | 1 seal | `Rep.ihom` (first non-ConnectData upstream-`def` seal) | 544→543 |

---

## 5. The carrier-leverage table — the spine of the follow-up

Candidates ranked by **sole1** = # of `needs=1` rows the carrier *alone* unlocks (pure one-tag win);
**in≤3** = rows with ≤3 blockers containing it (bundle-unlock); **total** = all candidate rows
containing it. `verdict` is build-certified where marked ✅; `projected` is a needs-structure inference
pending a spot-cert.

| carrier | sole1 | in≤3 | total | verdict |
|---|---:|---:|---:|---|
| `Rep.quotientToInvariantsFunctor` | 15 | 22 | 58 | ✅ **LEVER-WIN** (crux certified) |
| `CharacterModule` | 5 | 7 | 11 | ✅ **LEVER-WIN** |
| `CategoryTheory.ihom` | 5 | 5 | 41 | ✅ **LEVER-WIN** |
| `groupCohomology.functor` | 4 | 8 | 16 | ✅ **NOT-CLEAN-SEAL** (proof over-solves) |
| `Rep.ihom` | 2 | 2 | 41 | ✅ **LEVER-WIN** (**landed §G30** — `ihom_apply_eq_self_of_apply_eq_one` CofinalLayerHomTNNonposResidualPrimalMatch:402, V2 red / V1 g 3971j; §G20 Cycle-6 `hApp_nsmul` already landed) |
| `FiniteGrp.of` | 2 | 2 | 8 | ✅ **LEVER-WIN** (landed §G25, both sole; 3894/3887 jobs) |
| `groupCohomology.shortComplexH0` | 2 | 2 | 16 | ✅ **LEVER-WIN** (Inflation:173, 3620 jobs) |
| `CategoryTheory.linearYoneda` | 2 | 10 | 52 | ✅ **LEVER-WIN** + row-dependent (**landed §G32** — 5 pure `[linearYoneda, ChainComplex.linearYonedaObj]` `.types` rows sealed, V2 red / V1 g 3020–3527j; one *other* row `@TateNegModel:706` is DEAD, see §3) |
| `ChainComplex.linearYonedaObj` | 0 | 5 | ~10 | ✅ **LEVER-WIN** co-carrier (**landed §G32** — paired with `linearYoneda` in all 5 §G32 seals; plain `def`@`Mathlib/CategoryTheory/Abelian/Ext.lean:56`) |
| `groupCohomology` | 2 | 8 | 61 | ✅ **LEVER-WIN** (landed §G26 2 single-carrier sole; +§G27/§G28 4 multi-carrier in≤3 rows sealed, 4-of-6 of the in≤3 family; only **2 remain** counted debt — extra carriers `groupCohomology.functor`/`tateComplexFunctor`) |
| `HomologicalComplex.shortComplexFunctor` | 1 | 3 | 60 | projected UPSTREAM-BLOCKED (bundled functor field) |
| `Representation.tprod` | 1 | 3 | 50 | ✅ **LEVER-WIN** (2 in≤3 sealed §G29, `[LinearMap.ofClass, Representation.tprod]`; **sole** row `botFwdCoeff_cochainCup` NOT-CLEAN-SEAL, over-solve) |
| `Representation.trivial` | 1 | 2 | 30 | ✅ **LEVER-WIN** (landed §G29 — sole `indTraceCoinv_mk_indVMk` + 1 in≤3 `stepCRhsComm`) |
| `groupHomology.functor` | 1 | 5 | 14 | projected NOT-CLEAN-SEAL (mirror of groupCohomology.functor) |
| `HomologicalComplex.single` | 1 | 3 | 14 | ✅ LEVER-WIN (already landed, §4; +§G31 sole row `groupHomologyIso_completeStandardRestricted_standardResolution_eq_homologyMap`@HomologyRestrictionShapiroStandardBridge:106, V2 red / V1 g 2528j) |
| `Rep.barResolution` | 1 | 15 | 37 | ✅ LEVER-WIN (already landed §4; +§G27, 2 multi-carrier rows jointly with `groupCohomology`; +§G31 sole row `cochainsMap_unit_comp_shPhi`@ShapiroUnitBridge:113 + co-carrier in 5 multi-carrier §G31 rows) |

Reading: the top three certified carriers (`quotientToInvariantsFunctor` + `CharacterModule` +
`ihom`) alone account for **25 sole-blocker rows / 110 total candidate rows**. That is the bulk of the
one-tag leverage, and all three are build-certified sealable.

---

## 6. The enumeration (needs-structure of the 428 candidate rows)

**needs-size histogram** (how many distinct blockers each candidate's seam has):

| needs | rows | cumulative |
|---:|---:|---:|
| 1 | 49 | 49 |
| 2 | 40 | 89 |
| 3 | 37 | 126 |
| 4–10 | … | … |
| long tail → 295 | … | 428 |

126 candidates have ≤3 blockers (the tractable one-/two-/three-tag band); 49 are pure single-carrier
unlocks. The long tail (needs up to 295) are deeply-bundled seams — projected UPSTREAM-BLOCKED / INTRINSIC.

**top carriers across all candidate `needs` sets** (frequency): `HomologicalComplex.homologyFunctor`
133, `tateComplexFunctor` 112, `tateCohomologyFunctor` 105, `Rep.quotientToInvariantsFunctor` 63 (*),
`Rep.ihom` 41, `CategoryTheory.ihom` 41, … (the high-frequency heads are bundled homology/Tate
functors that appear in the large-`needs` tail; the *sealable* leverage is in the sole-blocker column
of §5, not raw frequency).

**per-module candidate density (top):** Compat 15, InflationRestriction, StandardResolution, the
ClassFormations Cofinal/Deflation/Inflation cluster — multi-flag modules concentrate the candidates.

---

## 7. Recommendation

- **The vein is open, not dry.** Open **per-carrier reshape PRs** for the build-certified LEVER-WIN
  carriers, ranked by §5 leverage — lead with `Rep.quotientToInvariantsFunctor` (15 sole + 58 total),
  then `CharacterModule`, `CategoryTheory.ihom`. Each PR seals one carrier across its candidate family,
  moves the `respectTransparency` count + `dashboard` + this ledger, and stacks on #58 (held to v4.36.0).
- **Leave the DEAD easy-removals** (operator decision) — counted, not swept.
- **Keep NOT-CLEAN-SEAL / UPSTREAM-BLOCKED / INTRINSIC-FLOOR as counted debt.** `groupCohomology.functor`
  needs proof surgery (greenlight-gated); structure-projection and category-law seams have no local lever.
- **The upstream reducibility ask stays HELD** for explicit go (must lead with an in-tree Mathlib
  beneficiary or a maintainer will deflect it).
- **Do not re-litigate deletion.** §G14–§G19 settled it: for the CFT-local family, removing a flag is hiding.

---

## 8. Reproducibility & caveats

- Screening harness: `/tmp/g20scratch` (frozen-safe symlink-mirror of `/tmp/reshape-proof` @ `fe0e77a1b`
  = #58 merge-base; leaf sources symlink into the frozen substrate, `.lake/build` oleans scratch-local).
  Materialize-then-edit a single leaf, build `CFT.<Module>`, restore the symlink + rebuild V0 olean.
- The population screen ran `seamcheck.py --repo /tmp/g20scratch` against warm oleans (read-only on
  source; writes only the tool-managed `.lake/seamcache`). The frozen substrate is the pre-#58 baseline;
  #58's commits touched only decls already classified here, so the broad RT population reads identically.
- `declared&default` is **necessary, not sufficient** for a lever-win: V2 (flag removed, no seal) is the
  arbiter of load-bearingness; `linearYoneda@706` is a certified declared&default DEAD. Every carrier
  verdict marked ✅ is V2-red + V1-green build-certified; rows marked `projected` are needs-structure
  inferences pending a spot-cert and are labelled as such.
- All line numbers are provisional — re-pin against the exact target tree before any edit.
- Deletion of a CFT-local `respectTransparency` flag is hiding; a terminal-`rfl` tactic reshape is also
  hiding (the reverted §G20 Cycle-5). Only V1-green + V2-red + `--assume`-no-relocation certifies a win.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
