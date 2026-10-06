# Slab 17 report — 100 modules (levels 44–49)

Task `port-slab-17-finalize` (worktree_000498, base `5ac3dd54d`), 2026-10-06. Numbers come from the commands in §8; `.lake/` is
gitignored, so this report is the durable record. **One Lean change**: `@[implicit_reducible]` on the iso-composite wrapper
`CFT.Duality.apexNatIso` (§4), which removes a hidden `ours` seam the gate could not see. **Status: complete.** Session 1
found one missing verdict (§3: `CFT.FiniteReciprocity.invTop`) and blocked on its owner `port-debt-finitereciprocity-invtop-1`;
that task landed (`invTop` re-built on `ZMod.ringEquivCongr` with an rfl `_apply` lemma; verdicts `invTop.json`,
`tnZeroDual.json`), and session 2 (worktree_000520, tip `83bb1228a`, 2026-10-06) re-measured the changed slab modules and
re-ran the ledger scan: **it passes** (§3, §3a). Session-2 numbers supersede session 1's where §3a says so; the rest of the
report is session 1's measurement.

All **100 listed modules are present**. **PR base.** `main` is at `6478a2c0f`, and `git merge-base main HEAD` = `25bb240db` (the
slab-16 finalize tip): the slab-16 PR has merged, so the `port/cft` → `main` window is exactly `25bb240db..HEAD`. In it: **73 slab
modules are new**, `ProfiniteCup.ResCupCompat` is modified (its last licensed sorry filled, `port-debt-profinitecup-rescupcompat-fill-1`),
and **26 slab modules are already on `main`** (landed in slab 14's window by `port-classformations-l44-1..l47-1` and
`port-profinitecup-l44-1..l48-1`, measured in report-14). The window also carries **27 extras**: 2 later-slab modules that landed
early (`ClassFormations.TateLESExactA'Unbounded`, `port-classformations-l50-3`; `ProfiniteCup.CompatEvalDeltaDivisibleSeamLC`,
`port-profinitecup-l50-1`) and 25 debt-touched pre-existing files (§F40 batches 15–20, the two slab follow-ups). `git diff --stat
25bb240db HEAD -- CFT/`: 101 files, +30385/−678. Every check was run against `port/cft` and `25bb240db`.

## 1. Verdict

| check | command | result |
|---|---|---|
| full build | `lake build` (`.lake/worker-build.log`; after the tag `.lake/worker-build2.log`) | `Build completed successfully (4867 jobs)`, no warning |
| gate | `bash scripts/port-gate.sh` (`.lake/gate.log`; after the tag `.lake/gate3.log`) | `GATE PASS (no changed Lean files)`, then `GATE PASS` with `TopologicalPairing` changed (rule 5 OK, rules 2-4 OK); `SORRY GATE PASS: 0 licensed sorries (baseline 0), 0 tracked` |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rules 2–4, slab | `PORT_GATE_BASE=<base> python3 scripts/port_gate_check.py seams .lake/slab-17-seams.json <100 files>` | both bases: `812 theorems in 100 module(s); hidden ours 0; declared ours 11; mode attempt; hb-recheck OK 2; uncaptured ours-blocked OK 22, HB-TIMEOUT 2` → `rules 2-4 OK` |
| rules 2–4, window extras | same over `.lake/pr-extra-seams.json` (27 files, `--upstream superset-ours`) | both bases: `804 theorems in 27 module(s); hidden ours 0; declared ours 2; mode attempt; hb-recheck OK 6; uncaptured ours-blocked OK 7, FAIL 1, HB-TIMEOUT 2` → `rules 2-4 OK`; the FAIL row is inherited (§4, `port-slab-17-followup-1`) |
| rule 1 | `PORT_GATE_BASE=25bb240db python3 scripts/port_gate_check.py global-options <101 window files>` | `rule 1 OK … (5 inherited line(s) in pre-existing files)` |
| statements | `PORT_GATE_BASE=25bb240db python3 scripts/port_gate_check.py sigdiff port-source <75 new>`; `… sigdiff 25bb240db <26 modified>` | `rule 5 OK` in 75 and 26 files; 5 reshaped modules print 8 statements (§2) |
| slab-level ledger check (session 1) | every declared row naming an `ours` constant against `dashboard/definitions/` (`.lake/fin/analyse.py`) | **FAIL**: 1 captured declared row without a verdict file (`zmodToQModZ_invTop_eq` → `invTop`), 3 uncaptured declared rows whose unminimised sets name 5 definitions without one (§3) |
| full build, gate (session 2, tip `83bb1228a`) | `lake build`; `bash scripts/port-gate.sh` | `Build completed successfully (4888 jobs)`; `GATE PASS (no changed Lean files)`, `SORRY GATE PASS: 0 licensed sorries (baseline 0), 0 tracked`; tracked sorries `[]` |
| rules 2–4, re-measured modules (session 2) | `seamcheck.py` on the 10 slab modules changed since `5ac3dd54d` (§3a), then `port_gate_check.py seams` against `port/cft` and `25bb240db` | `rules 2-4 OK` against both bases (§3a); the four FiniteReciprocity/Nakayama modules: `76 theorems in 4 module(s); hidden ours 0; declared ours 0; uncaptured ours-blocked OK 1` |
| slab-level ledger check (session 2) | `.lake/ledger.py` over the re-measured JSONs; ours-blocked probe with an `assume` list for the uncaptured row (§3a) | **PASS**: every captured declared row's `needs_ours` has a verdict file; the remaining uncaptured row's only load-bearing `ours` definition (`nakayamaTateDualIso`) has one |

## 2. What is in the slab

* **100 modules**, 43.5 kloc, by 35 chunk tasks (`port-{classformations,duality,finitereciprocity,profinitecup,tatenakayama}-l44..l49-*`).
  New against `main`: 73 modules, 28.9 kloc (largest: `FiniteReciprocity.Explicit`, `ClassFormations.TateDeltaZeroConcrete`,
  `FiniteReciprocity.Inflation`, `Duality.TopologicalPairing`).
* **Reshaped statements: 8** in 5 modules (sigdiff), each a pure `CONTCOHOM_TOPREP.md` §2 row, checked token by token against
  `port-source`: `(continuousCohomology k ↥(W : Subgroup G) 1).obj X` → `continuousCohomology 1 X` in `CofinalH1ZeroDualHomFormation`
  (2), `DualLayerShortExactLC` (1), `LayerShortExactLC` (2); `(continuousCohomology ℤ G 2).obj X` → `continuousCohomology 2 X` in
  `TopologicalPairing.{apexIso, tateProfinite_two_continuousApex_addEquiv}`; `InvMap.FormationModule.invMap_exists` additionally
  `fixedRepTop A V` → `(TopRep.relInvariantsFunctor k (V : Subgroup G)).obj (discreteModel A)` and `continuousInf A 2 V` →
  `continuousInf (discreteModel A) 2 (V : Subgroup G)`. No declaration dropped; 4 modules added to `reshaped_modules.json` in the window.
* **Retirement map: 6 rows added** — `resFunctor_map_shortExact π hS` → `(Rep.shortExact_res π).2 hS` (§C15; `port-classformations-l49-3`),
  four line-broken whole-application keys `restrictedShortComplex_shortExact\n            (…) ⊤` → `(Rep.shortExact_res (⊤ : Subgroup Gᵢ).subtype).2 (…)`
  (§C15; `port-tatenakayama-l44-1`), `tateCohomologyFunctor (k := k)` → `tateCohomologyFunctor (R := k)` (named-argument rename;
  `port-duality-l47-2`).
* **Ledger.** 182 verdict files name a slab-17 chunk: **135 `tagged`, 45 `api-lemma`, 2 `difficult`** (151 of them landed in this
  window: 116 tagged, 33 api-lemma, 2 difficult; the rest with the 26 modules in slab 14's window). The window's debt tasks and
  follow-ups add 13 more (4 tagged, 8 api-lemma, 1 restructured). The finalize adds 1 (`CFT.Duality.apexNatIso`, tagged, §4). Ledger-wide: 2250 verdicts (1737 tagged, 460 api-lemma, 25
  restructured, 28 difficult, 0 deferred).
* **Window extras** (§5): debt reduction in the 25 modified files against `25bb240db` (comments stripped, `.lake/fin/delta.py`):
  `set_option … in` 89 → 50, `erw` 29 → 15, `implicit_reducible` 99 → 112.
* **Gate/tool commits in the window** (`git log 25bb240db..HEAD -- scripts/ dashboard/tools/ PORT_STANDARD.md`): `69ca7c865`
  (`declares_public` recognises namespace-prefixed declarations for the verbatim-move exemption, + regression test), `999b49254`
  (PORT_STANDARD §4/§6: `shosonoda/pontryagin` data/ sanctioned as a Pontryagin-duality reference), `a3933f7a7` (the `ResCupCompat`
  fill's `--discharge` of the last licensed sorry: the census baseline is now empty).

## 3. Declared rows and their verdicts (rule 3) — session 1's blocking finding (resolved, §3a)

The slab has 97 declared rows. 11 are captured and name `ours` constants (the gate's `declared ours 11`); 10 of them cite complete
verdicts:

| row | definitions (verdict) |
|---|---|
| `HomLayerCoeffReductionInfNat.homLayerCoeffReductionOrdinarySquare` | `homLayerCoeffReductionIso` (difficult), `homFixedRepIsoOfSubgroup` (difficult) |
| `TateDeltaZeroConcrete.layerInfl_naturality`, `TateDeltaZeroConcreteGen.layerInfl_naturalityGen` | `tateProfinite` (api-lemma) |
| `TateDeltaZeroConcreteGen.tateZeroFromInvariantsGen_map_smul` | `invariantsOfInvariantsEquiv` (api-lemma) |
| `FiniteLayerCupTNAgreementNonpos.profiniteLayerCup_evalPairing_eq_nakayamaPairing`, `CompatDeltaFstLCCore.profiniteLayerCup_delta_fst_lc_core` | `tensorCoeff` (api-lemma) |
| `Explicit.deltaIso_hom_eq_tateδ_qSES` | `hTwoZIsoHOneQModZ` (api-lemma) |
| `ResCupCompat.{tateLayerRelabel_fixedInclRes_commute, res_relabel_fixedInclRes_eq_layerRes}` | `tateLayerRelabelIso` (difficult) |
| `ResCupCompat.profiniteCup_compat_res` | `tateLayerRes` (api-lemma) |

**The eleventh fails the check:** `FiniteReciprocity.Inflation.zmodToQModZ_invTop_eq`, captured, `needs_ours` minimised to
`[CFT.FiniteReciprocity.invTop]`, **no file under `dashboard/definitions/`** (nor in `definitions.json`). The gate passes it only
through `cmd_seams`'s fallback that accepts an inline `tried` record in the annotation; that record is a what-if (`--assume invTop`:
still FAIL), and the annotation defers the attempt to `port-debt-finitereciprocity-invtop-1` (open, filed by `port-finitereciprocity-l49-1`
round 3 after the task it first deferred to, `-l48-1-1`, had closed without the verdict). Three **uncaptured** declared rows name the
same family in their unminimised sets: `NakayamaMapNaturality.{naturality_ver_square, tnZeroDual_naturality_res_corDual}` and
`FiniteNakayamaTatePontryaginNat.nakayamaTateDualIso_toAddEquiv_apply` (`invTop`, `tnZeroDual`, `qzInclZ`,
`Foundations.qModAddCircleEquiv`, `qArrowCharacterModuleEquiv` have no verdict). That task already describes the fix (an
`invTop_apply` API lemma, then the three rows' re-probe), so per the "no twin task" rule this finalize **adds it to `depends_on`**,
raises it to `priority: high` and appends the fourth row to its notes, instead of filing `port-slab-17-fix-1` (TechDebt §F44).

The other 35 declared rows naming `ours` constants are uncaptured, all annotated `construction`; apart from the three above they name
only definitions with complete verdicts;
the recurring ones are `Cup.tateCup` (difficult, TechDebt §F37), `tensorCoeff`, `tateProfinite`, `tateProfiniteδ` (api-lemma).
51 declared rows are Mathlib-only (`upstream`/`perf` annotations, or unannotated with empty `needs_ours`, not budgeted).

**The two `difficult` verdicts of the slab** (both structure-built `Rep.mkIso (Representation.Equiv.mk …)`, not wrappers):
`homLayerCoeffReductionIso` (`port-classformations-l49-3`) — the consumer's closing `rfl` on underlying linear maps; `LinearMap.ext`
fails on the `AddCommGroup.toIntModule` vs `.hV2` diamond of the `Rep.res` carrier and `DFunLike.ext` on the ihom carrier, which has
no `DFunLike` instance; `homFixedRepIsoOfSubgroup` (`port-duality-l48-4`, `-l49-3`) — the consumer's statement is itself ill-typed
at `.implicit` (`Rep.ihom` vs `ihom`: `rw [Rep.hom_comp]` reports "not type-correct under the implicit transparency"). Both cite the
pasted errors; both would go with an `@[implicit_reducible]` `Rep.ihom` upstream.

## 3a. Session 2 (2026-10-06, worktree_000520, tip `83bb1228a`): the ledger scan passes

`port-debt-finitereciprocity-invtop-1` landed (session 1 of that task + one review round). Ten slab modules changed after session
1's measurement (`git diff --name-only 5ac3dd54d HEAD -- CFT/`): the four the task touched (`FiniteReciprocity.{Inflation,
NakayamaMap, NakayamaMapNaturality}`, re-check of `ClassFormations.FiniteNakayamaTatePontryaginNat`), `Duality.TopologicalPairing`
(session 1's tag) and five touched by later chunks (`CofinalLayerHomTNPosResidualNTRecon`, `HomLayerReducedInflation` —
`port-classformations-l50-2`; `TateLESStatement` — `-l51-3`; `FiniteReciprocity.NaturalityGroupIso` — `port-finitereciprocity-l51-1..l53-1`;
`TateNakayama.SplittingModuleGroupIso` — `-l51-1`). All ten re-measured (`seamcheck.py --cache none --jobs 8 --timeout 3600 --upstream min
--hb-recheck-units 40000000 --uncaptured-ours-check-units 1000000`; `.lake/slab-17-recheck.json` 4 modules, 13 min wall;
`.lake/slab-17-recheck2.json` 6 modules, 33 min wall, the tail being `apexIso_hom_tateProfiniteι`'s 1161 s in-run check), then
`port_gate_check.py seams` against `port/cft` and `25bb240db`: `76 theorems in 4 module(s); hidden ours 0; declared ours 0;
uncaptured ours-blocked OK 1` and `108 theorems in 6 module(s); hidden ours 0; declared ours 0; uncaptured ours-blocked OK 4,
HB-TIMEOUT 1` (the `apexIso_hom_tateProfiniteι` row, decided clean after the tag by session 1's allow probe, §4) → **`rules 2-4 OK`**
both. The slab's captured declared `ours` rows are now **10**, all citing complete verdicts (§3's table).

The four rows of §3:

| row | session 1 | session 2 |
|---|---|---|
| `Inflation.zmodToQModZ_invTop_eq` | captured, declared, `needs_ours [invTop]`, no verdict | **passes** (`rw [invTop_apply_ringEquivCongr, zmodToQModZ_ringEquivCongr]`); marker gone; `invTop.json` (api-lemma) |
| `NakayamaMapNaturality.tnZeroDual_naturality_res_corDual` | uncaptured, declared | captured, undeclared, `needs_ours []` (Mathlib-only, annotated `…::upstream::…`); `tnZeroDual.json` (api-lemma) |
| `NakayamaMapNaturality.naturality_ver_square` | uncaptured, declared | uncaptured, declared, superset `[invTop, tnZeroDual]` — both verdicts exist |
| `FiniteNakayamaTatePontryaginNat.nakayamaTateDualIso_toAddEquiv_apply` | uncaptured, declared, superset of 11 incl. `invTop`, `qzInclZ`, `qModAddCircleEquiv`, `qArrowCharacterModuleEquiv` | uncaptured, declared; **ours-blocked probe** decides: only `nakayamaTateDualIso` (api-lemma) is load-bearing |

The last row needed a probe the tools do not offer directly. The stored-term allow probe (`seam_allow_probe.py`, 4M) fails with the
row's 198 recorded constants, with `+nakayamaAdjoint`, and even with `ALLCFT` (2951 constants) — a Mathlib constant outside the
recorded set is missing, so leave-one-out is impossible. The ours-blocked probe (`seam_blockours_probe.py`, 4M) FAILs with every
`ours` constant blocked (the `unfold nakayamaTateDualIso` step) and, on a copy whose `render_template` call fills the `assume`
list (`.lake/bo_assume.py`, `ASSUME=…`), is **OK** with the 9 verdicted names allowed, with `{nakayamaTateDualIso, nakayamaAdjoint}`,
and with `nakayamaTateDualIso` alone (14 s each). So `qzInclZ`, `qModAddCircleEquiv`, `qArrowCharacterModuleEquiv` (and `invTop`)
are not load-bearing and need no verdict; the probe is cited in the row's annotation (`dashboard/annotations.json`, the only file
this session changed besides the report, `slab-17.json`, TechDebt and task files). `invtop-1`'s note that these names "only ever"
appeared in row 3's superset was wrong — row 4 carried them too.

## 4. Hidden and uncaptured rows

* **64 uncaptured rows** in the slab. 25 undeclared rows name `ours` constants; seamcheck's in-run ours-blocked check
  (1M units) decided **22 OK** — not seams — and left **2 HB-TIMEOUT**:
  - `TateDeltaZeroConcrete.seamLayerClass_eq_layerTateConnecting` (recorded prefix of 134 constants, no `ours` in it; `DEFAULT-FAIL`
    at whnf; ours-blocked 1325 s out of budget). The chunk (`port-classformations-l47-4`) recorded it as undecided.
  - `TopologicalPairing.apexIso_hom_tateProfiniteι` (prefix names only ForMathlib's `ContRepresentation.relInvariants{,Rho}`;
    1178 s out of budget). The chunk (`port-duality-l45-1`) recorded it as unjudged.
  **`seamLayerClass_eq_layerTateConnecting` is decided: not a seam.** The stored-term `.implicit` allow probe
  (`seam_allow_probe.py`, 4M units) with only the 134 recorded Mathlib constants allowed passes (`WITH-ALLOW(134) OK`, 86 s) and
  minimises to `MIN [LinearMap.toAddMonoidHom, LinearMap.ofClass, Rep.quotientToInvariantsFunctor, Submodule.subtype,
  LinearMap.codRestrict, AddEquiv.symm]` — Mathlib only (upstream; `Rep.quotientToInvariantsFunctor` again).
  **`apexIso_hom_tateProfiniteι` was a hidden `ours` seam, now removed.** The ours-blocked probe at 4M units
  (`seam_blockours_probe.py`, ~48 min) **FAILED**: `ARG congrArg (fun x => x ≫ (forgetTopModuleCat ℤ).map (continuousInf …))
  (Category.id_comp ((NatIso.ofComponents (bridgeU C ·.unop 2) …).inv.app (op U)))` against a goal holding
  `(CFT.Duality.apexNatIso C).hom.app (op U)` — the proof's `simp only [apexNatIso, …]` delta step. `apexNatIso` is
  `NatIso.ofComponents (fun _ => Iso.refl _) _ ≪≫ (finiteLayerBridgeNatIso C 2).symm` (the second factor already tagged): a
  transparent wrapper, so the finalize **tagged it `@[implicit_reducible]`** (verdict `dashboard/definitions/CFT.Duality.apexNatIso.json`,
  `tagged`; full build green). Decided with the stored-term allow probe and the row's 87 recorded Mathlib constants: FAIL at
  that step before the tag, **`WITH-ALLOW(87) OK`** (70.7 s) after it, `MIN [HomologicalComplex.homologyFunctor, Eq.mpr,
  groupCohomology, eqToHom, eqToIso]` — Mathlib only. The in-run ours-blocked check at 1M still times out on it (1171 s in the
  gate run), so the gate keeps listing it as undecided; the allow probe is the decision.
* No hidden captured row names an `ours` constant (`hidden ours 0` against both bases; `seam_report.py`: hidden buckets ours 0,
  upstream 60, convention 215, unknown 27).
* **Extras: one decided hidden `ours` seam, inherited.** `Foundations.Corestriction.corCochain_one_apply`: undeclared, uncaptured,
  `needs_ours [corRep, corArgs]`, **ours-blocked FAIL** — the proof's closing `funext i; fin_cases i; rfl` unfolds `corArgs`'s
  pattern-matching branch. Text-identical to the merge base (the window's `port-debt-foundations-shapiro-1-1` only moved
  `corNorm_apply_coe` into the module), so neither base charges it (TechDebt §F43). Not changed here (the task forbids Lean edits
  unless the slab-level check fails, and the module rebuilds ~4800 jobs): **`port-slab-17-followup-1`** (non-blocking,
  `depends_on: []`) carries the cure (the `corArgs` equation lemma / `Subsingleton.elim i 0`, verdict file).
* Extras HB-TIMEOUT 2: `ContinuousInfResExact.{continuousInf_contShiftUp_δ_eq_deg, continuousInfResShiftStepLeftContDelta_eq}`,
  undecided by the ours-blocked check at 1M (~17 min each) but decided `upstream` by `port-slab-15-followup-1` with the stored-term
  allow probe (`Rep.quotientToInvariantsFunctor`; annotated `…::upstream::…`). Undeclared captured rows of the extras with a
  non-empty `needs_ours` (18, in `CompleteResolutionComparisonExplicit` 6, `Corestriction` 5, `Shapiro` 3, `TateNegModel` 2,
  `Cup.Functorial` 1, `CompleteStandardComplexGroupIso` 1) are unminimised `superset-ours` sets on inherited text, none charged:
  baseline debt for the next debt pass. Extras' declared rows naming `ours` (9): all complete except the inherited uncaptured
  `CompleteStandardHomIntertwiner.…_intertwines_resCoindYoneda_residual`, whose superset names `HomotopyEquiv.op` (declared in a
  `CFT/` module, no verdict) beside two `difficult` ones.

## 5. Per-module measurements

Slab (`.lake/slab-17-seams.json`, `--upstream min`; the 10 rows re-measured in session 2 — §3a — and the totals row come from
`.lake/slab-17-recheck{,2}.json` at tip `83bb1228a`). `where`: `new` = new in this PR, `mod` = on `main` and modified, `main` =
unchanged on `main`. `erw` and `set_option … in` count occurrences outside comments (`.lake/fin/static.py`).

| module | where | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ClassFormations.CleanFiniteTateDuality` | new | 154 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.CofinalH1ZeroDualHomFormation` | new | 129 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatchMid` | new | 218 | 3 | 3 | 3 | 0 | 0 | 0 | 2 | 0 | 1 |
| `ClassFormations.CofinalLayerHomTNPosResidualNTRecon` | new | 435 | 7 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.CofinalLayerNakayamaTatePontryagin` | new | 148 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.DualFreeBiproductIso` | new | 191 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `ClassFormations.DualLayerShortExactLC` | new | 136 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.FiniteHeartADeflationDelta` | new | 247 | 5 | 3 | 2 | 1 | 0 | 0 | 1 | 0 | 1 |
| `ClassFormations.FiniteLayerDegOneTNChar` | new | 179 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.FiniteLayerDegOneTNCharApply` | new | 112 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.FiniteLayerDegOneTNPontryagin` | new | 149 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.FiniteLayerHomTN` | new | 276 | 5 | 3 | 3 | 0 | 0 | 0 | 1 | 0 | 1 |
| `ClassFormations.FiniteNakayamaTateCupIso` | new | 77 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.FiniteNakayamaTatePontryagin` | new | 198 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.FiniteNakayamaTatePontryaginApply` | new | 82 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.FiniteNakayamaTatePontryaginNat` | new | 631 | 13 | 4 | 3 | 1 | 1 | 0 | 0 | 0 | 2 |
| `ClassFormations.FiniteNakayamaTateReciprocity` | new | 161 | 3 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.GenuineHomFixedRepIso` | new | 95 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.HomLayerCoeffReduction` | new | 266 | 2 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 1 |
| `ClassFormations.HomLayerCoeffReductionInfNat` | new | 322 | 6 | 5 | 4 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.HomLayerDegreeOneCoeffTransport` | new | 78 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.HomLayerReducedInflation` | new | 390 | 5 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.HomReductionIso` | new | 98 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.HomStationaryLeg` | new | 489 | 5 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.InvMap` | new | 487 | 11 | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.LayerShortExactLC` | new | 250 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.NegOneNormPreimageASubStep2GImage` | main | 191 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.ReciprocityLayerData` | new | 175 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.ReciprocityLayerProj` | new | 94 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.RelativeNakayamaTatePontryaginFaithful` | new | 81 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.RelativeTNFaithful` | new | 304 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 2 |
| `ClassFormations.RelativeTNFgDualBase` | new | 71 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.RelativeTateNakayama` | new | 124 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.ResidualNakayamaTatePontryagin` | new | 141 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.SeamCompactLayer` | new | 616 | 20 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.SeamCompactTie` | new | 142 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateDeltaZeroConcrete` | new | 2501 | 51 | 35 | 32 | 3 | 2 | 0 | 7 | 0 | 4 |
| `ClassFormations.TateDeltaZeroConcreteGen` | new | 1154 | 25 | 18 | 14 | 4 | 0 | 0 | 0 | 0 | 4 |
| `ClassFormations.TateLESBoundaryContinuity` | main | 112 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESBoundaryPeelZero` | main | 221 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESBoundaryZeroSnakeCoeffCompZero` | main | 282 | 7 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESBoundaryZeroSnakeContinuity` | main | 171 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESBoundaryZeroSnakeExact` | main | 147 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| `ClassFormations.TateLESBoundaryZeroSnakeExactATargetLimit` | main | 471 | 10 | 5 | 5 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ClassFormations.TateLESBoundaryZeroSnakeExactCoeffSquare` | main | 335 | 7 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESBoundaryZeroSnakeExactInput` | main | 369 | 7 | 2 | 1 | 1 | 0 | 0 | 5 | 0 | 1 |
| `ClassFormations.TateLESBoundaryZeroSnakeFactoredLimitContinuity` | main | 410 | 5 | 2 | 2 | 0 | 1 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESBoundaryZeroSnakeTargetIotaVanish` | main | 129 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESConnectingUnbounded` | new | 272 | 7 | 3 | 3 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ClassFormations.TateLESExactA'` | new | 239 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESExactA''ZeroLimit` | new | 130 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESExactA'Zero` | new | 177 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESExactAPos` | new | 96 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESLimitExactInputZeroA''` | main | 246 | 6 | 2 | 2 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ClassFormations.TateLESStatement` | new | 871 | 14 | 0 | 0 | 0 | 0 | 0 | 3 | 0 | 3 |
| `ClassFormations.TateLESThreadSourceClass` | main | 214 | 7 | 2 | 2 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ClassFormations.TateSurjInflationDelta` | new | 172 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.UNSurjectivityColumnFiniteLayerBridgeZero` | main | 111 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.DualPreContinuity` | new | 198 | 3 | 1 | 0 | 1 | 0 | 0 | 1 | 0 | 1 |
| `Duality.EvalCupModuleCompat` | new | 120 | 2 | 2 | 2 | 0 | 1 | 0 | 0 | 0 | 0 |
| `Duality.FiniteLayerC2Compact` | new | 362 | 16 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.FiniteLayerCupNegContinuity` | new | 326 | 4 | 4 | 3 | 1 | 1 | 0 | 0 | 0 | 1 |
| `Duality.FiniteLayerCupNegMap` | new | 546 | 10 | 6 | 5 | 1 | 1 | 0 | 4 | 1 | 1 |
| `Duality.FiniteLayerCupTNAgreement` | new | 221 | 3 | 3 | 2 | 1 | 2 | 0 | 0 | 0 | 2 |
| `Duality.FiniteLayerCupTNAgreementNonpos` | new | 152 | 2 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 3 |
| `Duality.HomRepLayerPPartInflNaturality` | new | 220 | 6 | 3 | 2 | 1 | 0 | 0 | 2 | 0 | 1 |
| `Duality.HomRepLayerPPartIso` | new | 247 | 8 | 5 | 5 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Duality.HomRepLayerPPartIsoDeflationNat` | new | 103 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.HomRepLayerSES` | new | 227 | 6 | 5 | 5 | 0 | 0 | 0 | 4 | 0 | 0 |
| `Duality.HomRepPrimeToPTorsion` | new | 408 | 25 | 9 | 8 | 1 | 0 | 0 | 2 | 0 | 1 |
| `Duality.PrimaryComponent` | new | 110 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.TopologicalPairing` | new | 1739 | 40 | 16 | 15 | 1 | 4 | 0 | 8 | 1 | 1 |
| `FiniteReciprocity.Explicit` | new | 3167 | 67 | 39 | 28 | 11 | 10 | 0 | 14 | 0 | 11 |
| `FiniteReciprocity.Inflation` | new | 1565 | 35 | 20 | 17 | 3 | 1 | 0 | 19 | 0 | 4 |
| `FiniteReciprocity.NakayamaMap` | new | 815 | 21 | 8 | 8 | 0 | 1 | 0 | 10 | 0 | 0 |
| `FiniteReciprocity.NakayamaMapNaturality` | new | 483 | 7 | 5 | 4 | 1 | 1 | 0 | 0 | 0 | 1 |
| `FiniteReciprocity.Naturality` | new | 1097 | 29 | 16 | 13 | 3 | 1 | 0 | 7 | 0 | 3 |
| `FiniteReciprocity.NaturalityGroupIso` | new | 910 | 23 | 10 | 8 | 2 | 1 | 0 | 8 | 2 | 3 |
| `FiniteReciprocity.NaturalityGroupIsoZMod` | new | 136 | 2 | 2 | 2 | 0 | 0 | 0 | 1 | 0 | 0 |
| `FiniteReciprocity.Reciprocity` | new | 135 | 4 | 0 | 0 | 0 | 0 | 0 | 5 | 0 | 0 |
| `ProfiniteCup.Compat` | main | 4983 | 65 | 40 | 16 | 24 | 14 | 0 | 4 | 14 | 24 |
| `ProfiniteCup.CompatDeflLayerBothProfiniteApply` | main | 86 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatDeltaBothPosDisc` | main | 807 | 8 | 7 | 7 | 0 | 3 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatDeltaBothPosDiscSeamZeroPackage` | main | 128 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatDeltaFstLC` | main | 809 | 10 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatDeltaFstLCCore` | main | 370 | 5 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 1 |
| `ProfiniteCup.CompatEvalDeltaDivisiblePosLC` | main | 809 | 9 | 7 | 7 | 0 | 4 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatLayerDeltaBothPosLC` | main | 398 | 4 | 3 | 1 | 2 | 1 | 0 | 0 | 0 | 2 |
| `ProfiniteCup.CompatLayerDeltaBothSeamPosCts` | new | 208 | 1 | 1 | 0 | 1 | 1 | 0 | 0 | 0 | 1 |
| `ProfiniteCup.CompatLayerDeltaBothSeamPosLC` | main | 318 | 2 | 2 | 0 | 2 | 1 | 0 | 0 | 0 | 2 |
| `ProfiniteCup.LayerColumnDeltaProfinitePi` | main | 375 | 7 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 2 |
| `ProfiniteCup.ResCupCompat` | mod | 1432 | 32 | 17 | 4 | 13 | 8 | 0 | 0 | 0 | 19 |
| `ProfiniteCup.SeamCtsEngineInputS` | new | 622 | 19 | 9 | 2 | 7 | 0 | 0 | 4 | 0 | 7 |
| `ProfiniteCup.SeamCtsEngineInputT` | main | 394 | 6 | 4 | 2 | 2 | 0 | 0 | 0 | 0 | 2 |
| `ProfiniteCup.TatePosDeltaReconcile` | main | 246 | 5 | 2 | 0 | 2 | 1 | 0 | 0 | 0 | 2 |
| `TateNakayama.FiniteCoeffFiniteness` | new | 139 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `TateNakayama.ModDFiniteness` | new | 91 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `TateNakayama.SplitDeltaSqGroupIso` | new | 98 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `TateNakayama.SplittingModuleGroupIso` | new | 559 | 19 | 10 | 10 | 0 | 0 | 0 | 9 | 0 | 0 |
| `TateNakayama.TensorSes` | new | 591 | 15 | 5 | 5 | 0 | 2 | 0 | 2 | 0 | 0 |
| **total** | | **43517** | **818** | **404** | **309** | **95** | **63** | **0** | **133** | **19** | **120** |

Seam totals (`seam_report.py`, session 1, before the §3a re-measure — which moves them to 818 theorems, 404 failures, 95 declared,
309 hidden, hidden `ours` still 0): 406 strict failures (50.0 % of 812), declared 97, hidden 309; 8 `:= rfl` API lemmas excluded;
buckets (all failures): ours 11, upstream 89, convention 235, unknown 63; hidden only: ours **0**, upstream 60, convention 215,
unknown 27. Top non-convention upstream constants: `Rep.quotientToInvariantsFunctor` ×36, `CategoryTheory.Iso.toLinearEquiv` ×14,
`Representation.subrepresentation` ×12, `TypeCat.endEquiv` ×8, `tateCohomologyFunctor` ×7.

Window extras (`.lake/pr-extra-seams.json`, `--upstream superset-ours`):

| module | where | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ClassFormations.FlexibilityLayerCompact` | mod | 2042 | 56 | 23 | 23 | 0 | 0 | 0 | 5 | 0 | 0 |
| `ClassFormations.TateLESExactA'Unbounded` | new | 197 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Cup.CochainDescent` | mod | 1223 | 29 | 12 | 5 | 7 | 0 | 0 | 3 | 2 | 8 |
| `Cup.Diagonal` | mod | 1553 | 54 | 32 | 32 | 0 | 2 | 0 | 1 | 0 | 0 |
| `Cup.Functorial` | mod | 986 | 44 | 19 | 19 | 0 | 1 | 0 | 4 | 0 | 0 |
| `Cup.HomComplexConnecting` | mod | 920 | 27 | 21 | 16 | 5 | 2 | 0 | 3 | 0 | 4 |
| `Duality.PresentationHomologyIso` | mod | 593 | 13 | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.PrimeToPTorsion` | mod | 356 | 17 | 5 | 5 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Foundations.CompleteResolutionComparisonExplicit` | mod | 710 | 33 | 12 | 11 | 1 | 0 | 0 | 0 | 3 | 1 |
| `Foundations.CompleteResolutionTateBridgeZero` | mod | 223 | 5 | 2 | 2 | 0 | 0 | 0 | 2 | 0 | 5 |
| `Foundations.CompleteStandardComplexGroupIso` | mod | 381 | 16 | 9 | 8 | 1 | 0 | 0 | 2 | 1 | 1 |
| `Foundations.CompleteStandardHomIntertwiner` | mod | 1080 | 15 | 9 | 7 | 2 | 1 | 0 | 0 | 0 | 3 |
| `Foundations.Corestriction` | mod | 1628 | 48 | 22 | 22 | 0 | 1 | 0 | 4 | 0 | 0 |
| `Foundations.DualHomChainsFreeDuality` | mod | 182 | 9 | 5 | 4 | 1 | 1 | 0 | 0 | 0 | 1 |
| `Foundations.ExtResolutionComparison` | mod | 161 | 5 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Foundations.Shapiro` | mod | 1721 | 49 | 20 | 19 | 1 | 0 | 0 | 9 | 0 | 1 |
| `Foundations.ShapiroStdChangeOfGroup` | mod | 164 | 3 | 3 | 0 | 3 | 0 | 0 | 0 | 2 | 4 |
| `Foundations.TateConnectingReprNegTwo` | mod | 840 | 23 | 10 | 8 | 2 | 0 | 0 | 1 | 2 | 2 |
| `Foundations.TateNegModel` | mod | 1368 | 47 | 18 | 17 | 1 | 2 | 0 | 2 | 0 | 1 |
| `ProfiniteCohomology.ContinuousInfResDimShiftSES` | mod | 2609 | 93 | 44 | 40 | 4 | 1 | 0 | 47 | 0 | 5 |
| `ProfiniteCohomology.ContinuousInfResExact` | mod | 2040 | 46 | 7 | 6 | 1 | 2 | 0 | 4 | 1 | 1 |
| `ProfiniteCohomology.HomologyCoindIsoCoinf` | mod | 262 | 5 | 1 | 0 | 1 | 1 | 0 | 1 | 0 | 3 |
| `ProfiniteCohomology.TateCorestrictionNaturality` | mod | 972 | 21 | 8 | 6 | 2 | 2 | 0 | 0 | 0 | 6 |
| `ProfiniteCohomology.TatePositiveExact` | mod | 509 | 12 | 8 | 6 | 2 | 0 | 0 | 3 | 2 | 2 |
| `ProfiniteCohomology.UniversalNorms` | mod | 1583 | 44 | 27 | 27 | 0 | 2 | 0 | 8 | 0 | 0 |
| `ProfiniteCup.CompatEvalDeltaDivisibleSeamLC` | new | 523 | 7 | 4 | 4 | 0 | 2 | 0 | 0 | 0 | 0 |
| `TateNakayama.Theorem` | mod | 3082 | 80 | 44 | 42 | 2 | 4 | 0 | 12 | 2 | 2 |
| **total** | | **27908** | **804** | **377** | **341** | **36** | **24** | **0** | **112** | **15** | **50** |

## 6. Long proofs

Each chunk answered the three questions in its notes. Declarations in the 75 new files whose proof body exceeds 40 lines
(`.lake/fin/static.py spans`): 123; over 100: 9, each with a "Length (~N lines): necessary …" comment above it —
`RelativeTNFaithful.finite_relativeHomFixedLayer_faithful_ne_bot` (~130), `FiniteReciprocity.Explicit.deltaFourX_coboundary` (~117),
`FiniteReciprocity.Inflation.infl_cup` (~117), `TateNakayama.TensorSes.gammaCupTensor_eq_deltaSqTensor` (~112),
`CompatEvalDeltaDivisibleSeamLC.profiniteCup_delta_both_seamLC` (~110, extra), `TopologicalPairing.dualityPairing₂_reflection` (~104),
`TateDeltaZeroConcrete.{tateProfiniteMap_zero_tateZeroFromInvariants, exists_refine_layerInfl_eq_of_coeff_layerInfl_eq_zero}` (~103 each)
and its `…Gen` twin (~102). None over 200. Reviewer: `TateDeltaZeroConcrete`/`TateDeltaZeroConcreteGen` carry twin 100-line proofs
(port-source layout: `…Gen` imports the specific module and re-proves the general form); `dualityPairing₂_reflection`'s comment block repeats a
half-sentence ("while The graded-commutativity sign").

## 7. For the PR reviewer

1. The 8 reshaped statements (§2) against `CONTCOHOM_TOPREP.md` §2.
2. The 6 retirement-map rows (§2), in particular the four line-broken whole-application keys.
3. The finalize's tag on `CFT.Duality.apexNatIso` (§4: a wrapper; the seam it removed sat behind a 1M-undecided row) and the
   slab's two `difficult` verdicts (§3).
4. The `invTop` row (§3, §3a): resolved by `port-debt-finitereciprocity-invtop-1` (marker removed, verdicts written); check
   §3a's ours-blocked probe on `nakayamaTateDualIso_toAddEquiv_apply`, cited in its annotation.
5. The twin long proofs in `TateDeltaZeroConcrete{,Gen}` (§6).
6. Harvest (TechDebt §P17, §F44): 53 tasks marked `harvested: port-slab-17-finalize`; `git diff --stat TechDebt.md` in §8.

## 8. Commands

* `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 16 --timeout 3600 --hb-recheck-units 40000000
  --uncaptured-ours-check-units 1000000 --out .lake/slab-17-seams.json <the 100 modules>` — 2026-10-06 11:47–12:11 CEST
  (`script_errors 0`, `timed_out 0`, `unmeasured_modules []`, `hb_timeout 0`).
* `seamcheck.py … --jobs 12 --upstream superset-ours … --out .lake/pr-extra-seams.json <27 window extras>` (in parallel, from 11:47).
* `PORT_GATE_BASE={port/cft,25bb240db} python3 scripts/port_gate_check.py seams <json> <files>`.
* `python3 dashboard/tools/seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree slab=.lake/slab-17-seams.json --repo slab=.`
  (`dashboard/convention.json` is rejected as `--mathlib`: it has no `summary`).
* `python3 dashboard/tools/seam_allow_probe.py CFT.Duality.TopologicalPairing apexIso_hom_tateProfiniteι <87 constants> 4000000`;
  `PROBE_TAG=… BLOCK_UNITS=4000000 python3 dashboard/tools/seam_blockours_probe.py <Module> <decl>` for the two §4 rows.
* Session 2: the two `seamcheck.py` runs of §3a; `PORT_GATE_BASE={port/cft,25bb240db} python3 scripts/port_gate_check.py seams
  .lake/slab-17-recheck{,2}.json <files>`; `.lake/ledger.py` (declared rows' `needs_ours` vs `dashboard/definitions/`);
  `ASSUME=<names> PROBE_TAG=row4d BLOCK_UNITS=4000000 python3 .lake/bo_assume.py CFT.ClassFormations.FiniteNakayamaTatePontryaginNat
  CFT.ClassFormations.nakayamaTateDualIso_toAddEquiv_apply` (the probe with `render_template`'s `assume` filled).
* `lake build` → `.lake/worker-build.log`; `bash scripts/port-gate.sh` → `.lake/gate.log`; tables `.lake/fin/table.py`,
  `.lake/fin/static.py`, `.lake/fin/delta.py`, ledger `.lake/fin/analyse.py`.
