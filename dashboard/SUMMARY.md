# Technical debt — live summary

Generated **2026-10-30** at `247d50f31` · interactive dashboard: `dashboard/index.html` in your checkout (self-contained — just open it in a browser) · playbook, ledger & log: [`TechDebt.md`](../TechDebt.md)

> This file is regenerated together with the dashboard (`python3 dashboard/generate.py`); GitHub renders it for everyone with read access.

## Totals

| class | open | files |
|---|---:|---:|
| change *(soft)* | 1696 | 428 |
| respectTransparency | 544 | 241 |
| erw | 173 | 52 |
| linter | 143 | 63 |
| maxHeartbeats | 33 | 24 |
| maxRecDepth | 14 | 12 |
| synth maxHeartbeats | 2 | 2 |
| other | 1 | 1 |
| **total (strict)** | **910** | **314** |

Severity: 383 medium · 527 low · 1696 soft

*soft = recommended cleanup, not strict debt (`change` restates a goal up to defeq); excluded from the strict total.*

### respectTransparency — removable vs. upstream-mirrored

Of the **544** strict `respectTransparency` flags, **16** are **upstream-mirrored**: Mathlib itself guards the identical carrier with `set_option backward.isDefEq.respectTransparency false in` (4184 such flags across 1469 Mathlib files; see [`TechDebt.md`](../TechDebt.md) §G17). Those fail the sweep's own premise — they are standard Mathlib idiom, not removable CFT debt — so they are kept visible in source but **moved out of the removable count** (the strict total above still counts them).

| respectTransparency | flags |
|---|---:|
| strict total (in source) | 544 |
| — upstream-mirrored (not removable) | 16 |
| — **removable** (open to honest removal) | **528** |

## How the debt has moved

Recomputed from each commit's tree on every run, never stored. The raw total is
**not** comparable across the scoping conversion — one file-level flag used to cover a
whole module — so `file-level` is the column that tracks progress.

| milestone | date | set_options | file-level | erw | sorry | change (soft) |
|---|---|---:|---:|---:|---:|---:|
| **pre-bump baseline** — verbatim port, green on Lean v4.31.0 | 2026-08-16 | 231 | 10 | 367 | 2 | 735 |
| **bump green** — v4.34.0-rc1 + Mathlib master; flags added to get the tree compiling | 2026-08-17 | 315 | 94 | 354 | 2 | 733 |
| **all options scoped** — every file-level flag narrowed to the declarations the compiler confirmed | 2026-08-17 | 598 | 0 | 354 | 2 | 733 |
| **Mathlib aliases retired** — 22 duplications deleted, ~1000 call sites repointed | 2026-08-18 | 598 | 0 | 354 | 2 | 733 |
| **resolution lemmas extracted** — ChainComplexConnectHomotopy refactor | 2026-08-19 | 592 | 0 | 354 | 2 | 726 |
| **non-load-bearing flags swept** — 97 of 590 scoped flags removed mechanically; 3 rejected for statement drift | 2026-08-25 | 495 | 0 | 354 | 2 | 726 |
| **Mathlib bb682550 bump** — v4.34.0-rc2 + Mathlib bb682550 (218 commits); zero source edits, counts flat | 2026-08-25 | 495 | 0 | 354 | 2 | 726 |
| **ChangeOfGroup cleaned** — PR #13: ChangeOfGroup.lean to zero set_option/erw (and no `change` in the cleaned sections), the six map_congr re-proofs retired repo-wide, CFT/ForMathlib staging added; Mathlib 2ca39e6298 (picks up #43227) | 2026-08-30 | 492 | 0 | 352 | 2 | 719 |
| **erw counted per rewrite** — PR #15: each `erw [a, b]` now counts per rewrite (352), 221 of them proved demotable to `rw`; `change` tracked as soft debt | 2026-08-31 | 492 | 0 | 352 | 2 | 716 |
| **Mathlib 2ff8073d bump** — v4.34.0-rc2 + Mathlib 2ff8073df352 (picks up #42894); QuotientGroup staging retired since #43221 landed; counts flat | 2026-09-14 | 492 | 0 | 352 | 2 | 716 |
| **δ-ladder staged, LES golfed** — PR #16: les_δ_δ_anticomm loses its respectTransparency flag and `change`; 3×3 anticommutativity restated via `ShortComplex.transpose`; the all-degree δ-representative ladder staged in CFT/ForMathlib; Foundations/LongExactSequence.lean at zero `have`s | 2026-09-18 | 491 | 0 | 352 | 2 | 715 |
| **continuous inflation on #41545** — PR #18: continuous inflation rebuilt on Mathlib #41545's setup, its names staged in CFT/ForMathlib; the `HEq` transport gone, and with it `finiteLayerSystemCont`'s maxHeartbeats | 2026-09-23 | 490 | 0 | 352 | 2 | 711 |
| **group change and dimension shifting rebuilt** — PR #19: InflationRestrictionGroupChange rebuilt functor-first, Mathlib duplicates removed and the spare universe fixed, dimension shifting over any ring with `implicit_reducible` tags in place of flags | 2026-09-25 | 433 | 0 | 335 | 2 | 678 |
| **dead debt removed cleanly** — PR #19: 56 of 121 dead items removed under the with_implicit standard (17 flags, 29 change/show, 4 erw rewrites, 6 others); Rep.hV2 priority staged | 2026-09-26 | 416 | 0 | 331 | 2 | 652 |
| **Mathlib 8de4fb72 bump** — v4.35.0-rc3 + Mathlib 8de4fb7272 (picks up #44219, #44191); Rep.hV2 staging retired since #44219 landed; counts flat | 2026-09-26 | 416 | 0 | 331 | 2 | 652 |
| **post-bump sweep** — PR #19: whole-tree sweep of flags, erw and change/show; 47 more dead items (2 flags, 24 erw rewrites, 29 change/show), none freed by the bump | 2026-09-26 | 414 | 0 | 307 | 2 | 626 |
| **default-level seams** — PR #19: `change`s and closers that needed default transparency respelled through API and equation lemmas, `erw` inside definitions demoted; no flag moved | 2026-09-26 | 414 | 0 | 291 | 2 | 575 |
| **kernel cost won back** — PR #19: ShapiroGlue, Shapiro and CorestrictionResolutionMap reproved so the kernel stops re-deriving defeq between spellings (Lean rc2 kernel change, Mathlib #40156); cold build 203.7 s → 131.0 s; 8 flags, 2 maxHeartbeats, 6 erw calls (15 rewrites), 5 change removed | 2026-09-28 | 404 | 0 | 276 | 2 | 570 |
| **pre-port main** — main immediately before the cft → CFT_clean port merged anything: the baseline every slab step is measured against | 2026-09-28 | 403 | 0 | 275 | 2 | 570 |
| **Port slab 1 (PR #21)** — cft → CFT_clean port, slab 1: 63 modules ported to PORT_STANDARD (hidden `ours` seams charged 0, 112 `implicit_reducible` tags, 6 declared seams with verdicts). The strict total rises because the port carries cft's scoped options / erw / change in under the standard's rules; the Port seams section tracks the debt kind the port actually creates | 2026-09-30 | 482 | 0 | 350 | 4 | 709 |
| **Port slab 2 (PR #22)** — cft → CFT_clean port, slab 2: 49 modules (PR #22, merged 2026-10-01): 585 theorems seam-checked in 50 modules, hidden `ours` 0, declared `ours` 2 with verdicts, 214 wrappers tagged; main's four licensed sorries proved in the same PR (census 0 sorries). The finalize took three sessions because the corrected seam checker exposed seams the first pass could not see. | 2026-10-01 | 543 | 0 | 395 | 0 | 839 |
| **Port slab 3 (PR #23)** — cft → CFT_clean port, slab 3: 49 modules (PR #23, merged 2026-10-01 by Edison): 319 theorems seam-checked, hidden `ours` 0, declared `ours` 1 with verdicts, 96 wrappers tagged; closed in one finalize session with no fix task. The PR also carried two slab-4 chunks that landed between the finalizes, the CI disk-space fix and the dashboard's named 'no level' bucket. | 2026-10-01 | 547 | 0 | 402 | 0 | 862 |
| **Port slab 4 (PR #24)** — cft → CFT_clean port, slab 4: 76 modules (PR #24, merged 2026-10-01): 659 theorems seam-checked, hidden `ours` 0, declared `ours` 0, 108 wrappers tagged, 17 uncaptured rows all measured; PR-level check of its 47 Lean files: hidden 0, declared 0. TechDebt: §P4 addendum + 7 re-harvested lessons. | 2026-10-01 | 557 | 0 | 402 | 0 | 892 |
| **Port slab 5 (PR #25)** — cft → CFT_clean port, slab 5: 72 modules (PR #25, merged 2026-10-01): 553 theorems seam-checked, hidden `ours` 0, declared `ours` 6 with verdicts, 82 wrappers tagged; one real seam behind an uncaptured row fixed by the finalize (§F34); PR-level check of its 61 Lean files vs main: 1007 theorems, hidden 0, declared 13 annotated. TechDebt: §P5, §F34 + 8 re-harvested lessons. | 2026-10-01 | 596 | 0 | 419 | 0 | 953 |
| **Port slab 6 (PR #26)** — cft → CFT_clean port, slab 6: 51 modules (PR #26, merged 2026-10-01): 659 theorems seam-checked, hidden `ours` 0, declared `ours` 5 with verdicts, 116 wrappers tagged; three `ours` seams behind uncaptured rows of modules already on main fixed by the finalize (§P6); PR-level check of its 105 Lean files: 1219 theorems, hidden 0, declared 6; the three heartbeat-timeout theorems of MixedTargetCocone re-checked at 10x budget and with all ours constants irreducible: clean. First window harvest: +102 TechDebt lines, 35 tasks marked harvested. | 2026-10-01 | 662 | 0 | 429 | 0 | 1075 |
| **Port slab 7 (PR #27)** — 59 modules (21.2 kloc), clean at slab level with no Lean change; the PR carried two early-chunk ours seams (Duality hb-timeout row, RestrictedNormSnakeDeltaTransport uncaptured rows) found by the operator's stored-term probe and fixed before the merge | 2026-10-02 | 758 | 0 | 458 | 1 | 1186 |
| **Port slab 8 (PR #28)** — 52 modules (17.8 kloc); the PR itself carried 16 Lean files (6 slab-8 modules, 10 early slab-9/10 chunk modules); two uncaptured rows the finalize had judged clean were seams, fixed before PR #27 merged; TechDebt lessons audit (182 entries, §F38) landed with this PR | 2026-10-02 | 762 | 0 | 462 | 1 | 1207 |
| **Port slab 9 (PR #29)** — 59 modules; clean at slab level (430 theorems, hidden 0, declared 4); the PR carried Cup.TateExplicit (slab 10, landed early), whose 2 hidden ours seams were found by the stored-term probe and fixed before the merge (port-slab-10-fix-2); TechDebt §P9 + the slab-9 harvest | 2026-10-02 | 793 | 0 | 464 | 0 | 1273 |
| **Port slab 10 (PR #30)** — 57 modules; clean at slab level (945 theorems, hidden 0, declared 9, 89 tags); one proof-only fix by the finalize (finiteLayerCompatSquare_negOne); the PR carried the 3 lessons the harvest budget had dropped (§F38 coverage check) | 2026-10-02 | 831 | 0 | 474 | 0 | 1308 |
| **Port slab 11 (PR #31)** — 31 modules (19 re-leveled to 44–52); clean at slab level (235 theorems, hidden 0, declared 1); the finalize re-checked its 8 hb-timeout rows at 40M and fixed 2 hidden seams before landing; 4 lessons re-harvested (§F38) | 2026-10-03 | 864 | 0 | 497 | 0 | 1346 |
| **Port slab 12 (PR #32)** — 37 modules (34 re-leveled to later slabs; 7 chunks empty); clean at slab level (272 theorems, hidden 0, declared 3, 0 hb-timeout); the finalize's new ours-blocked probe judged the 9 uncaptured ours rows and fixed 2 hidden seams in Cup.FunctorialTate before landing; 5 lessons re-harvested (§F38) | 2026-10-03 | 894 | 0 | 503 | 0 | 1367 |
| **Port slab 13 (PR #33)** — 32 modules (levels 30–32; 3 duality chunks empty, re-leveled to 48+); clean at slab level (280 theorems, hidden 0, declared 0; 0 hb-timeout after the finalize's fix); the finalize fixed one hidden seam in TateLES (tateProfiniteLES_exact₁) found by the ours-blocked check and left unTateMiddleContα undecided (port-slab-13-fix-1); 3 lessons re-harvested (§F38) | 2026-10-03 | 858 | 0 | 468 | 0 | 1396 |
| **Port slab 14 (PR #34)** — 32 modules (levels 33-35, ~11.9 kloc): ProfiniteCohomology continuous inf-res / Tate-seam system + ProfiniteCup compat-delta bridges; full build green, GATE PASS, rules 2-5 OK, 1 licensed sorry (ResCupCompat). | 2026-10-05 | 888 | 0 | 380 | 1 | 1445 |
| **Port slab 15 (PR #35)** — 22 modules (levels 36–40, ~11.7 kloc): ProfiniteCohomology continuous inf-res ColimIso system (3 new ContinuousInfRes{Exact,RecColim,RecColimGeneric}; 19 already on main); full build 4788 jobs green, GATE PASS, SORRY GATE PASS (1 licensed ResCupCompat, 0 tracked), rules 2-5 OK (hidden ours 0); bundles §F40 debt batches 9-11 + slab-14-followup-1. | 2026-10-06 | 837 | 0 | 321 | 1 | 1444 |
| **Port slab 16 (PR #36)** — slab 16 — 29 modules (levels 41–43): lake build OK (4792 jobs); GATE PASS; 1 licensed sorry (ResCupCompat); hidden ours 0, declared ours 3; rules 2–5 OK. Counts recomputed by generate.py from the tree. | 2026-10-06 | 819 | 0 | 310 | 1 | 1466 |
| **Port slab 17 (PR #37)** — 100 modules (levels 44–49, 43.5 kloc): build 4888 jobs green, GATE PASS, rules 2-4 OK, 0 sorries; 1 Lean change (@[implicit_reducible] on apexNatIso) | 2026-10-06 | 840 | 0 | 298 | 0 | 1576 |
| **Port slab 18 (PR #38)** — Slab 18 merged (#38): 98 modules, levels 50-59; §F40 debt batches rode along; tateSurjInflation seam fixed. | 2026-10-07 | 833 | 0 | 291 | 0 | 1638 |
| **module system (mechanical baseline)** — branch modulesystem/mechanical-baseline (cut from the #41 dashboard-refresh 6dbe28c60 (post #40 reshape)): every CFT module on Lean's module system (module header, public import, blanket @[expose] public section) to match Mathlib master; requiresModuleSystem=true. Whole-tree lake build green (5260 jobs), census 0 sorries/0 axioms, no statement weakened. 1270 files = 1053 mechanical + 217 hand-fixed. Debt: +1 erw (TotalComplexAssembly, @[expose]-forced, simp no-progress); set_option/change neutral. Mechanical baseline only — per-decl @[expose]/private narrowing deferred (open_items). | 2026-10-10 | 771 | 0 | 235 | 0 | 1696 |

## Port seams — PORT_STANDARD rules 2–4

A *seam* is a proof step that typechecks only because a `CFT.*` definition unfolds (`dashboard/tools/seamcheck.py`: stored proof terms re-checked at `.implicit` transparency). The port gate charges hidden `ours` seams (must be 0 in ported material) and requires a verdict for every definition a declared seam needs. Sources, all in this directory: `definitions/` (one verdict per definition; `definitions.json` is the legacy dict), `seam-baseline.json` (inherited hidden seams of pre-existing modules, shrink-only), `slabs/` (per-slab totals written by each slab's finalize task). Method and rules: [`PORT_STANDARD.md`](../PORT_STANDARD.md) §0–§3.

| verdict | definitions |
|---|---:|
| tagged `@[implicit_reducible]` — a transparent wrapper, seam removed at the definition | 1971 |
| api-lemma — a read-off lemma replaces the unfolding | 599 |
| restructured — the definition itself was reshaped | 46 |
| deferred — fix verified, lands in a named task | 0 |
| **difficult — intrinsic: the construction roadmap** | **25** |
| **total** | **2641** |

Inherited hidden `ours` seams in pre-existing modules: **134** remaining of 372 when the baseline was created (2026-09-29), in 84 baselined modules (41 now clear). The baseline only shrinks; the gate does not charge these seams to a PR.

### Difficult definitions — construction problems to fix later

| definition | why it is intrinsic | task | date |
|---|---|---|---|
| `CFT.ClassFormations.homFixedRepIsoOfSubgroup` | Intrinsic for its one failing consumer here: the row (seamcheck captured=false, needs unminimised) is driven by the statement's own Rep.ihom/ihom carrier mismatch, which no API lemma for this definition can cross; the … ([record](definitions/CFT.ClassFormations.homFixedRepIsoOfSubgroup.json)) | `port-debt-classformations-cofinallayerhomtnnonposdomain-1` | 2026-10-08 |
| `CFT.ClassFormations.normKerTowerFunctor` | Intrinsic to building `Sections ≃ negOneLimit A` over a functor given as a structure instance: the data must identify `(normKerTowerTypeFunctor hlc).obj U` with `normKer A U`, which is exactly unfolding … ([record](definitions/CFT.ClassFormations.normKerTowerFunctor.json)) | `port-classformations-l24-1` | 2026-10-02 |
| `CFT.ClassFormations.unSnakeCycleLift` | Subtype literal into the degree-`(-1)` cycles of `tateComplex`; the default-transparency step is the identification of `(tateComplex M).X (-1)` (a `CochainComplex.ConnectData` object) with the term-topology carrier and … ([record](definitions/CFT.ClassFormations.unSnakeCycleLift.json)) | `port-classformations-l41-3` | 2026-10-03 |
| `CFT.ClassFormations.unSnakeScNegOneMor` | Composite of `tateComplexScNegOneIso.inv` and `isoSc'.inv`; tagging it does not remove the seam (it is in Mathlib's `isoSc'` unfolding), so no tag was added. ([record](definitions/CFT.ClassFormations.unSnakeScNegOneMor.json)) | `port-classformations-l41-3` | 2026-10-03 |
| `CFT.Cup.shiftDownPairingLeft` | Not a wrapper: `kernel.lift (normHom C) ((kernel.ι (normHom A) ▷ B) ≫ indPairingLeft A B C φ) _`, a universal-property construction whose interface is the ladder lemmas (`shiftDown_ladder_left_f` / … ([record](definitions/CFT.Cup.shiftDownPairingLeft.json)) | `port-cup-l22-1-1` | 2026-10-02 |
| `CFT.Cup.shiftDownPairingRight` | Not a wrapper: a `kernel.lift` universal-property construction whose interface is the ladder lemmas (`shiftDown_ladder_right_f/g`). The seams that name it are intrinsic to the `tateCup` (Exists.choose) construction they … ([record](definitions/CFT.Cup.shiftDownPairingRight.json)) | `port-cup-l28-1` | 2026-10-02 |
| `CFT.Cup.shiftUpPairingRight` | Not a wrapper: an `IsColimit.desc`/cokernel construction, a universal-property construction whose interface is the ladder lemmas (`shiftDown_ladder_left_f` / `shiftUp_ladder_right_g`, CFT/Cup/TateBase.lean). Scope: … ([record](definitions/CFT.Cup.shiftUpPairingRight.json)) | `port-cup-l22-1-1` | 2026-10-02 |
| `CFT.Cup.tateCup` | Not a wrapper: `tateCup := (exists_unique_isTateCup).exists.choose`; tagging would expose `Exists.choose` (the same shape as the `CompleteResolution.homotopyEquiv` verdict). Scope of the measurement: the draft … ([record](definitions/CFT.Cup.tateCup.json)) | `port-cup-l22-1-1-1` | 2026-10-01 |
| `CFT.Cup.tateNegOneClass` | Not a pure wrapper (an element built with an in-term kernel-membership proof). Not load-bearing anywhere in its module (irreducible test); the uncaptured rows that name it are supersets. Its interface is … ([record](definitions/CFT.Cup.tateNegOneClass.json)) | `port-cup-l22-1-1` | 2026-10-02 |
| `CFT.Foundations.CompleteResolution.homologyIsoOp` | intrinsic while `CompleteResolution.homotopyEquiv` is: the usable API is the pair of de-opacifying lemmas `homologyMap_completeStdComparisonOpMap(Rev)_eq_homologyIsoOp_{inv,hom}` (ShapiroNaturalityCoreComplete.lean), … ([record](definitions/CFT.Foundations.CompleteResolution.homologyIsoOp.json)) | `port-foundations-p15-seamtags` | 2026-10-02 |
| `CFT.Foundations.CompleteResolution.homotopyEquiv` | intrinsic: the definition has content (a choice of comparison maps and homotopies), not a relabelling. A proof that must unfold it depends on which lift was chosen; the cure is an API lemma at the point of use … ([record](definitions/CFT.Foundations.CompleteResolution.homotopyEquiv.json)) | `port-foundations-p15-seamtags` | 2026-10-02 |
| `CFT.Foundations.barCmpLift` | rejected on inspection: `barCmpLift` is not a transparent wrapper but a tactic-built `ChainComplex.ofHom` over the explicit `barCmpFamily` with a downward `liftStepDown` recursion, so tagging it would expose a … ([record](definitions/CFT.Foundations.barCmpLift.json)) | `port-foundations-p15-payload` | 2026-09-30 |
| `CFT.Foundations.ihomIndLeftIso` | Not a transparent wrapper: `ihomIndLeftIso` is a `by classical` construction (hand-built `fwd`/`bwd` linear equivalence, `LinearEquiv.ofLinearMap`, `Rep.mkIso`). The one consumer that needs it, … ([record](definitions/CFT.Foundations.ihomIndLeftIso.json)) | `port-foundations-tag-pass-1-1` | 2026-09-30 |
| `CFT.Foundations.negDegSeamLiftCanon` | Not a wrapper: an element defined by a formula, `(ind A).ρ (τ 0) (negSeamCanonSingle A (x ((τ 0)⁻¹ • τ)))`, whose interface is its equation lemma and `normHom_negDegSeamLiftCanon`. Scope of the measurement: the draft … ([record](definitions/CFT.Foundations.negDegSeamLiftCanon.json)) | `port-cup-l22-1-1-1` | 2026-10-01 |
| `CFT.Foundations.negDegSeamPullback` | Not a wrapper: an `EquivariantValueFun` subtype literal whose function is `negDegSeamPullbackFun`, a `Classical.choose` pull-back through `S.f`; its interface is `negDegSeamPullback_spec` / … ([record](definitions/CFT.Foundations.negDegSeamPullback.json)) | `port-cup-l22-1-1-1` | 2026-10-01 |
| `CFT.Foundations.standardCochain` | Intrinsic to the construction's body, not a wrapper defect: `((ihomInto A).mapHomologicalComplex (ComplexShape.up ℕ)).obj (Rep.standardComplex k G).op` applies an `up ℕ`-shaped functor to the `(down ℕ).symm`-shaped … ([record](definitions/CFT.Foundations.standardCochain.json)) | `port-debt-foundations-standardresolution-1` | 2026-10-04 |
| `CFT.ProfiniteCohomology.corLayerBridgeCoeffLinInv` | It is the `inv` component of `corLayerBridgeCoeffIso` and enters seams only through it: the seam is the identity-on-vectors closure of a fused coefficient composite inside a groupHomology.map chain, the intrinsic shape … ([record](definitions/CFT.ProfiniteCohomology.corLayerBridgeCoeffLinInv.json)) | `port-profinitecohomology-l24-1` | 2026-10-06 |
| `CFT.ProfiniteCohomology.indEquivResLinearEquiv` | Not a wrapper: a `LinearEquiv` structure (`toLinearMap := indEquivResFwd e A`, `invFun := IndV.mk e 1`, with left_inv / right_inv proofs), the carrier of `indEquivRes`; its interface is `indEquivResFwd_mk_tmul` / … ([record](definitions/CFT.ProfiniteCohomology.indEquivResLinearEquiv.json)) | `port-debt-profinitecohomology-corlayercoefftransportdelta-1-1` | 2026-10-04 |
| `CFT.ProfiniteCohomology.tateLayerRelabelIso` | `Rep.mkIso` of a `Representation.Equiv.mk (LinearEquiv.refl …)` with an intertwining proof: a construction, not a transparent wrapper (same judgement as fixedRepCompatIso). The seam is intrinsic to the consumer … ([record](definitions/CFT.ProfiniteCohomology.tateLayerRelabelIso.json)) | `port-profinitecohomology-l09-1` | 2026-10-02 |
| `CFT.ProfiniteCohomology.transportTailCoeffLSigma` | Not a wrapper: `Rep.ofHom ⟨Coinvariants.mk _ ∘ₗ (invariants _).subtype, <corLayer-relabelled equivariance proof>⟩`, an intertwiner built with its own equivariance proof (the invariants→coinvariants seam σ). Scope: … ([record](definitions/CFT.ProfiniteCohomology.transportTailCoeffLSigma.json)) | `port-debt-profinitecohomology-corlayercoefftransportdelta-1-1` | 2026-10-04 |
| `CategoryTheory.ShortComplex.moduleCatLeftHomologyData` | Mathlib plain `def` (Mathlib/Algebra/Homology/ShortComplex/ModuleCat.lean:102) whose fields `K := ↧ker S.g.hom`, `H := ↧(ker ⧸ range)` are the only bridge between the concrete `Z/B` spelling (`Submodule.Quotient.mk`, … ([record](definitions/CategoryTheory.ShortComplex.moduleCatLeftHomologyData.json)) | `port-debt-classformations-restricteddeflationneg-1` | 2026-10-06 |
| `HomologicalComplex.cycles` | Mathlib plain `noncomputable def cycles i := (K.sc i).cycles`. `tateNegCyclesHom_iCycles`/`tateNegCyclesInv_iCycles` (statements fixed by sigdiff) compose `(K.sc i).moduleCatCyclesIso.inv : _ ⟶ (K.sc i).cycles` with … ([record](definitions/HomologicalComplex.cycles.json)) | `port-debt-classformations-restricteddeflationneg-1` | 2026-10-06 |
| `HomologicalComplex.shortComplexFunctor` | Mathlib plain `noncomputable def` (Mathlib/Algebra/Homology/ShortComplex/HomologicalComplex.lean:48); `K.sc i` is an `abbrev` for `(shortComplexFunctor C c i).obj K`, so `(K.sc i).X₂ ≡ K.X i` and `(K.sc i).g ≡ K.d i` … ([record](definitions/HomologicalComplex.shortComplexFunctor.json)) | `port-debt-classformations-restricteddeflationneg-1` | 2026-10-06 |
| `_private.CFT.Foundations.SubtypeBarComparison.0.CFT.Foundations.barCmpDown` | intrinsic seam: the definition is a `Nat.rec` with a `.choose` step (a recursive choice of lifts), not a transparent wrapper, and the only lemma that would shield consumers from it is the consuming theorem itself … ([record](definitions/_private.CFT.Foundations.SubtypeBarComparison.0.CFT.Foundations.barCmpDown.json)) | `port-foundations-p15-payload` | 2026-10-02 |
| `_private.CFT.Foundations.SubtypeBarComparison.0.CFT.Foundations.barCmpFamily` | intrinsic: the seam is the `Int.rec` case split of the two-sided comparison family at the norm seam. Neither a transparency tag (a recursor body, not a wrapper) nor an API lemma (the read-off at this degree is the … ([record](definitions/_private.CFT.Foundations.SubtypeBarComparison.0.CFT.Foundations.barCmpFamily.json)) | `port-foundations-p15-payload` | 2026-09-30 |

### Per slab (written by the finalize tasks)

| slab | measured | modules | theorems checked | hidden `ours` charged | declared `ours` | tags landed | report | PR |
|---|---|---:|---:|---:|---:|---:|---|---|
| 1 | 2026-09-30 | 63 | 451 | 0 | 6 | 112 | [slab-01-report.md](../tasks/sources/slab-01-report.md) | [#21](https://github.com/mathlib-initiative/CFT_clean/pull/21) |
| 2 | 2026-09-30 | 49 | 585 | 0 | 2 | 214 | [slab-02-report.md](../tasks/sources/slab-02-report.md) | [#22](https://github.com/mathlib-initiative/CFT_clean/pull/22) |
| 3 | 2026-09-30 | 49 | 319 | 0 | 1 | 96 | [slab-03-report.md](../tasks/sources/slab-03-report.md) | [#23](https://github.com/mathlib-initiative/CFT_clean/pull/23) |
| 4 | 2026-10-01 | 76 | 659 | 0 | 0 | 108 | [slab-04-report.md](../tasks/sources/slab-04-report.md) | [#24](https://github.com/mathlib-initiative/CFT_clean/pull/24) |
| 5 | 2026-10-01 | 72 | 553 | 0 | 6 | 82 | [slab-05-report.md](../tasks/sources/slab-05-report.md) | [#25](https://github.com/mathlib-initiative/CFT_clean/pull/25) |
| 6 | 2026-10-01 | 51 | 659 | 0 | 5 | 116 | [slab-06-report.md](../tasks/sources/slab-06-report.md) | [#26](https://github.com/mathlib-initiative/CFT_clean/pull/26) |
| 7 | 2026-10-01 | 59 | 513 | 0 | 0 | 68 | [slab-07-report.md](../tasks/sources/slab-07-report.md) | [#27](https://github.com/mathlib-initiative/CFT_clean/pull/27) |
| 8 | 2026-10-01 | 52 | 375 | 0 | 1 | 48 | [slab-08-report.md](../tasks/sources/slab-08-report.md) | [#28](https://github.com/mathlib-initiative/CFT_clean/pull/28) |
| 9 | 2026-10-01 | 59 | 430 | 0 | 4 | 91 | [slab-09-report.md](../tasks/sources/slab-09-report.md) | [#29](https://github.com/mathlib-initiative/CFT_clean/pull/29) |
| 10 | 2026-10-02 | 57 | 945 | 0 | 9 | 89 | [slab-10-report.md](../tasks/sources/slab-10-report.md) | [#30](https://github.com/mathlib-initiative/CFT_clean/pull/30) |
| 11 | 2026-10-02 | 31 | 235 | 0 | 1 | 56 | [slab-11-report.md](../tasks/sources/slab-11-report.md) | [#31](https://github.com/mathlib-initiative/CFT_clean/pull/31) |
| 12 | 2026-10-03 | 37 | 272 | 0 | 3 | 46 | [slab-12-report.md](../tasks/sources/slab-12-report.md) | [#32](https://github.com/mathlib-initiative/CFT_clean/pull/32) |
| 13 | 2026-10-03 | 33 | 280 | 0 | 0 | 57 | [slab-13-report.md](../tasks/sources/slab-13-report.md) | [#33](https://github.com/mathlib-initiative/CFT_clean/pull/33) |
| 14 | 2026-10-05 | 32 | 260 | 0 | 8 | 73 | [slab-14-report.md](../tasks/sources/slab-14-report.md) |  |
| 15 | 2026-10-05 | 22 | 215 | 0 | 0 | 53 | [slab-15-report.md](../tasks/sources/slab-15-report.md) |  |
| 16 | 2026-10-06 | 29 | 236 | 0 | 3 | 32 | [slab-16-report.md](../tasks/sources/slab-16-report.md) |  |
| 17 | 2026-10-06 | 100 | 818 | 0 | 10 | 135 | [slab-17-report.md](../tasks/sources/slab-17-report.md) |  |
| 18 | 2026-10-07 | 98 | 533 | 0 | 10 | 96 | [slab-18-report.md](../tasks/sources/slab-18-report.md) |  |
| 19 | 2026-10-09 | 96 | 529 | 0 | 11 | 89 | [slab-19-report.md](../tasks/sources/slab-19-report.md) |  |
| 20 | 2026-10-09 | 21 | 108 | 0 | 8 | 12 | [slab-20-report.md](../tasks/sources/slab-20-report.md) |  |

## Deliberate sorries


## Quick wins — 3 items worth a plain removal test

| site | option | declaration |
|---|---|---|
| [Induced.lean:1313](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/RepresentationTheory/Homological/TateCohomology/Induced.lean#L1313) | `unusedFintypeInType false` | `isInduced_biprod` |
| [CompleteResolutionTateBridgeGroupIsoRelabel.lean:142](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/RepresentationTheory/Homological/TateCohomology/CompleteResolutionTateBridgeGroupIsoRelabel.lean#L142) | `unusedDecidableInType false` | `completeStandardHomComplex_d_apply` |
| [CorestrictionTransfer.lean:214](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/RepresentationTheory/Homological/TateCohomology/CorestrictionTransfer.lean#L214) | `unusedSectionVars false` | `include` |

## Fix order — set_option debt, bottom-up by dependency level

Level 0 imports no debt-carrying file; fix those first (blast = transitive importers).

| L | module | open | blast | after |
|---:|---|---:|---:|---|
| 0 | `RepresentationTheory.Homological.TateCohomology.Tate` | 29 | 1063 | — |
| 0 | `RepresentationTheory.Homological.TateCohomology.StandardResolution` | 7 | 1059 | — |
| 0 | `RepresentationTheory.Homological.ContCohomology.TateCohomologyZero` | 3 | 970 | — |
| 0 | `RepresentationTheory.Homological.TateCohomology.DiagonalHomEquivComp` | 5 | 968 | — |
| 0 | `RepresentationTheory.Homological.ContCohomology.ModifiedHomologyZero` | 2 | 915 | — |
| 0 | `RepresentationTheory.Homological.TateCohomology.GroupHomologyIsoComparison` | 1 | 618 | — |
| 0 | `RepresentationTheory.Homological.TateCohomology.ShapiroGlueHomology` | 3 | 612 | — |
| 0 | `RepresentationTheory.Homological.TateCohomology.ShapiroIndIsoFold` | 1 | 603 | — |
| 0 | `RepresentationTheory.Homological.TateCohomology.HomologyGroupIsoBase` | 2 | 597 | — |
| 0 | `RepresentationTheory.Homological.TateCohomology.TotalComplexAssembly` | 41 | 577 | — |
| 0 | `RepresentationTheory.Homological.TateCohomology.InvariantsIhom` | 1 | 572 | — |
| 0 | `RepresentationTheory.Homological.ContCohomology.BilinearColimitDescent` | 1 | 442 | — |
| 0 | `RepresentationTheory.Homological.ContCohomology.RestrictionLimit` | 3 | 413 | — |
| 0 | `RepresentationTheory.Homological.ContCohomology.HomologyBarResolutionBridge` | 10 | 197 | — |
| 0 | `RepresentationTheory.Homological.ContCohomology.Cup.HomLayerFinGenRep` | 7 | 107 | — |
| 1 | `RepresentationTheory.Homological.TateCohomology.Induced` | 23 | 1040 | Tate |
| 1 | `RepresentationTheory.Homological.TateCohomology.CompleteStandardComplexContractible` | 2 | 978 | StandardResolution |
| 1 | `RepresentationTheory.Homological.TateCohomology.TateGroupIso` | 5 | 974 | Tate |
| 1 | `RepresentationTheory.Homological.TateCohomology.CompleteResolutionSeamNorm` | 1 | 968 | StandardResolution |
| 1 | `RepresentationTheory.Homological.TateCohomology.CompleteStandardBarComparison` | 1 | 618 | StandardResolution |
| 1 | `RepresentationTheory.Homological.TateCohomology.GroupHomologyIsoChangeOfResolution` | 1 | 603 | ShapiroGlueHomology |
| 1 | `RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferential` | 5 | 597 | StandardResolution |
| 1 | `RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferentialPos` | 1 | 595 | StandardResolution |
| 1 | `RepresentationTheory.Homological.TateCohomology.TateConnectingReprNeg` | 10 | 589 | Tate |
| 1 | `RepresentationTheory.Homological.TateCohomology.DualStandardComplexRelabelIso` | 7 | 588 | StandardResolution |

…and 528 more modules (see the dashboard).

`–` = no dependency level: the module carries no core `set_option` flag (its debt is `erw`, `change` or linter suppressions only), which does not propagate through imports.

## erw defeq bridges — 173 sites in 52 files

Each `erw` marks statements that differ up to defeq; removal recipe in [`TechDebt.md`](../TechDebt.md) §10. Densest files:

| module | erw rewrites |
|---|---:|
| `RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroDesc` | 22 |
| `RepresentationTheory.Homological.ContCohomology.Cup.Compat` | 19 |
| `RepresentationTheory.Homological.GroupCohomology.Cup.TateComparison` | 6 |
| `RepresentationTheory.Homological.TateCohomology.CoindHomTensorIndDuality` | 6 |
| `RepresentationTheory.Homological.TateCohomology.ShapiroGlue` | 6 |
| `RepresentationTheory.Homological.TateCohomology.Transfer` | 6 |
| `NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNat` | 5 |
| `RepresentationTheory.Homological.TateCohomology.CompleteResolutionComparisonExplicit` | 5 |
| `RepresentationTheory.Homological.TateCohomology.TotalComplexQuasiIso` | 5 |
| `NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposStepC` | 4 |

## Alias retirement queue

Declarations that only rename a Mathlib declaration — no added hypotheses, no bundled
data, nothing proved. Cheapest first. **Counts are recomputed on every run** from the
tree (comments excluded); the judgement of what *is* a pure alias is curated in
`dashboard/roadmap.json`. Method: [`TechDebt.md`](../TechDebt.md) §7 (retiring a thin alias).


**None outstanding** — every declaration previously identified as a pure
Mathlib alias has been retired. New candidates go in `dashboard/roadmap.json`;
the look-alikes below are deliberately kept.

### Look-alikes — do NOT delete these

| declaration | why it stays |
|---|---|
| `res` <br><sub>ChangeOfGroup.lean</sub> | a partial application that fixes project-specific arguments (`groupCohomology.map H.subtype (𝟙 _) n`): the choice of homomorphism **is** the definition, so the name carries meaning |
| `cor` <br><sub>Corestriction.lean</sub> | a construction, not a re-export: the homology map of the coset-transfer cochain map `corCochainMap`. Mathlib's corestriction (`groupHomology.coresNatTrans`) is a group-homology map, not this transfer |
| `tate_exact₂` <br><sub>Tate.lean</sub> | real content, not a re-export |
| `Dual` <br><sub>PNilpotent.lean</sub> | a type alias that is not safely deletable |
| `finite_groupCohomology` <br><sub>CochainComplex.lean</sub> | genuine content Mathlib does not provide (finiteness of Hⁱ(G,M) for finite G and finite M) |
| `tateCohomologyIsoGroupCohomology` <br><sub>Tate.lean</sub> | NOT a duplicate: Mathlib's `TateCohomology.isoGroupCohomology` requires `[Fintype G]` while this binds `[Finite G]` and pins the `Fintype.ofFinite` instance — it is the project's Finite→Fintype adapter |
| `tateCohomologyIsoGroupHomology` <br><sub>Tate.lean</sub> | same Finite→Fintype adapter role as `tateCohomologyIsoGroupCohomology` |
| `tateNegIsoHomology` <br><sub>Homology.lean</sub> | an `.app A` evaluation of Mathlib's `TateCohomology.isoGroupHomology` with the codomain restated as `groupHomology A n`, not a rename. It binds `[Fintype G]` itself (the file is a documented kept-`[Fintype]` residual), so it is the `[Fintype]` twin of `Tate.lean`'s `tateCohomologyIsoGroupHomology`, not a Finite→Fintype adapter. Repointing its users to that twin would swap their instance for `Fintype.ofFinite`, which the file's header records as breaking its defeq consumers: instance work, not a respelling |
| `tateCohomology_def` <br><sub>Tate.lean</sub> | used as a `rw` lemma at Annihilation.lean; the spelling is load-bearing, so removing it is proof work rather than an alias removal |

## Exempt — tracked but deliberately kept

| what | where | why |
|---|---|---|
| scoped `maxHeartbeats` budgets with an in-source measurement | `Deflation.lean` (`deflation_thirdIso_naturality_negOne`, `deflation_thirdIso_naturality_profinite_negOne`, `tateδ_comp_deflation_negTwo`) and `InflationRestriction.lean` (`transgression`) | each carries a comment recording that it times out at a lower budget and passes at this one: a measured cost, not a guess. The scanner cannot tell these from arbitrary budgets — do not test-remove without re-measuring. A budget without such a comment is ordinary debt. |
| `lakefile.toml` `[leanOptions]` | `maxSynthPendingDepth = 3`, `relaxedAutoImplicit = false`, the Mathlib linter set, `pp.unicode.fun` | project configuration, not debt |

## Open items

| size | item |
|---|---|
| M | **Kernel floors from Mathlib #40156 in `Shapiro` statements: restate them, or restore priority 75?** — Since #40156 removed the low priority of the `SubmonoidClass` instances, `Monoid ↥H` elaborates through `SubmonoidClass` while `[Group H]` lemmas at `↥H` keep `Subgroup.toGroup`. `isoExt_inv_naturality`, `groupCohomologyIsoExt_inv_naturality` and `groupCohomologyIsoExt_inv_extδ` mix both paths in the statement itself, so the kernel pays for the statements alone and no reproof removes it. Either restate them at one path, or restore `attribute [instance 75]` on the `(Add)SubmonoidClass` instances across CFT, which removed almost all of `Shapiro`'s #40156 growth in a test. The global priority change undoes a deliberate upstream mitigation and must be reported up front (Part I §6). The owner's decision (TechDebt §C21, Part II §19; the upstream report is Part IV M35). |
| S | **`dsimp -index only` for `Deflation`'s `infTransCoeffIso` steps?** — The `change` after `simp only [infTransCoeffIso]` in `deflation_comp_deflation_negOne` and in `deflation_thirdIso_naturality_negOne` goes away without default transparency only under `dsimp -index only […]`, a simp configuration used nowhere else in the project or Mathlib. The first also has a long flag-free `rw` chain; the second has no alternative within its heartbeat budget. If accepted, it is new debt and is reported first (Part I §6). The owner's decision (TechDebt §C20). |
| S | **Tag `shiftUpIter`/`shiftDownIter` `implicit_reducible`?** — `shiftUpIter_ihom_iso_one_cokernel_comm` closes with `exact key`, a default-level step across the plain recursive `shiftUpIter`/`shiftDownIter` at `1`. Tagging them would make it clean, but a global tag changes implicit-transparency unfolding in every dependent. The owner's decision (TechDebt §C16). |
| L | **Retire the `CorestrictionResolution` route for ordinary cohomology?** — The blueprint asks only for the explicit cochain map, and the reference project does corestriction by averaging in degree 0 plus dimension shifting. `CorestrictionResolution` is also one of the slow modules §C21 left alone. Decide before more cleanup goes into the resolution route. The owner's decision (TechDebt §C22). |
| M | **Introduce a `TrivialCohomology` class?** — In the reference project acyclicity is a typeclass, proved in a few lines from `coindIso` (TechDebt §C22, Part I §1.15–§1.16). Mathlib has none, and no Mathlib PR proposes one. Decide before more work on the acyclicity lemmas. The owner's decision. |
| S | **aftk pin predates its scope and scheduling fixes** — `lake-manifest.json` pins aftk `7fbee03`; upstream `main` (`17d641f`) has the fixes for `library`/`package` scope (aftk#15, `1b74bfb`) and batch scheduling (aftk#16, `17d641f`). Until the pin moves, name the root module (`module CFT`) in `rdeps`. Moving it changes the manifest: the owner's decision (`AFTK.md` Postscript). |
| S | **No LICENSE file** — The source files' copyright headers say "Released under Apache 2.0 license as described in the file LICENSE", but neither this repository nor the source one has that file (README, Provenance). The port PR deferred it. Adding one is the owner's decision. |
| S | **CochainComplex.lean is misnamed** — It now holds only `finite_groupCohomology` and no cochain complex. None of its direct importers uses the lemma: its one user, `InflationRestriction`, reaches it transitively, and by their import lines the direct importers already get Mathlib's `GroupCohomology.Basic` through their own imports. So instead of renaming the file, the import can probably be dropped from them and the lemma moved next to its user; confirm with a build first. |
| S | **No CI ratchet** — Cleanup wins that are not enforced erode. A step that fails when debt regrows — no file-level `set_option`, counts ≤ a checked-in baseline from `generate.py --json`, and the build's warnings equal by message to the documented target (the deliberate `sorry`s) — is cheap to build. Compare against the target, not the previous build: a bump's header-linter warnings were deferred out of a PR and then passed every build-to-build check (TechDebt §F16). `--wfail` cannot be that gate while the sorries stand (TechDebt §D), so the comment in `ci.yml` that ties it to retiring the `linter.*` overrides is stale. |
| L | **The deliberate sorries** — `ExtensionClassification`'s needs continuous sections of profinite surjections with finite kernel (Serre, *Galois Cohomology* I.1.2 Prop. 1) — real, citable mathematics and the long pole to zero sorries. Check whether recent Mathlib has gained anything adjacent before starting. `CompleteStandardHomIntertwiner`'s `…_residual` needs the degree-1 Hom ↔ tensor-coinvariants generator duality; its annotation holds the reduced goal and the plan. |
| S | **canonicalInf duplicates an in-repo definition, not a Mathlib one** — `CFT/ProfiniteCohomology/FiniteLayers.lean`'s `canonicalInf` (`(groupCohomology.infNatTrans U n).app A`) duplicates `CFT.Foundations.inf`: Mathlib's `infNatTrans_app` unfolds it to `inf`'s body. `inf` is itself kept (it is a meaningful partial application). Retiring `canonicalInf` repoints `inflationMap_comp_canonicalInf` and the finite-layer cocone in `FiniteLayerCocone.lean`; an internal-dedup task, out of scope for the Mathlib-duplication sweep. |
| M | **Upstream: `implicit_reducible` on Mathlib's `Algebra/Homology/Opposite.lean`** — Open as the owner's #44272 (2026-09-28; TechDebt Part IV M1). Tagging that file's definitions (`op`, `opSymm`, `unop`, `unopSymm`, `opFunctor`, `opInverse`, `unopFunctor`, `unopInverse`) `implicit_reducible` makes most of its simps lemmas `@[defeq]` and frees its own `set_option` lines; tested on a module copy, and each tag is needed (TechDebt §C23). Here it should make `ShapiroGlue`'s local `op`/`unop`/`opFunctor`/`unopFunctor` tags redundant, and probably the `rw!` in `homologyUnop_hom_naturality` (untested against an upstream-tagged file). Tell Joël Riou: #32840's new `LinearYonedaObj.lean` builds on `HomologicalComplex.unop`. #40112 was closed unmerged, and lean4#13557 would remove the lenient `:= rfl` path that hand-written twins rely on (Part II §8). |
| L | **Watch Mathlib #32840 (the old `Ext` API retired)** — Joël Riou's draft restates `groupCohomologyIsoExt` through `Abelian.Ext`, routes `groupCohomologyIso` around `isoExt`, deprecates the old `Ext` functor and `isoExt`, deletes `Rep.barResolution.extIso` (which `ShapiroGlue` uses), and tags `linearYonedaObj` and `linearYoneda` `implicit_reducible`. `ShapiroGlue` and `Shapiro` are built on the old spellings, so the bump that brings it in is a migration. Then drop `ShapiroGlue`'s local `linearYonedaObj`/`linearYoneda` tags, and re-test the `linYonedaMap` seam and the `hL := rfl` in `isoExt_inv_naturality_general` (TechDebt §C21, §C23). Review items and follow-up PRs: TechDebt Part IV M23–M25, M36–M38. |
| S | **At the Mathlib #41539/#41545 bump** — Mathlib #41545 (inflation in continuous cohomology) and #41539 (the functoriality refactor it waits on) are open, and the tree carries #41545's names inline (the `CFT/ForMathlib` staging convention has since been retired, the files unfolded to their Mathlib-mirror homes). On the bump that lands them: delete our copies of the #41545 files (`RepresentationTheory/Homological/ContCohomology/Inflation.lean`, `Topology/Algebra/Group/Quotient.lean`), but first propose or move `QuotientTopGroup.map`, which is ours and sits in the latter. Follow #41539's rename of `ContinuousCohomology.map`/`map_id`/`map_comp` to `resMap`/…: the `map_congr` we carry becomes `resMap_congr`, and `continuousInf` can become `inflNatTrans` (TechDebt §C12; deferred in PR #18; the PR work is TechDebt Part IV M13–M15). |
| M | **Upstream PRs for carried lemmas never opened** — The upstream-bound lemmas for `Function.MulExact.piMap`/`comp_left`, the `ShortComplex.transpose` API (Mathlib has no `ShortComplex (ShortComplex C)` API), the witness-producing `exists_δ_apply`, the cocycle plumbing and the all-degree δ-representative ladder (TechDebt §C11), and `ContinuousCohomology.map_congr` (§C12) say "not yet opened". In the δ-ladder PR, propose restating `groupCohomology.δ_apply`'s `hy` in the ∘-form of its `hx` (§C11). Each is an open PR or a candidate that should become one (§D): search Mathlib's open and draft PRs first (Part I §1.14), then open each PR or move the lemmas next to their consumers, with every reference to this repository stripped. Each PR's exact content: TechDebt Part IV M4–M8 and M14. |
| S | **Upstream candidates not yet staged** — `groupCohomologyFunctor_additive` in `ChangeOfGroup.lean` (Mathlib makes `cochainsFunctor` additive but gives `groupCohomology.functor` only `PreservesZeroMorphisms`); `map_inclusion_eqToHom` in the same file, and the `eqToHom`-on-carrier lemmas `hom_eqToHom_apply`/`hom_eqToHom_res_apply` there (§C9's `Rep.res_eqToHom_hom_apply`); §C14's functor-level group-change API (`kerFunctor`/`kerFunctorChange`, `cokerFunctor`/`cokerFunctorChange`, `groupCohomologyChangeNatTrans`); and the `Rep` twin of `ModuleCat.monoidalClosed_pre_app`, which would make `StandardResolution`'s `preApp_apply` a `rfl` (§C22). Search the open PRs, then stage under Mathlib's names (TechDebt Part I §1.14, §D). Each checked against Mathlib on 2026-09-28: TechDebt Part IV M2, M12, M19, M27, M28. |
| S | **`map_one_succ_eq_zero` duplicates Mathlib's `groupCohomology.map_eq_zero`** — Deferred out of PR #17 and never tracked. Mathlib's `groupCohomology.map_eq_zero` subsumes `InflationRestriction.lean`'s `map_one_succ_eq_zero` (TechDebt §B4): replace its use in `infResComplexHigher` and delete it, with an old → new row in TechDebt (Part I §1.18). `HInfRes` can at most shorten that `zero` proof: it does not subsume `infResComplexHigher`, whose third term is the `G ⧸ H`-invariants of `Hⁿ(H, A)`. |
| L | **Default-level steps that wait on Mathlib tags** — Most of the default-level steps §C20 could not fix reach Mathlib definitions that local tags do not cover: `Representation.Coinvariants` (`tateCoker0Iso_pi`) and the standard-complex internals `classifyingSpaceUniversalCover`, `Action.ofMulAction`, `LinearMap.ofClass` and `Representation.trivial` (the resolution-comparison sites, `CompleteResolutionRestrictedLift`, `CompleteStandardHomIntertwiner`'s `hcomm`). Upstream fixes are the likely route, but not always tags: the 2026-09-28 review advises an API instead of tagging `Coinvariants.mk`/`lift`, and parks the standard-complex tags because Mathlib's own TODO asks for a refactor (TechDebt Part IV M30, M42). M30 first tries a CFT-only rebuild of `tateCoker0Iso` from Mathlib's `groupHomology.opcyclesIso₀`. Of the upstream needs, only `tateCoker0Iso_pi`'s is established, and `hcomm` also needs its `by simp` reworked. `TotalComplexAssembly`'s site needs `augmentedRow` tagged, which another section makes irreducible on purpose. Only the `change`s among them are scanned, with a generic remedy; each site's reason is in TechDebt §C20. Re-probe them with `dashboard/tools/seamprobe.lean` after any bump that tags these definitions. |
| S | **Sweep the files that gained local `implicit_reducible` tags after §C19** — The Maintenance protocol asks for a sweep of all three classes after any `implicit_reducible` tag lands in our files, and none is recorded after §C19's: §C20 tagged `CochainComplex.ConnectData.cochainComplex` and `.X` file-wide in `FiniteRepZeroModelTate`, `d3391ae` added `ShapiroGlue`'s file-level tag line, and §C21 added the tag sections `IsoExtNaturalityLinear` in `ShapiroGlue` and `δSquares` in `Shapiro`. Local tags do not reach dependents, but they can leave the flags, `erw`s and `change`s after them in the same file or section dead. Sweep those files with `sweep_set_options.py`, `sweep_erw.py` and the `change` check, and accept a removal only under the `with_implicit` and flag-on tests (TechDebt Part II §8, §14; §C18). |
| M | **Kernel cost in slow modules off the critical path** — `DimensionShift`, `StandardResolution`, `CorestrictionResolution` and `Deflation` slowed down at the upstream steps §C21 bisected (Lean's rc2 kernel change, Mathlib #40156), and §C21 left them alone; later edits of our own offset part of that. They do not set cold-build wall time on many cores, but a few-core CI runner pays their CPU. Method: TechDebt Part II §17 and §19. Their per-module times are not recorded in TechDebt, so re-measure first. |
| L | **The `CharacterModule` ℤ-module diamond** — `CharacterModule.instModule ℤ` against `AddCommGroup.toIntModule` in `Transfer`, `HMinusTwo` and `HMinusTwoNaturality`: not defeq even at default transparency, and most bridges are load-bearing. A few pieces go now (`coe_cast_module_linearEquiv` via a `letI`, the explicit `@LinearEquiv` types of `reflAb*`, the flag on `characterModuleReflexive_naturality` with a changed proof); the rest needs the objects stated with `CharacterModule.instModule` or as `AddEquiv`s (TechDebt §C17). No Mathlib change helps (TechDebt Part IV, dropped items). |
| S | **`DimensionShift`/`Induced` duplicates and small API gaps** — Left by §C16: `pre_app_hom_apply`, `pre_app_hom_toLinearMap` and `pre_app_hom_apply_eq_comp` state one fact; `ihomShortComplex_shortExact_of_injective` duplicates `ihom_op_map_shortExact_of_injective`, `indMap_comp_normHom` duplicates `normHom_naturality` (equal by `rfl`), and `indTensorRightIso` duplicates `Induced`'s `indTensorFirstIso`. `normLinearMap`, `normElementHom` and `indTensorIso` are still unfolded inside `simp` (candidates for `_apply` lemmas), and section `Down` binds `[Finite G]` before the group. From §C14: `qSubgroupRestrict` is `(q.subgroupComap H₁).comp (Subgroup.inclusion h)`. Record old → new for each (TechDebt Part I §1.18). |
| S | **Module docs cite files this repository does not have** — `FiniteLayerCocone.lean` and `ContinuousCochain.lean` cite `Colimit.lean`, `ColimitBridge.lean`, `HomologyCochainColimit.lean`, `ColimitReflect.lean`, `RestrictionColimit.lean` and `isColimit_finiteLayerCocone`, which exist only in the unported part of the original development. Say so where they are cited, or drop the references (TechDebt §C12; deferred in PR #18). |
| S | **Stale comments in the source** — `ChangeCompat.lean` keeps a `measured` heartbeat comment above `map_subgroupCongr_eqToHom` with no budget under it (the budget went in `21e1f6e`, which removed the scoped `set_option`s that were not load-bearing), so a grep for measured budgets lands on it. The measurement comment on `Deflation.lean`'s `deflation_thirdIso_naturality_profinite_negOne` cites the `whnf` timeout by a `Deflation.lean` line number that no longer points into that declaration. In `ShapiroGlue.lean`, `homologyUnop_hom_naturality`'s `rw!` line ends in `--works`. Fix the first two with the next Lean edit to those files; the third is Edison's (`d3391ae`), so ask him before removing it. |
| M | **Defects in the dashboard's tools** — A source review (2026-09-26) found that `sweep_erw.py` misses one-line `set_option … in erw`; mangles `at h <;> tac` and continuation-line `at` clauses; renders same-line calls at stale columns; hides timeouts; checks only each swept file's own text against the `--lake-root` copy, not the modules it imports; and, in `apply` without `--include-defs`, writes a combination that was never compiled together. Its verdicts are compile-only. `generate.py`'s `find_covered_decl` skips any line that starts with `@[`, so a flag above `@[simp] lemma foo …` is attributed to the next line's first token (the flag above `standardComplexRelabelIso_hom_f` is keyed `…::(standardComplexRelabelIso` in `annotations.json`): fix the finder, then re-key that annotation. `sweep_set_options.py`'s phase A pins an error on every removed flag that covers the erroring declaration, so a flag that shares a declaration with a load-bearing one is rejected without being tried alone (§C15). `sigcheck.lean` drops private declarations and hashes `pp.all` strings, which elide; move the sweeps onto the `Expr.hash` over every constant that §C18–§C21 used, and print its coverage. Until these are fixed, re-test every sweep verdict with the flag-on `with_implicit` check (TechDebt Part II §8, §14). |
| M | **Fix queue still ordered by the import-graph blast radius** — The blast radius counts importing modules, which says little about the declarations that actually use a flagged one (`AFTK.md` §4.3), and many flagged declarations are leaves. A batched `lake exe aftk rdeps module CFT --stdin --jsonl` answers every flagged declaration in seconds: add it to `generate.py` as an optional pass cached by commit, with a leaf badge, and read each row's `status` (`AFTK.md` §6.1). aftk's finding `key` could also replace `module::option=value::decl` as the annotation identity. Lower priority: run `sweep_set_options.py` on aftk's warm workers (`AFTK.md` §6.4), keeping the cold path for the timing gate and the checks of `AFTK.md` §7.1–§7.3. |
| M | **Debt the scanner cannot see** — `generate.py` counts `set_option`, `erw`, `change` and `sorry`. It does not see the seams that replaced flags: `attribute [local implicit_reducible]` on Mathlib definitions (`CategoryTheory.ihom`/`Rep.ihom` in `DimensionShift`, still untagged upstream, TechDebt Part IV M10–M11; `ConnectData` in `FiniteRepZeroModelTate`; `HomologicalComplex.single` in `ChainComplexConnectHomotopy`; the file-level and section tags in `ShapiroGlue` and `Shapiro`), or the `rw!` in `homologyUnop_hom_naturality`. Nor does it see the defeq abuse TechDebt §C18, §C20 and §C21 listed next to their edits: a `have` that restates an equation up to defeq (`hL := rfl` in `isoExt_inv_naturality_general`, passed as an argument; the restated `hSh` in `corSh_comm_δ` and `hDG`/`hDH` in `Transfer`, consumed by `rw`/`erw`), and closers that need default transparency (`exact`, `rfl`, `fin_cases … rfl`; the terminal `rfl` of `groupCohomologyIso_barResolution_hom`). Count the syntactic forms in the generator, and give the rest a soft class or annotations, so they stop living only in the log. |
| L | **Module-system narrowing layer (deferred from the mechanical baseline)** — The `modulesystem/mechanical-baseline` migration (TechDebt §C25) put every CFT module on Lean's module system but did so at a *maximally permissive* baseline: a blanket `@[expose] public section` in 1053+ files, 269 de-privatisations across 199 files (≥16 renamed with a module-path suffix to avoid global-name collisions once public, e.g. `coeffM → coeffMFiniteLayer`), and brittle elaboration-order workarounds that `@[expose]` forced (explicit-`show` eqToHom ×16, default-transparency `; rfl` ×6, `(n := r)` scalar pins ×4, one `_proof_N` term-mode conversion). Upstream idiom exposes only the signatures downstream bodies need and keeps proof-only decls private. Narrowing: replace the blanket `@[expose]` with per-decl `@[expose]`/`public`; re-scope the de-privatised decls (private where their bodies need not be public, stable public names where they do); retire the workarounds once the blanket expose is gone. None of this is visible to `generate.py`. |
