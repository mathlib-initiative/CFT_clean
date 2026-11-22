# CFT_clean — technical debt: playbook, ledger, and log

**Status: living document.** This file records *how we work and what we have learned*. It does
**not** track current state — [`dashboard/SUMMARY.md`](dashboard/SUMMARY.md) is the single live
tracker, and it is generated.

| part | what it is | how it changes |
|---|---|---|
| **I. Playbook** | how we handle technical debt here | *curated* — sharpen rules in place, don't append |
| **II. Field notes** | Lean/Mathlib techniques that cost us something to learn | grouped by topic; add where it fits |
| **III. Log** | what we actually did — every campaign, every failure | *append-only*, newest last |
| **IV. Mathlib TODOs** | the Mathlib changes this repo wants: the exact change, where it goes, what it retires here | *curated* — update an entry when its PR opens or lands; live status is in `roadmap.json` |

Last updated: **2026-10-15** (Lean `v4.35.0`, Mathlib `b5d0cc06b3` master; latest entries: master-HEAD bump + deprecation cleanup (§B6: `56a005855e`→`b5d0cc06b3`; #48 bump merged to main with 4 API-drift fixes and 7 deferred deprecation warnings; this PR clears all 7 — `isPGroup'`→`isPGroup` ×4, import `Separation.Profinite`→`Regular` ×2, `nhds_basis_clopen`→`nhds_basis_isClopen` (+typeChanged, destructuring flipped); strict-debt-neutral, green 5281 jobs, branch `polish/master-bump-deprecations`, **HELD** for review), stable bump `v4.35.0-rc3`→`v4.35.0` (§B5: Families A/C/F/G; −5 `implicit_reducible` seams native-ized upstream — incl. the §G4 `shortComplexFunctor'` seam the §G track installed by hand; strict-debt-neutral, green 5279 jobs), post-port debt sweep opens (§G1: `HomologyBarResolutionBridge`, first manual upstream-prep debt PR — **ledger-only**: no honest reduction (one `rw→exact` candidate was *hiding*, caught by the `with_reducible` test), all 6 flags annotated + re-homed, tree-wide unannotated 594→588; the hiding-trap honesty test sharpened into §F40 and Part II §8; §G2: `Cup/Compat` (PR #44, first honest reduction — one dead flag deleted); §G3: `ShortComplex/ModuleCat` (first bottom-up Level-0 target — **genuine 2-flag reduction** via Edison's `attribute [local implicit_reducible] moduleCatLeftHomologyData in` seam: both `respectTransparency` flags retired by folding the terminal lemma into `rw` under a local Lean-stdlib transparency attribute strictly weaker than the flag; gate-confirmed 2 HONEST/floor=reducible+implicit-seam; stacking on §G2/#44, `respectTransparency` 575→573, `set_options` 770→768 (merged tree). Two earlier drafts were reversed first — a byte-identical deletion that was *hiding*, then a "clean-removal impossible" verdict that had missed the `implicit_reducible` rung); §G4: three more Level-0 modules (`HomologicalComplex`, `CorestrictionBar`, `ShapiroGlueHomology`) — the seam **generalizes**: 3 more seams + 1 dead flag across 4 distinct carriers, 4 gate-confirmed HONEST, `respectTransparency` 573→569, `set_options` 768→764 (**merged PR #46**); §G5: `Tate.lean` — the seam retires 2 more **and** the first proven **genuine-default** keeps (2 flags whose removal breaks `rw`-keying / functor-`.obj` `(by rfl)` bridges — kept + annotated, not hidden), `respectTransparency` 569→567, `set_options` 764→762; multi-line gate carry now implemented+regression-validated (branch `debt/g5-l0-seams`, HELD for review)), module-system mechanical baseline (§C25; its new traps D–F in Part II §8), slab 20 closed (§P20; its lessons sharpened into Part I §3, Part II §8, §13, §15, §20), slab 19 closed (§P19; its lessons sharpened into Part II §8, §13, §16, §20), slab 18 closed (§P18, §F45; its lessons sharpened into Part II §8, §16, §20), slab 17 closed (§P17, §F44; its lessons sharpened into Part II §8, §20, §21, §22), slab 16 closed (§P16, §F43; its lessons sharpened into Part II §8, §20, §21, §F40), slab 15 closed (§P15; its lessons sharpened into Part I §3, §9, Part II §8, §10, §12, §13, §15, §20, §F42), slab 14 closed (§P14, §F42; its lessons sharpened into Part I §3, §4, Part II §8, §13, §20, §21), slab 13 closed (§P13, §F41; its lessons sharpened into Part II §8, §12, §13, §17, §20, §21), idle-slot debt reduction (§F40, Edison), slab 12 closed (§P12, §F39; its lessons sharpened into Part I §9, Part II §8, §10, §13, §16, §20, §21), slab 11 closed (§P11; its lessons sharpened into Part II §8, §10, §20, §21), the sorry campaign
(§C24: all four licensed sorries proved; Part II §22, §20; Part IV M45–M48), the sorry gate (§D),
§F33, slab 10 closed (§P10; its lessons sharpened into Part I §3, Part II §8, §13, §17, §20, §21), slab 9 closed (§P9, §F37; its lessons sharpened into Part I §9, Part II §8, §12, §13, §16, §20, §21), slab 8 closed (§P8, §F36; its lessons sharpened into Part II §8, §12, §20, §21), slab 7 closed (§P7; its lessons sharpened into Part II §8, §13, §16, §20, §21), slab 6 closed (§P6, §F35; its lessons sharpened into Part I §4, Part II §8, §12, §13, §20, §21), slab 5 closed (§P5, §F34; its lessons sharpened into Part II §8, §13, §20, §21), slab 4 closed
(§P4; its lessons sharpened into Part I §6A.6, Part II §8, §10, §12, §13, §20, §21), slab 3 closed
(§P3; its lessons sharpened into Part II §8, §10, §20, §21), slab 2 closed
(§P2 final numbers; fix-4/-5 lessons in Part II §8, §20), slab 2 re-measured
(§P2; the slab-2 fix lessons in Part II §8, §20), slab 2
(§P2, §F31–§F32; sharpened Part I §6A.10, Part II §8, §10, §20, §21). Before that, day one
of the `cft` → `CFT_clean` port, slab 1 (§P1): Part I §6A.10, Part II §20 (measuring seams), §21
(porting against an upstreamed API), the §8 wrapper licence, failures §F24–§F30. Before that,
2026-09-28: the kernel cost won back, §C21, Part I §6A/§6B, Part II §18/§19, backfilled §A2, §B4,
§C22, §C23, §F17–§F23, and Part IV's Mathlib TODOs harvested from PR #19).

**What earns a place here.** Only things that would change what someone does next time: a rule,
a trap, a measured cost, a method that worked, a failure and the rule taken from it. Not a diary
of actions — the git log already records those. If an entry cannot be read as "next time, do X"
or "next time, watch for Y", it belongs in a commit message instead.

**Division of labour — one source of truth per kind of fact.**

| question | answered by | kind |
|---|---|---|
| *Where are we? What should I do next?* | **[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md)** — the live tracker (`index.html` is its interactive twin) | **generated** by `python3 dashboard/generate.py` |
| *Why does this particular item exist, and how do I remove it?* | `dashboard/annotations.json` | hand-curated, keyed `module::option=value::decl` (survives line drift) |
| *Which declarations are pure aliases? What is exempt? What is still open?* | `dashboard/roadmap.json` → rendered into SUMMARY.md | hand-curated judgement; **counts are recomputed, never stored** |
| *How do we work? What have we learned? What went wrong before?* | **this file** | hand-written |
| *Which Mathlib PRs do we want, and what goes in each?* | **this file, Part IV** (content); `roadmap.json` open items (status) | hand-written, dated |

**Never hand-copy a generated number into this file.** Its ancestor `BUMP_SET_OPTIONS.md`
*was* the live tracker (before the dashboard existed) and this file inherited that habit; the
duplicated counts drifted within a day. That job now belongs to the generator alone.
This file supersedes `BUMP_SET_OPTIONS.md` (migrated 2026-08-17).

---

# Part I — Playbook

## 1. Principles

1. **Green first, clean second.** Port verbatim → green baseline → bump → clean, in that order.
   This is not bookkeeping: the 2026-08 bump made 6 of 7 file-level `maxHeartbeats` obsolete and
   let 5 transparency flags be deleted outright. Cleaning before bumping redoes that work.
   Carve the port out cheaply:
   - **Keep module paths unchanged, in a separate repository** (`CFT.Foundations.*`), so no
     import line changes at any stage. An in-repo copy under a new prefix
     (`CFT/FoundationsClean/`) was tried first and abandoned: it meant rewriting 312 import
     lines on the way out and again on the way back.
   - **Scope the port by its import closure,** not by directory: 155 modules, not the 138 in
     `Foundations/`.
   - **Know when the baseline stops answering.** The verbatim baseline answers "was it already
     broken?" only until cleanup changes real signatures, as the 2026-08-16 `Fintype` → `Finite`
     weakenings did. From then on, say in the commit and the PR that the port is no longer
     verbatim, and triage bump breakage against the last green commit.
2. **Make debt visible before paying it.** An amorphous "improve things" effort stalls; a priced,
   dependency-ordered queue does not. That is what the dashboard is for.
3. **Everything tracked here exists to be removed.** It is scaffolding from the port and the bump,
   not fixes. The exceptions are documented as exceptions (measured heartbeat budgets, the two
   deliberate `sorry`s).
4. **Fix bottom-up by dependency level.** `set_option` does not propagate through `import`, but
   the *pathology* originates in upstream definitions and downstream files re-suffer it. Fixing
   the root — restructure the def, add a reducibility seam or a `@[simp]` coefficient lemma — is
   what makes downstream flags droppable. For a `respectTransparency` flag the seam is concrete:
   the flag marks a plain `def` of ours sitting between two spellings of one object, and
   `@[implicit_reducible]` on that `def` removes the need (Part II §8). Try it before keeping,
   narrowing or adding any flag. The way to find the `def` is to strip every flag, compile once,
   and run leave-one-out over candidate tags. `attribute [local implicit_reducible]` on a Mathlib
   `def` is the fallback, for statements that genuinely mix two Mathlib spellings. In §C16, five
   global and three local tags replaced all 17 flags of one file. Level 0 = imports no
   debt-carrying file.
5. **Blast radius breaks ties** within a level. High blast first: those removals cascade. Measure
   it per declaration, not per file. The dashboard's import-graph figure correlated only 0.30
   with aftk's count of declarations that actually use a flagged declaration, and 64 of 404
   flagged declarations had no dependents at all (AFTK.md §4.3, 2026-08-25). Use
   `lake exe aftk rdeps module CFT --stdin --jsonl` and name the root module: a sub-module sees
   only its own import closure. Read each row's `status`. In the measured run 36 of 460 names
   came back `unresolved`, and the batch exits nonzero unless `--allow-partial` is passed, so a
   script that treats a nonzero exit as failure drops the whole batch. Zero-dependent *leaf*
   debt is its own queue: removing it cannot break anything downstream.
6. **Bundle removals by root cause, not by file.** One PR that installs a seam lemma and drops the
   15 flags it unblocks tells a reviewable story; 15 scattered one-flag PRs do not.
7. **Prefer deletion by upstreaming.** Mathlib PR #41144 was the single most effective cleanup in
   this repo's history: 808 lines of `Inflation.lean` became a ~250-line adapter, and the
   maintenance burden moved upstream. Debt that leaves the repo can never come back.
   "Upstream" means what Mathlib itself should change so that our problem becomes easy *and*
   other users benefit (Edison, 2026-08-31). It does not mean where to stage our lemmas. Rank
   candidates by leverage for us × general appeal × review cost.
   - **Prefer PRs that remove a class of problems:** an API that stops at degree 1
     (δ-representatives existed only for degrees 0 and 1), a missing nine lemma, an untagged
     `def` behind `@[backward_defeq]` simps lemmas (§C23). They beat a PR of our one theorem.
   - **Propose the fully general version** (abelian-categorical anticommutativity) as a draft
     for discussion rather than building it alone.
   - **Before proposing a reducibility change, read the area's history** (§C9). The `Rep.of`
     object wrappers are `abbrev`s by design (#22651). Edison's #41054 seals the map and keeps
     the object an `abbrev`; #41057 and #42894 tag the functors and leave the objects alone. The
     maintainers' stated criterion (#42721, #42730, as read in the 2026-08-30 design-history
     review) is to *upgrade* a `def` that many things must unfold, and never to downgrade an
     `abbrev`.
8. **Extract a `have` into a lemma when it does not mention the local structure — and state every
   lemma at its natural generality.** A `have` inside a proof is invisible to the rest of the repo
   and cannot be searched, reused, or generalized. Hoisting it forces two useful questions — *does
   Mathlib already have this?* and *what is its natural generality?* — and the answers often
   improve the statement: four ℕ-indexed degree-`0` `have`s about resolutions became one lemma
   valid in **any complex shape and any degree**, once the search showed why (Part II §13, Part
   III §C5). The second question applies to every declaration, not only hoisted ones. Edison's
   standing rule is "most general assumptions": the weakest typeclasses and independent universes
   that compile, with specialisation (`k := ℤ`, `V := QZMod`) only at the consumer. Find that
   boundary by compiling, not by reading. Run a whole-file probe with `[CommRing k]` replaced by
   `[Ring k]` (or `[Group G]` by `[Monoid G]`): each failure names the Mathlib instance that forces
   the stronger class. Split sections at the boundary, and use `#lint only unusedArguments` to
   catch dead hypotheses (Part II §16). A coefficient ring fixed at ℤ is the costliest
   over-specialisation, because `Rep ℤ` carries an instance diamond (§C16).
   Before proving a generalised statement, try to refute it with a compiled counterexample. The
   first Noetherian draft of "Tate cohomology is finite" was false (`R = (ZMod 2)[X]`, `G` of
   order 2 acting trivially, `Ĥ⁰` infinite), and a second counterexample showed that
   `[IsNoetherianRing R]` is needed too (§C17). After every weakening pass, run a separate
   generality audit; each round found more (`[Ring k] [Monoid G]` for the `I_G` chain,
   `Module.Projective` for `Free`, `[Finite (K ⧸ N)]` for `[Finite K]`). The recorded reasons
   for keeping a class were often right in conclusion but wrong in detail.
9. **Bump small and often.** The 1406-commit jump cost 127 errors partly because deprecation
   windows had closed and refactors had compounded. From a green tree, frequent small bumps stay
   boring.
10. **One source of truth per fact; never duplicate a derivable one.** If a number can be computed
   from the tree, it belongs in the generator's output and nowhere else — a hand-copy is a second
   source that will disagree with the first (Part III §F6). Prose should link to derived facts, not
   restate them.
11. **Generated files are code: keep them deterministic, and never let them drop a row in
    silence.** Output committed to the repo must be a pure function of its inputs — sort with
    total keys, never rely on set or hash order — or every regeneration produces a spurious diff
    and reviewers stop reading them (Part III §F7). Verify by running twice under different
    `PYTHONHASHSEED` values. Equally: when the generator *cannot* compute something (a milestone
    commit missing from a shallow clone, a file it failed to parse), it must say so in the output
    and in the artefact. A silently shortened table is indistinguishable from a shorter history.
12. **Derive history, don't store it.** Counts at past milestones are recomputed from each
    commit's tree rather than written down, because the scanner itself keeps improving: two
    scanner bugs this project (prose containing `/-`, and `set_option … in -- comment`) each
    hid real occurrences. Stored numbers would have frozen those bugs into the record and put a
    fake step in the trend at the moment each was fixed. Recomputing means one fix corrects the
    whole history at once, and every number in the table is comparable to every other.
    Recompute in one unit, too. Converting file-level flags to scoped ones raised the
    `set_option` line count from 231 to 590 while the debt fell, and "+359 vs baseline" read as
    a 2.5× regression. The `erw` count switched from per call to per rewrite halfway through
    (§C10). When the unit changes, recompute every row under the new rule. Headline a shape
    metric ("0 file-level") until the trend is comparable again, and never quote a delta across
    the change.
13. **Judge a removal under the build's options and by its exported signatures — never by exit
    code alone.** Two blind spots each produced a green per-file check and a broken tree (Part III
    §F10): `lake env lean` does **not** apply the lakefile's `[leanOptions]`, so a file elaborated
    that way runs at a different synth depth with the Mathlib linter set *off*; and a declaration
    can compile without its flag while its *statement* elaborates differently, which only a
    downstream file notices. The sweep tool (Part II §14) passes the options explicitly and hashes
    every declaration's `pp.all` type before and after; a removal that changes a hash is rejected
    even though the file compiles.

    **A third blind spot: the removal compiles because something else now does its work.** A
    `change`, `show` or `erw` is a *visible* definitional-unfolding step. Delete it (or weaken
    `erw` to `rw`) and the proof may still compile. The reason can be that a later
    `exact`/`rfl`/`refine`/`apply` now unfolds plain definitions at default transparency. Inside
    a declaration flagged `respectTransparency false`, the reason can also be that the flag now
    does it. Edison's standard (§C18): that hides the debt, it does not remove it. A removal
    counts only if it passes the absorber test (Part II §8). If it would need a repair, such as a
    new `exact`, a `have` restating an equation up to defeq and then used by `rw`, or a type
    ascription, the debt stays. In §C18 this rejected 65 of 121 candidates that all compiled.

    Under this standard even cosmetic touch-ups are repairs. Two consecutive `rw` lines left by
    a demotion are not merged, and a comment that still describes a demoted `erw` is left for
    Edison to edit. Four things are his decision and are listed as taste notes, not failures:
    - a local tag that is load-bearing only for the `with_implicit` test, not for compilation;
    - reverse equation-lemma rewrites (`rw [← conjEndo]`, `← Quotient.mk`);
    - `unfold`s;
    - one-line `rw […]; erw […]` splits.

    A deleted `show` that had raised `unusedTactic` ("does nothing") was a pure restatement and
    is clean.
14. **Stage under the open PR's names: search Mathlib's open PRs before writing a ForMathlib
    twin.** The staging rule (Part III §D) only pays off if the names are Mathlib's; a twin
    staged under our own names against an open PR breaks the "delete on the bump" guarantee and
    would be a competing PR against a collaborator. The continuous-inflation rewrite (§C12)
    staged twins of the discrete `quotientToInvariants` family and had to be re-staged the same
    day under #41545's `relInvariants`, `relInvariantsFunctor`, `inflιapp`, `QuotientTopGroup.mk`.
    Run `gh pr list --repo leanprover-community/mathlib4 --state open --search "<keywords>"` first,
    read the PR's dependency chain (#41545 sits on #41539, which renames `map` → `resMap`), stage
    verbatim with the PR's header, and give our own names only to what is genuinely absent
    upstream — shaped like Mathlib's (`QuotientTopGroup.map`, not `quotQuotHom`).
    A staged file is Mathlib quality in names, generality, idiom and proof, and has a real local
    consumer. A staged item that loses its last consumer is deleted; git keeps it.
    - **Names.** An `∃`-conclusion takes `exists_`. Names are statement-shaped (not
      `sign_chase`). `_comp_` means composition, not a commuting square. Multiplicative forms
      come first, with `@[to_additive]`. Use the target file's variable letters (§C11).
    - **Lint.** Run `#lint in <Module>` before a PR. A twin named after a discrete lemma can
      fail `defsWithUnderscore`: the discrete original passes only because it is grandfathered
      in `scripts/nolints.json`, and nothing new can be added there.
    - **Search.** Search drafts and WIP PRs too, not only open ones: Joël Riou's #25848 and
      #32840 touch the tagging we want. Coordinate with their authors.
    - **Verbatim copies.** A file staged verbatim from a PR lists every deviation in its module
      doc (header syntax, dropped simp arguments, trimmed imports). It extends the Authors line
      once it holds our content.
    - **PR drafts.** A draft made from staged files strips the CFT headers and accounts for
      paste mechanics: a target section that already `include`s `hX` doubles it. It never
      mentions this repository.
    - **MWEs.** An MWE imports only Mathlib and runs both ways against the pin: as is, and with
      the change emulated by an attribute line. It shows the errors before and a clean compile
      after, and warns when downstream hand-written bridges will stop compiling.
15. **Learn a reference's setup, not its proofs.** When pointed at another formalisation
    (CupProduct's anticommutativity file, §C11; rmhi/ctsToDiscrete's inflation, §C12), take the
    object construction and the statement shape and rebuild the proofs to this repo's standard.
    Its proofs carry its debt (both references needed `respectTransparency` flags); its setup
    carries the insight (build the finite layer from the topological module itself, with the
    subspace topology, and the ~40 lines of `letI`/`haveI` re-topologising disappear).
    Clone the reference and grep it exhaustively rather than sampling. `MonoidalClosed`/
    `Rep.ihom` appeared only under its `obsolete/`: it had tried our approach and abandoned it.
    Check its options for hidden debt (`warn.sorry = false` silenced kbuzzard's `sorry`'d
    restricted Tate isos), and note its toolchain and Mathlib pin. Do not copy statement-level
    choices literally: `{R G : Type u}` would have broken every `{k G : Type*}` consumer
    (§C15). Compare debt by density, not count. On 2026-08-19 there were 5.9
    `respectTransparency` flags per kloc here against the reference's 7.1, so the flag is
    endemic to post-bump Mathlib rather than a sign of worse proofs.
16. **A flag is a spelling problem, not a hard proof — so give each object one spelling.**
    `maxHeartbeats` on `finiteLayerSystemCont` (a `Functor` structure instance) meant the object
    was built from the wrong side; the rewrite removed it, and the two ways of reintroducing it were
    both spellings — a postponed `OpenNormalSubgroup → Subgroup` coercion and an unpinned carrier
    universe (Part II §8). Before raising a budget on a `def`, print the profiler tree and look
    for `?m` where a coercion or a universe should be. Transparency flags, `erw` and `change` work
    the same way. In `DimensionShift.lean` (§C16), 13 of 18 flags sat on statements about the
    `k`-linear dual, which the file spelled four ways: `ZDual M`, `(kLinearDualFunctor k G).obj
    (op M)`, `(internalHom.flip.obj V).obj (op M)` and `(Rep.ihom M).obj V`. A named `abbrev` for
    one of them (`ZDual`) did not unify anything; it added a fifth seam. Use the spelling that the
    API's maps produce (`(MonoidalClosed.pre f).app V` lands in `(ihom M).obj V`), state everything
    in it, and let another spelling appear only in a one-line corollary closed by the bare term.
    Where two Mathlib APIs force two spellings (`pre` lands in `ihom`, Induced's `ihomIndLeftIso`
    in `Rep.ihom`), the seam is one `attribute [local implicit_reducible]` line, not a flag per
    lemma.
    The same holds one level up, for *constructions*. Debt clusters where two constructions of
    one object are maintained and reconciled: on 2026-08-19, `Corestriction.lean`, one
    construction, had no flags, while `CorestrictionResolution.lean`, the second, had seven.
    Treat flags and `erw` there as symptoms of the duplicate presentation, and consider retiring
    the construction the specification never asked for. Before calling a large cluster
    gold-plating, read the blueprint's Build/Reuse remark for it. Corestriction's asked only for
    the explicit cochain map, while Lemma 1.19 genuinely needs an explicit complete resolution.
17. **Rebuild functor first, but keep the object-level names.** When a family of maps becomes a
    natural transformation `NT`, keep each old name as `abbrev old … A := (NT …).app A` (same
    statement, `rfl` to the old body) and prove the old naturality lemma as `NT.naturality`, so
    consumers change nothing. Rewriting with an `abbrev` now exposes `(NT …).app A` instead of
    the old body, so add an `old_eq` `rfl` lemma wherever a consumer does `rw [old]`
    (`kerInflationShiftFunctorChange_eq`, Part III §C14). Exception: if the old map is more
    universe-polymorphic than the functors (`indChange` takes any `Rep.{w} k G`, `indFunctor` only
    `Rep.{u}`), the `abbrev` pins the universe and the old statement is lost. Keep the old `def`
    and give the natural transformation `app A := old A` instead. When comparing old and new
    statements, hold the old universe parameters rigid; collapsing them to one `u` hides this.
18. **Content survives; names may move, visibly.** CFT_clean need not stay API-compatible with
    the original development (`/home/edison/cft`). Renames, duplicate deletions and
    functor-first restructures are fine, without deprecated aliases or `.app` shims,
    **provided every piece of mathematical content survives and each change is recorded old →
    new → why** in the campaign's Part III entry (§C14–§C16 are the model tables). Three
    consequences:
    - *Unused here is not dead.* This repo is a Foundations-only extraction.
      `InflationRestrictionGroupChange.lean` had no consumer in CFT_clean and 562 transitive
      importers in the original. Before deleting or renaming anything public, check its users
      there with a targeted, read-only read, and say that it widens the usual scope. The names
      those consumers call are the specification. Replay their call shapes in probes instead of
      porting hundreds of modules (§C14, §C16).
    - *Deletions are visible.* Point unused content out to Edison; never delete it silently, not
      even a private wrapper (§C17's `finite_of_fg_of_nsmul_eq_zero` went without a word).
      Whatever goes by decision is listed in a "deleted by decision" table, with the commit to
      recover it from. A zero-edit shim (`abbrev old := new _ QZMod`, plus `old_eq := rfl`)
      keeps an unported consumer compiling.
    - *A definition's body is Edison's call, case by case.* Proofs change freely under
      principle 13's standard. A `def`'s value changes only with his approval, and then only its
      value hash may move (§C21's `extδ`).

- **A `sorry` is a task, never a hole** (Edison, 2026-09-30; ff-core's convention). A proof that cannot
  be finished is written `sorry -- proof: <task-id>`, with the fill task filed as a NEW file in the same
  contribution (open, `depends_on: []`, naming the module, a description a fresh worker can act on).
  `scripts/sorry_check.py --check` enforces it against the merge base and every slab finalize blocks
  until `--tracked-json` prints `[]`. Licensed `cited` sorries are frozen: the only edit is
  `--discharge MODULE TAG` once the proof lands. `admit`/`stop`/`sorryAx`/`!sorry`, `axiom` anywhere
  on a line, a symlink under `CFT/` and a `{` inside a string literal fail the census (§20, §D). Since
  2026-10-01 the tree has no sorry at all (§C24).

## 2. The campaign loop

A cleanup round runs the same way every time:

1. **Census first, and distrust it.** Strip comments before counting users; a naive `grep` finds
   phantom users (`cochainComplex` looked like it had ~25 — it had **0**; every hit was
   `.cochainComplex`, an unrelated Mathlib field) and misses real ones (two file-level flags were
   invisible because docstring prose contained `/-`).
   Match file paths by exact path, and names by their qualified form. A suffix match on
   `ChangeOfGroup.lean` also caught `TateChangeOfGroup.lean` and two more files, and put a wrong
   count into a PR body. A bare `comp_left` grep found only Mathlib's `Surjective.comp_left`,
   `Injective.comp_left` and `Arrow.comp_left`. From time to time, cross-check the regex scanner
   against a semantic one (`aftk tech-debt`, AFTK.md §4.2). They agreed at position level only
   after each side's one bug was fixed, and ours had hidden two flags from every count.
2. **Pick the target by level, then blast radius** (Part I §4–5), or by cheapness when scouting.
3. **Let the compiler decide, not a heuristic.** The scoping conversion worked because each step
   was: remove, rebuild that module, re-add only where the compiler objects, iterate to
   convergence. A heuristic guess about which declarations "probably need" a flag would have been
   both wrong and unfalsifiable.
4. **Validate the tool on one case before running it on 84.** See Part III §F2: 25 of 36 "hard
   cases" in the scoping conversion were a bug in my insertion walker, not hard mathematics. Any
   code that reads Lean structure (a walker, a scanner, a sweep, a harness) first passes the
   repo's standard nasty sample:
   - a docstring ending `-- blueprint.tex … -/` (Part II §9 trap 2);
   - a docstring *line* that starts with a tactic keyword ("change of resolution…", §F15);
   - `/-` inside prose (§9 trap 4);
   - a comment line between a docstring and its declaration;
   - a copyright header before the imports;
   - a one-line `set_option … in rw […]`;
   - one input it must reject (§F11).

   Scan tokens with the repo's comment masker (`dashboard/generate.py`), never raw lines. A trap
   that concerns tooling is guarded *in the tool*, at the line it governs, with a comment citing
   §9 (§F8). Copying an existing walker counts as writing one (§F14). Sanity-check graph tools
   the same way: an import closure memoised under a cycle guard silently returned all-zero
   downstream counts until it was checked against `grep -rln '^import …'`.
   Next time you change a gate extractor, run the old and the new function side by side over the whole tree at two
   revisions (HEAD and `port-source`) and paste the counts: equal counts are the proof that no statement check moved
   (`port-gate-sigitems-docstring`).
5. **Verify cold** (Part I §4), then update the ledger, regenerate the dashboard, and log the
   round in Part III.

## 3. Safety rules for bulk edits

Earned the hard way (Part III §F1 — a transform that commented out ~7,300 lines).

1. **Never write a text transform whose output feeds its own input condition.** Iterate over a
   frozen copy of the input; evaluate every condition against the original text.
2. **Snapshot before any bulk rewrite of uncommitted work, and before discarding any tree that
   holds some** (`tar czf` to the home disk, a commit, a branch or a copy under `.lake/`; never only a `/tmp`
   patch, and record where it is, §A2). Not `git stash`: it is shared by every worktree of a clone, saves nothing
   with only untracked changes, and `apply` can pick up another worktree's stash (`port-profinitecup-l41-1`). Run
   `git status` before `git show port-source:… > file`: it overwrites a killed session's uncommitted work
   (`port-profinitecup-l35-1`). Git is only a safety net for work that is already in it. Better
   still, do experimental work where the owner's tree cannot be touched: a separate clone (§C16
   used `/home/edison/.cache/cft-dual`). In delegated work, every command names that clone by
   absolute path, because an agent's shell starts in the owner's repo and returns there between
   calls.
   Probe files live outside the clone: `lake env lean --root=<scratch> <scratch>/Probe.lean`
   compiles against the clone's oleans without leaving untracked files. Parallel agents each get
   their own scratch directory. A claim that a tree is clean names the tree and comes from
   `git -C <tree> status --short` run on its own, never from output that also covers another tree
   (Part III §F12).

   The clone must not share mutable state with the owner's tree.
   - **Never symlink `.lake/packages`** into a worktree whose manifest differs. Lake checked the
     shared Mathlib out at the other commit and rebuilt about 550 Mathlib modules over the
     owner's cache (§F19). Use `git clone --shared` with its own `.lake`, then
     `lake exe cache get`, and confirm with `lake build --no-build Mathlib` that nothing will be
     built from source.
   - **Never switch the owner's working tree under him.** While a bump PR was open, switching
     his tree to `main` moved it to the pre-bump toolchain and manifest, and the next
     `lake build` rebuilt Mathlib over his oleans (§F19). Which branch new work lands on is his
     call: he has asked for bumps directly on an open PR's branch (2026-08-30, 2026-09-26) and
     once for a fresh branch (2026-09-14). When he does not say, cut a fresh branch from
     `origin/main`. Either way the work happens in the build clone and is fetched across, and
     his working tree never changes branch, manifest or toolchain under him.
   - **Before deleting an experiment clone,** check each local branch tip against the owner's
     object store, and save anything missing as a verified `git bundle`.
3. **For a handful of known sites, edit them individually.** A global sweep to fix 3 lines is a
   bad trade — the sweep, not the sites, is where the risk is. This rule has now been broken twice,
   both times on a "tidy-up" that looked purely cosmetic (Part III §F1, §F9). Cosmetic is a
   property of the *intent*, never of the transform.
4. **Know which constructs are idempotent before collapsing them.** `simp`/`dsimp`/`unfold` lists
   are sets; `rw`/`erw` lists are sequences where repetition is meaningful.
5. **Validate a bulk repair against one known-good example and require an exact match** before
   letting it touch anything else.
6. **Verify by census, not by green build.** A build can pass while code has silently vanished;
   compare per-file declaration counts against a known-good baseline. Census the file list too: the agent `bash` tool
   runs `sh` (no brace expansion, no `$'\t'`): `touch CFT/X/{A,B}.lean` created one file named `{A,B}.lean`, `git add -A`
   committed it and the gate rejected it as a new module — loop over names, read `git status --short` before committing
   (`port-profinitecohomology-l23-1`).
   The same `sh` has no `time` keyword either: bracket the command with `date +%s` before and after instead
   (`port-slab-11-finalize`).
7. **Prefer a mechanical pass + compiler adjudication over agent-per-file edits.** One careful
   scripted rename that the compiler checks is more reliable than N independent editors.
8. **Anchor every scripted edit on the construct it governs, never on a line number, a first
   match, a backwards walk or a substring.** Lean proofs repeat shapes, so each of these picked
   a different, working site, which the compiler then accepted in its broken form:
   - A script walked back from an error line to the nearest `rw [` and turned a working rewrite
     into `erw` (IhomShortExact 1 → 8 errors; §F18).
   - A first-match edit deleted a legitimate `omit [Fintype G] in` at line 84 instead of the
     intended one at 116, and the next pass compounded it. Identify a repeated line by the
     declaration it governs.
   - A replacement keyed on `rfl` also matched `with_unfolding_all rfl`. Match whole tactic
     tokens.
   - A splice anchor `end groupCohomology` matched a docstring that mentioned it.
   - Line-anchored `omit` regexes missed an `omit` on the `-/` line, one after a `--` comment,
     multi-line `omit` blocks and mixed lists (`omit [Finite G] hS in`). Parse binder lists
     instead.
   - Byte-mode text tools fail silently on Lean's Unicode identifiers: `perl -pi 's/…tateδ\b/…/'`
     matched nothing (byte-mode perl sees `δ` as two non-`\w` bytes, so `\b` is not where the word
     ends), and `awk length` counted bytes, flagging ~40 lines with `≫`/`ℤ` that the 100-char linter
     accepts. Rename with `sed` in a UTF-8 locale or `perl -CSD -Mutf8` (`-CSD` alone still matches
     bytes), and measure width with `python3 … len(l) > 100` (`port-classformations-l05-1`,
     `port-duality-l07-1`).
   - Watch for a rename that lengthens a token (`fixedRep` → `Rep.quotientToInvariants`) pushing lines past 100
     chars (§12's "long lines after a rename" row): a paren-depth-aware wrapper (split at the last space ≤ col 99
     inside an open bracket, continuation +4) fixed ~35 lines mechanically; hand-check the few ugly splits
     (`port-classformations-l12-3`).
   - A `"  haveI :="` substring replace for the `haveILetI` linter also hit the 4-space `haveI` inside
     theorem *statements*; `sigdiff` flagged a signature change and cost a full gate run. Anchor the
     `haveI`→`have` sweep on the linter's line:col, never on indentation (`port-profinitecohomology-l03-2`).

   When fix rounds overlap, packet line numbers are stale: check `git diff` before applying,
   and never re-apply a fix an earlier round made.
9. **Revert by diff against the baseline, aligned by position, and revert everything that did
   not land.** Content matching conflates identical lines (§F9: a file held both `rw [X]` and
   `rw [X, X]`). Diffing against the baseline commit undoes only what you introduced. During a
   repair round, put back every attempted fix that did not work. The diff then holds only
   changes that build, and each remaining error keeps its original, more legible message: an
   original `rw` failure tells a human more than a speculative `simp made no progress`. Fixes
   that did land get the same scrutiny. Once a site builds, check each accompanying change for
   necessity (a redefined `d`, a `maxHeartbeats` tried alongside a flag) and drop the ones that
   were not needed.
10. **Edit structured files structurally, then diff.**
    - `annotations.json` has two layers: the gate reads only top-level `<Module>::…` keys (indent 1), the dashboard's
      debt ledger lives under `occurrences`, and `sorry::` keys have a different shape. One pruning script missed the
      second layer and deleted the third. `json.dumps(a, indent=1, ensure_ascii=False) + "\n"` round-trips the file
      byte-exactly; insert next to the module's existing keys (the file is not globally sorted), never re-sort (it
      rewrote 14k–16k lines, `port-classformations-l44-1`, `port-debt-foundations-freetensorhomdualitynaturality-1`).
    - A stale key there reports a phantom item after the item is gone. Delete a removed flag's key in the commit that
      removes it, and when a definition's verdict flips to `tagged`, grep its name in the `needs` of `construction` rows:
      each such marker may now drop for free (one sat seven days, `port-debt-cup-diagonaldifferential-1`).
    - A JSON load/dump rewrote `roadmap.json` with a different indent, so a six-line change
      became 118+/112−.

    Read the file's structure before scripting against it, write it back in its own formatting,
    and confirm with `git diff` that exactly the intended entries changed.
11. **Work reaches the owner's tree only by a checked port.** Fixers work in clones, from
    committed history or a timestamped snapshot of the owner's WIP. The port:
    1. Snapshot the owner's full uncommitted diff and files (§C16, §C21).
    2. Check that each target file is still byte-identical (md5) to the version the edits were
       computed against, and refuse to write if anything moved. Merge files that moved with
       `git merge-file` or `git apply --3way`, never by overwriting.
    3. Test the patch against `HEAD` *without* the owner's WIP, or say what it depends on.
       §C21's `isoExt_inv_naturality_linear` failed on `HEAD` because it needed two of his
       uncommitted tags.
    4. After copying, byte-compare the tree (or its Lean-source tree hash) with the clone that
       cold-built green. The cold build then stands for the tree (§C16).
    5. Tell the owner exactly which files to reload in the editor. Saving a stale buffer
       overwrites the port, and it has happened once.

    Nothing is committed unless Edison asks (§6B). When he does, every commit you create is a
    state that has built green:
    - Do not split a verified bulk change into per-file or per-linter commits that were never
      built. The 84-file warning sweep of 2026-08-16 (1159 → 2, Part III §A; PR #2) went in
      as one commit for this reason.
    - If his WIP is in the tree, commit it first as its own byte-identical commit and confirm
      that the WIP-only tree builds (`d3391ae` did), then commit the campaign. Split files that
      mix both by staging hunks, without touching the working file, and check that the staged
      tree equals the one that cold-built green.
    - Ask before putting a co-author trailer on a commit that is purely his work.
    - Before merging `main` into a branch that carries his uncommitted work, check that the
      merge is a fast-forward and that no file he has modified is touched.
    - Lead the commit message and the PR body with what a reviewer must know: changed
      signatures, removed `_proof_N` references, any added `set_option`. Put these before any
      warning table.
    - Point out leftovers in his WIP (a stray `--works` comment) instead of editing them. List
      any helper you added during a search that the final proof no longer uses
      (`standardCochain_d`, 2026-08-19); keeping it is his call.

    If the permission layer blocks a git operation as destructive, leave that step to him.

## 4. Verification discipline

- **Only cold builds count.** `rm -rf .lake/build && lake build CFT`. Incremental builds re-emit
  diagnostics *only* for recompiled modules and under-report — this once produced "6 warnings"
  when the truth was 1159.
- **Read the log, not the exit code.** `lake build … ; echo "EXIT=$?"` makes the *shell* exit 0
  regardless. A wrapper reported success while the log said `EXIT=1`. Grep the log for `^error`
  and the final `Build completed successfully` line. In per-file `lean` output, errors print as
  `<file>:l:c: error(lean.unknownIdentifier): …`, so a pattern on `error: ` misses every error
  that carries a code (Part III §F11). Count diagnostics from `lean --json` by `severity`, or
  match `error(\([^)]*\))?:`. Before trusting any harness, feed it one input that is known to
  fail and check that it says so (§2.4).
  Pipes lie the same way. In `lake build … | grep error` the status is grep's: 0 over a failed
  build on 2026-08-19, and 1 over a green one on 2026-09-26. In CI, a `… | tee` step without
  `set -o pipefail` reports a crashed script as green (a 2026-08-30 review finding, reproduced
  under GitHub's default `bash -e`). Capture lake's own status first
  (`REAL_EXIT=$?`). A background-task notification means only that the wrapper exited: read the
  in-log `EXIT=` and the job count. Never report a count, and never push, while the build is
  still running or its full log is unread. Lake's job total moves while it is still expanding
  the graph, and a module-chain build is not the full build (§F20, §F23).
  Warnings hide the same way: a compile log's tail is the timing footer, so scan the whole log
  (`grep -E "warning|error"`), never its last lines (`port-cup-l22-1-1-2`).
- **Compare warnings with the documented target, not only with the last build.** A warning that
  arrives with a bump is inherited by every later baseline, so "identical to the previous build"
  keeps passing while the tree drifts from its stated state (the README's two `sorry` warnings).
  69 header-linter warnings arrived with the 2026-09-14 bump and were reported that day. They
  were deferred to a follow-up listed only in PR #17's body. Nothing tracked the deferral, and
  every later check compared with the previous build, so the warnings stayed for 12 days (Part
  III §F16). Record a deferred item in `dashboard/roadmap.json` on the day it is deferred
  (Maintenance protocol). After a bump, list the warnings by message and account for each one
  that is not a deliberate `sorry`.
- **Error count is not a progress measure.** During the bump it went 127 → … → 6 → 247 while
  progress was strictly monotonic: each cleared module exposes dependents that had never been
  type-checked. **Count modules permanently cleared** instead.
- **Test removals one at a time**, rebuilding just that module, so a failure attributes cleanly.
- **Re-verify after doc-only edits too** if any code changed since the last cold build.
- **One build per workspace; processes by PID.** Before a full build, check by PID that no
  other lake build is alive in that workspace. Two concurrent builds rewrite each other's
  oleans: the log then shows `failed to open file '…/X.olean'` and both "Build completed
  successfully" and "build failed" (§F20).
  - **Kill process trees, not wrappers.** Killing `timeout … lake build` leaves the lake child
    running. Killing only the `lean` children lets their parent lake spawn new ones. Kill the
    lake parent (`kill -- -<pgid>` under `setsid`) and loop until nothing remains.
  - **Match by PID or the bracket trick** (`pgrep -f '[l]ake build CFT'`). `pkill -f` with a
    pattern that appears in your own command line kills your own shell, and under tend every
    worker runs as one user and the agent processes carry the prompt text: `pkill -f seamcheck`
    killed a worker's own session and other worktrees' runs (`port-cup-l17-1`, `-classformations-l10-1-1`).
    Kill by PID after `readlink /proc/<pid>/cwd` names your worktree. `pgrep -f '^lake'`
    misses full-path binaries. `pgrep -x lake` also matches the owner's editor `lake serve`.
    Count actual `lean` processes, not wrappers.
  - **Destructive commands** take absolute paths and verify their own effect before anything
    claims a clean state (§F10). A relative `rm -rf` from the wrong directory deleted nothing
    and printed "wiped".
  - **Pass batches of Lean names NUL-delimited** (`tr '\n' '\0' | xargs -0 -r`). A prime in a
    name stops plain `xargs`, and the names after it go missing silently.
  - **Do not edit sources while a build or cold verification of the same tree runs;** queue the
    edit.
  - **Confirm an edit landed before building on it.** A rejected Write once left a build running
    on the old content.
- **Attribute with a control, not a timeline.** Before crediting a change with freeing debt or
  time, re-apply its gain in a tree that differs only by that change. The change can be a bump,
  an upstream PR, a new functor or a priority. Items that pass in both trees are dead debt
  nobody had looked for, not freed debt:
  - all 47 items "freed" after §B3 also compiled before it (§C19);
  - two `erw` removals credited to a concrete functor went through without it too (§C22).

  A proof that depends on the change (a golf) goes into the control in its pre-change form.
  After an instance-priority change, the same statement text can elaborate to different
  instances, so compile both texts in both trees. Give each oracle a positive control as well as
  a negative one: the original proof without its flag must actually fail, or time out at the
  default budget. Two results only look like evidence:
  - A check that is true by construction proves nothing. Local attributes never leak through
    `import`, so test their scoping inside the file instead.
  - A `#lint` that reports "0 errors in 0 declarations" scanned nothing.
- **A gate misfire reported by a worker is reproduced first.** Next time, run the CURRENT checker on the worker's exact
  before/after files (`git show <rev>:<file>` into the function): a stale worktree hit a trap an earlier commit had
  already fixed, and the real defect sat elsewhere in the same function (`port-gate-sigitems-docstring`).

## 5. Reviewing mechanical work

A mechanical pass that compiles is *not* verified — the compiler never reads comments, and a
rename can be locally valid but globally wrong.

- **Have the change reviewed independently, adversarially.** On the alias removal (Part III §C3) a
  multi-agent review over five dimensions found 4 dangling docstring references the build could
  never have caught, including one that had become the tautology `X = X`. Three further findings
  were refuted on verification — so *verify findings too*, and default to refuting.
- **Documentation needs judgement, never a regex.** Prose that *contrasts* an alias with the
  Mathlib name goes vacuous the moment they become the same name.
- **Anchor patterns on the thing, not on its neighbours.** My doc regex required a backtick
  immediately before the identifier, so in `` `cohomology X ⟶ cohomology A n` `` it renamed only
  the first occurrence.
- **Expect second-order fallout**: line-length limits when a name gets longer; newly-unused simp
  arguments when elaboration gets stricter (the scoping conversion exposed 80).
- **Review tools and prose, not only Lean.** Adversarial review found:
  - 19 defects in the `erw` scanner and sweep, among them the `longLine` false negatives
    (§C10);
  - 31 in the CI radar, among them a crash reported green and 6 of 7 milestones invisible;
  - 27 claims about aftk's scripts that survived refutation.

  Findings must show causation: compare with `git show HEAD:`. Pre-existing issues are refuted,
  not fixed in passing. Tables produced by a script need per-row checking. A comparator cut
  proofs at the first `-- `, so eight rows marked "rewritten" were identical, and the "why"
  column was boilerplate that was false in about a dozen rows.
- **Integrity checks before handing over any bulk diff:**
  - `set_option` lines added or removed;
  - `sorry` lines touched;
  - added lines over 100 characters;
  - local absolute paths in docstrings (the docstring agent wrote `/home/edison/cft` six
    times);
  - every changed signature, listed by name.

  Reviewers list pre-existing debt they notice next to an accepted edit as a separate follow-up
  list, and leave it untouched (§C18, §C20).

## 6. Reporting long-running work

- Long jobs need a **liveness signal that actually fires**. An armed schedule is not a working
  one. A 3-minute cron in one session never delivered a single tick (§F4). In the VSCode session
  a cron never fires at all, idle or not, and it never wakes the agent (§F13). **Do not use a
  cron for progress reports here.** Right after launching the work, arm a `Monitor`: it emits a
  line for each real event (a workflow journal entry, a build finishing) and a heartbeat every
  180 s with concrete state. Re-arm it when it expires, and stop it when the work ends. Verify the
  first tick arrives, early — don't assume. If a memory note or index line says otherwise, the
  note is stale: fix it in the same turn.
  A monitor's signals must come from *this* run:
  - one fresh log per launch (two background launches redirected to one file truncate each
    other);
  - process death as the terminal signal (a stale `ALL-DONE` line from an earlier validation
    run declared completion halfway through the real one);
  - a heartbeat whose source you have checked.

  Heartbeats here have read the wrong results folder, a log that prints only in file order, an
  old PID after a restart, and their own `pgrep` command line. They have also missed short
  compiles that finished between samples; check the lock holders. When a count stays flat, look
  at the tool's real output before assuming a stall. When the work ends or the monitor's prompt
  goes stale, retarget or stop it. Repeated "unchanged" ticks mean the agent is idling, not the
  job.
- Report the *terminal states you would act on*, not just the happy path. A watcher that greps
  only for the success marker is silent through a crash.
- State the real signal (module counts, diff size, process liveness), not "still working".
- **Debt added goes first, with a warning.** Report at the *top*, never as bookkeeping inside a
  summary: which item, which declaration, and why it was unavoidable. This applies to:
  - any new `set_option` or other compiler flag;
  - a new reducibility attribute;
  - an unusual simp configuration (`dsimp -index only`, used nowhere else in the project or
    Mathlib);
  - any rise in a tracked total that our change caused, soft `change` included.

  It applies to `backward.defeqAttrib.useBackward` even when it is the one-line fix (Part II
  §8). It also applies to a flag Mathlib itself carries on the corresponding declaration:
  mirroring it is not a reason (§C11). "I need a `set_option`" is a signal to look harder;
  Edison has removed such a flag himself and proved the statement without it (§C11). A headline
  like "no new `set_option`" also names any reducibility attribute the proof relies on. Annotate
  the item in `annotations.json`, and delete the annotation when the item goes.
- **Answer from instruments read now, not from memory.**
  - **"Is it done?"** is "not yet" until a cold build says so. Keep errors apart from warnings,
    the owner's tree apart from your own probe builds (a deliberate `EXIT=1` experiment is not
    a broken tree), and "done in the clone" apart from "landed on your branch".
  - **"Have you edited anything?"** is answered from `git status` and mtimes at that moment,
    plus every change made outside the repo (clones, PR text, memory). Every progress report
    says where the edits are.
  - **Debt counts** come from the tracker and the actual diff, broken down by kind, crediting
    the owner's own edits. A first report of §C21's removals said 5, 2 and 2, where the diff
    held 8 flags plus 2 `maxHeartbeats`, 6 `erw`, and 5 `change`/`show` plus a `calc`. A
    "before" column is the owner's actual current state, his uncommitted edits included (§C16).
  - **Unverified results.** Label an unverified agent finding a claim. A critical path computed
    from older module times is a model until a cold build confirms it. Word attributions at
    their true strength: a probe's share is not a module's share, and "by elimination" means
    untested.
  - **Precision.**
    - Define campaign jargon ("ported") when putting a decision to Edison.
    - Give size claims their counting convention.
    - Plans give exact line ranges and say how much was measured (4 of 58 modules profiled).
    - Search the whole tree before claiming something is absent.
    - When Edison doubts a result, agree where he is right, quantify its share, and show where
      the rest of the cost sits.
    - Lead a bad-looking headline ("the build got slower") with a decomposition by cause.

## 6A. Delegating to agents

Workflows of fixers, reviewers and skeptics did most of §C14–§C21. These rules made them safe.

1. **Check every rule in a packet against the compiler and against Mathlib before fanning
   out.** One wrong rule is replicated at every site (§F17). Do not fan out over a migration
   while its roots are broken. Fix the few root modules by hand, derive the recipe end to end on
   one site, then fan out over the residue.
2. **Write the brief from the last round's failures.**
   - Name the banned moves: `erw` passes, line-number anchoring, blanket `single` replacement.
   - Whenever the brief quotes a general policy, name its sanctioned exceptions. Quoting "this
     repo exists to remove `set_option`s" made reviewers delete load-bearing bump scaffolding
     (§B).
   - Tell fixers to repair only the failing step and never to condense a working multi-step
     chain into one `simp only`. Condensed rewrites looked minimal, passed reviewers who could
     not build, and regressed every time.
   - "Leave it unchanged" is a good outcome. Ask for a confidence field.
   - Give agents disjoint files, or fixed line ranges of a shared file, and check new names for
     clashes at integration. In a swarm, one writer per shared file: one ledger file per record,
     `TechDebt.md` only via the slab finalize (it harvests `Lessons:` blocks), and no twin tasks
     (`grep -l <name> tasks/*.yaml` first; twins collide on verdict files, §F24).
   - A finalize builds its harvest list from the chunks' completion commits since the previous finalize's session
     BASE, never from `git diff <its merge tip>..HEAD -- tasks/` or from task status at that tip: chunks that merged
     while it ran are complete at the tip but unharvested (two in slab 9). A bare "no `harvested:` line" grep lists
     ~100 pre-convention tasks (86 at slab 6): filter by date (`port-slab-06-finalize`, `-08-finalize`, `-09-finalize`).
   - Cross-file fixes need a second round, because new lemmas are visible to other files only
     after the clone is rebuilt.
3. **Make reviewers return numbers, and check what they cannot see.**
   - Guard counters for the known failure classes (`omitPlacementErrors`, `namedOmits`, both 0)
     are machine-checkable.
   - The checklist starts with "the file still parses": an unbalanced `(((` once passed a review
     of statements, `sorry`s and names.
   - Diff every agent's output for unreported edits and reverts: a file-wide
     `set_option … false` after the imports, a deleted closing `rfl`, a reviewer undoing a
     verified fix.
   - Check claims about prior state with `git show HEAD:`. One agent added a flag and reported
     that the file already had it.
   - Re-check factual phrases such as "fails with identical messages".
4. **Diagnose a regression before restoring anything.** Errors that return at their pre-fix
   line numbers point to lost scaffolding, not to the agents' proof edits. A restore made on a
   guess made one module worse. At a revert rate of about 50 %, change the method (structured
   parallel diagnosis with full error context), not the goal.
5. **Pair each fixer with a skeptic in its own clone.**
   - The skeptic re-measures every number, redoes the `with_implicit` tests, and rebuilds a
     reviewed file that holds only accepted changes. A final critic asks "the owner's obvious
     next question".
   - Verify key claims yourself before relaying them: `#print axioms` on the current tree, the
     fact sheets you prepared for the agents, and "Mathlib's pattern" examples, which may be
     Edison's own PRs.
   - When the verifier stage dies, say that the second opinion is missing.
   - Put cross-repository comparisons through independent fact-checkers: 34 of 201 claims were
     corrected.
   - When agents give conflicting mechanisms, read every result before concluding.
6. **Throttle compiles machine-wide.**
   - Nine agents once ran 139 concurrent `lean` processes (§F21). Route every compile through a
     `flock` slot wrapper (at most 5 slots) that also applies the lakefile's `-D` options.
   - Forbid `&`, `xargs -P` and backgrounded compiles in briefs. Standalone tool sweeps count
     against the same budget. A `( … ) &` that keeps stdout open also defeats the agent tool's
     timeout (§F28); detach fully with `setsid nohup … >log 2>&1 </dev/null &` (item 8). A
     `( nohup … & )` is not enough the other way round: when the call times out the tool kills its
     process group, job included (a slab-4 seamcheck died after 26 of 76 modules, no JSON).
   - Measure one per-file check before sizing a fan-out (≈18 s and 3 GB here).
   - Put free memory, `/tmp` usage and the owner-tree `git status` in the heartbeat.
   - `/tmp` is a RAM tmpfs. Full traces filled it, and agents and the Read/Write hooks stalled
     (EDQUOT, hook timeouts; Bash still worked). Filter or gzip traces, and move finished
     scratch to the home disk (§F22).
7. **Use one shared protocol file and unique paths per run.**
   - Every agent reads the same rules: the owner's tree is read-only; clones are copied from a
     built base under a lock; kill by PID only (§4); delete your clone and check with `ls`;
     every claim carries command, clone and numbers; "unknown" beats a guess; write the verdict
     to disk.
   - Derive agent paths from the data file (`groups.json`), not from hand-typed text.
   - Give every run's clones a unique suffix: agents from a stopped workflow kept running and
     recreated clones at the replacements' paths (§F22).
   - Tell running agents when code changes under them, and hold your own rebuild until all
     lenses finish. Never start a verification build while any agent still edits.
   - Spot-check a long sweep's first per-file results early. Keep evidence (clones, probes)
     until the audit that depends on it is done.
   - In workflow scripts, escape backticks in template-literal prompts and interpolate `${…}`
     only in template literals. The journal's entry type is `result`.
8. **Plan for restarts; they are routine.** A session restart kills every workflow and
   `Monitor`, and leaves orphaned `lean`/`lake` processes and half-copied clones. After a
   restart:
   - read the journal to see what finished (a killed agent's report may predate the kill; a
     notification can arrive before its journal entry);
   - kill orphans by PID, delete half-made clones, and move partial scratch aside;
   - check that the last in-flight edit actually landed.

   The resume cache behaves as if keyed on the sequence of `agent()` calls, so an edited earlier
   prompt re-ran hours of finished, verified agents (§F22). Save finished results to files and
   resume with a small workflow that reads them as data, keeping reused prompts byte-identical.
   If the verification protocol changed since launch, start a fresh run over what is left
   instead of resuming. A verifier cut off mid-run reports "NOT REVIEWED", never a verdict.
   Launch long sweeps detached (`setsid nohup`) and resumable per module, and design long steps
   so a resumed agent can rebuild its report from logs on disk.

   Low load and a silent agent do not mean it is stuck. Check the mtimes of its newest scratch
   and transcript files first: agents reason between compiles, and a single-file compile uses
   one core.
9. **Audit what a flagged agent ran, stop what it started, and clean up.**
   - When the permission classifier flags an agent, audit what it ran before using its output:
     the owner's `HEAD` and reflog, the original repo, and the shared Mathlib checkout's
     `git status`. All five flags in §C16 were false positives. The audit's own keyword scan
     raised false alarms too, one of them the word "clean" in `CFT_clean`.
   - Stopping a workflow does not stop its agents' processes. `TaskStop` leaves the compiles and
     loops that agents started in the background running. Afterwards, list the `lean`/`lake`
     processes from `/proc`, exclude your own process ancestry and the owner's editor
     (`lake serve`, `lean --worker`), and kill the rest by PID in a loop (2026-09-26).
   - End every session by stopping the Lean servers and `lake serve` processes the agents
     started, never the owner's.
   - Before removing a toolchain a probe downloaded, check that nothing pins it.

10. **Running a swarm against one integration branch (the port, 2026-09-29 →).** With 12
    workers and 12 reviewers on `port/cft`, these held beyond item 2's one-writer rule (§F24–§F30).
    - **Union-merge every shared ledger**: `.gitattributes` routes `dashboard/*.json`,
      `dashboard/definitions/*.json` and the map/reshape JSON through `jsonunion`
      (`scripts/json_union_merge.py`: strongest verdict wins, `tried` unioned); `tasks/sources/*.md`
      uses `union`. Keep entries one per line, sorted.
    - **No commits to the entrypoint while a batch validates**: use `safe-commit-port.sh` (§F27).
    - **The gate runs every post-merge check first**, task-file schema included (§F25).
    - **A check that did not finish fails**: `UNMEASURED`, never zero; self-test the checkers
      (§F26, §20).
    - **Judge a PR on what it adds**: the merge base specifies an existing file (§F30).
    - **Budget attempts per definition, not markers per file**: ≤ 25 tool calls per load-bearing
      definition, recorded once as a verdict (`tagged`, `api-lemma`, `restructured`, `deferred`,
      `difficult`); cite an existing one. A count cap invites laundering (§20).
    - **Read the ledger before measuring**: grep `dashboard/definitions/` for every `ours` constant in a row's
      `needs` and apply the recorded `fix` first. An `api-lemma` verdict's rewrite removed a consumer's whole
      seam with no tag round (`port-classformations-l09-1`); the `_hom_f_negSucc` lemma a step needed had been
      there since `port-cup-l08-1` (`port-cup-l09-2`). Bisect the rest with `with_implicit` wraps (§8), one ~5 s build.
    - **Park a human decision explicitly**: depend on a distant, non-cyclic open task and add a
      STOP paragraph (§F29).
    - **Close the ledger with the task**: before `status: complete`, `grep -l '<task-id>'
      dashboard/definitions/`; land or hand to a live task every `deferred` verdict naming you (§F32).
    - **Measure a slab's `TechDebt.md` budget (the finalize brief's ≤ 120-line net growth) across sessions**:
      `git diff --stat <commit before session 1>~1 -- TechDebt.md`, not the current session's diff (slab 2's
      session 3 had 6 of 120 lines left, `port-slab-02-finalize`).
    - **Close a parent that only waited on a split-out child without Lean work**: check the child's
      `status:`, build the task's modules, run the gate (vacuous on 0 changed Lean files — the modules were
      gated in their own contributions) and close (`port-cup-l22-1`).
    - **Price roles and model before scaling**: spend per landed module, reviewer and cache-read
      shares (§P1). **Expect a critical path, not a worker shortage**: list-scheduling with
      measured durations kept ≈4 of 12 slots busy, so cut bounces and gate time before adding
      workers (operator log 2026-09-30).

## 6B. Working in Edison's tree

Edison reviews Lean diffs by hand and edits live in VS Code during sessions.

1. **Nothing is committed unless he asks.** An explicit "commit and push" or "open a PR" covers
   that change only. Ask before amending anything on his own commits, trailers included. Porting
   into his tree, and committing when his WIP is in it, follow §3.11.
2. **His edits race yours.**
   - Before each edit batch, run `git status --short` and diff every modified file.
   - Treat his uncommitted edits as intentional. Never "restore" text you believe to be
     canonical.
   - If an edit reports that the file changed on disk since it was read, stop and diff.
   - Re-read a file before editing it: he restructures between requests, and `#exit` or `sorry`
     markers change what is actually compiled.
   - Run the downstream build before relying on a single-file green. One file compiled green
     while a lemma it exported was commented out.
   - End each turn by listing the files you touched, so he reloads them.
   - A modified file that no agent wrote (check the transcripts) is his: leave it alone and say
     so.
3. **Read the request's mode.**
   - An analysis, a scan, "plans only" or "mark it in TechDebt but don't apply" is read-only,
     apart from the ledger.
   - A named subtree is a hard boundary. Widening it, to an import closure or to the original
     repo, is said out loud and justified.
   - On a terse follow-up ("do the rest"), re-read his original constraints. "Learn from its
     setup, not its horrible proof" still applied, and porting the reference's whole proof was
     wrong.
   - "Finish it cleanly, don't look at previous solutions" rules out commented-out attempts in
     the file, earlier versions in git, and the original repository's proof (2026-08-19,
     `ChainComplexConnectHomotopy`). Work from the current statement and Mathlib only. If an old
     proof would decide a question, say so and ask.
   - When he points at an example as the model for something new, such as a link or another
     project's bot, state which property you will reproduce and show a sample of the output
     before building. On 2026-08-30, "a radar like thingy" with a link to Mathlib's
     "Significant commits" feed was built as a commit feed, reviewed, and opened as PR #14. He
     meant the bors/speedcenter table: "which file is fastened by how much percentage".
     Rebuilding it took about 40 more minutes, and the PR was later closed.
   - When he shares a reference and asks whether it is better, assess it and discuss it before
     editing anything. Understand his proposal before arguing against it.
   - Deliver what was asked: a counterexample is a side note when he asked for a proof.
   - Answer questions about numbers already measured from the saved logs, without rebuilding.
4. **A rejected edit is a standing constraint.** Record it, never retry it, and check the actual
   file state before reporting on it.
5. **When you break the tree, stop.** Report the damage plainly, with the recovery options, and
   wait for his call. In §F1 he hand-fixed two files, then said "take over".
6. **Keep going.**
   - "Continue from where you left off" after a restart is an instruction to resume the pending
     work, not something to acknowledge.
   - Do not sit idle on a self-declared blocker. The §B Inflation "blocker" drew about 70 idle
     ticks, then fell in 45 minutes once it was actually investigated.
   - Do not declare a residue intractable while his standing instruction is to finish: 48
     "intractable" bump errors went to 4.
   - After "continue" with nothing pending, look for leftovers the last change made stale
     (README pins, milestones, obsolete workarounds).
7. **Branches and PRs.**
   - Continue on his existing local branch for the work it carries. Where anything else goes is
     his call (§3.2).
   - Keep separate concerns on separate branches and PRs; a CI change does not ride on a
     cleanup PR.
   - Before cutting a PR branch, fetch and check which earlier PRs have merged. Bors merges show
     `merged_at: null`, so grep master for the PR's declarations.
   - Check that a PR is still open before pushing a follow-up to it.
   - Edit a PR description from the live body. `gh pr edit` fails on the classic-Projects
     error, so use `gh api -X PATCH …/pulls/<N> -F body=@file`, then read the published text
     back. Offer to rewrite the body when later commits have made it stale.
8. **The repo is secret.**
   - Never mention it upstream: Mathlib PRs, Zulip, aftk threads.
   - Never wire outbound notifications into CI.
   - Draft public Mathlib replies for him to review, with a Mathlib-only MWE.
   - Every text posted through his GitHub account ends with a "Generated with Claude" line.
   - Set up no CI-watch crons unless he asks.

---

## 7. Retiring a thin alias

A declaration that merely renames a Mathlib declaration — no added hypotheses, no bundled data,
nothing proved — is debt: it hides the upstream name, adds an indirection, and drifts when Mathlib
moves. **Pure alias** = same binders, same arguments, body is the Mathlib term, defeq by
`rfl`/`abbrev`.

The live queue (which aliases, how many users, cheapest first) is in the tracker; the judgement of
what counts as pure lives in `dashboard/roadmap.json`. The procedure:

1. **Census with comments stripped, and distrust the raw grep.** `cochainComplex` looked like it
   had ~25 users; every one was `.cochainComplex`, an unrelated field of Mathlib's
   `CochainComplex.ConnectData`. It had **zero**.
2. **Delete the declaration first, then rename the call sites.** A rename pass matches the
   declaration's own name too, so renaming first turns the definition into a self-reference.
3. **Rename in code only, from a frozen copy** (§3 rule 1). Match on
   *not-preceded-by-dot-or-word-char, not-followed-by-word-char* so longer identifiers and field
   accesses are untouched.
4. **Docstrings need judgement, not a regex.** Prose that *contrasts* the alias with the Mathlib
   name goes vacuous the moment they become the same name — one such line became the tautology
   `X = X`. Reword by hand; see §5.
5. **Expect line-length fallout** when the Mathlib name is longer (+5 chars pushed 4 lines past the
   100-column limit).
6. **Check imports last, and usually there is nothing to do**: any file that could elaborate the
   alias already reached the Mathlib module transitively. Before *removing* an import, list the
   module's declarations and their consumers, confirm each consumer reaches them by another
   path, then run a full build.
7. **Delete companion `_def` lemmas too.** A `rfl` lemma restating Mathlib's own definitional
   unfolding is the same duplication in another costume.
8. **Keep what is not an alias.** Partial applications that fix project-specific arguments are
   definitions, not renames — the fixed argument *is* the meaning. The tracker's "look-alikes"
   table names the ones already vetted.
9. **Verify the rename spec before it runs.** Independent verification rejected 10 of about 40
   specs (§C4). The causes:
   - partially qualified references (`Foundations.tateCohomologyFunctor` resolves through the
     `CFT.` prefix);
   - longer identifiers sharing the prefix (a naive `s/infTransEquiv/…/g` corrupted 17 sites);
   - renames into `simp` lists that already contain the target;
   - mandatory universe annotations (`Shrink.{0}`);
   - "aliases" that were really instance adapters.
10. **A name that shadows an identical Mathlib name** is the cheapest case: delete it, and every
    bare use re-resolves. It can still shift instance selection, and that failure shows up as a
    `whnf` timeout, not a name error (§C4, finding 2). Cold-build.
11. **The prose lags the code.**
    - After a retirement, search comments, docstrings, module docs, blueprint anchors and
      `dashboard/annotations.json` for the old names. About 190 inline references and 9 module
      docstrings survived one sweep.
    - Move a deleted declaration's `-- blueprint` tag to the declaration that now proves the
      fact. Deleting `LowDegree.lean` removed the only anchors for three blueprint items.
    - Never document a remedy that was not implemented.
    - After deletions, check each orphaned `variable`/`open` line. Removing `variable (p)` made a
      later `variable {p}` redundant, so that line was not dead.
12. **Retiring a staged `ForMathlib` file:** grep for every direct importer, not only the
    aggregate. One direct import of a deleted staging file gave a 219-error `bad import` cascade
    (§B4). The "nothing downstream changes" promise covers names, not import lines.
13. **Expect `unusedSectionVars` fallout.** Theorems whose only use of a section instance ran through the retired
    alias's signature now warn: `omit … in` goes above the docstring, below any `set_option … in`; the linter
    reports them a few at a time per rebuild, so omit on every sibling theorem in one pass. `sigdiff` does not flag
    the `omit` lines, so disclose them in the PR report (§21; `port-duality-l22-1`).

# Part II — Field notes

## 8. Defeq & transparency

- **`show` beats `rw` when the pattern prints identically to the target.** Invisible instance-path
  differences block syntactic matching; `show`/`exact`/`Eq.trans`/`congrArg` work up to defeq.
  Install a spelling you control, then rewrite against your own term. `Eq.trans ?_ (Finset.sum_congr …)`
  gets under a `∑` binder where `rw` is eta-sensitive.
  When a displayed pattern will not match, stop trying tactic variants after the first two and
  read `set_option pp.explicit true`. Most "identical" failures are one of three things:
  - Instance arguments. `Pi.module` against the `Rep`'s own module looked like a lost carrier
    defeq during the bump. A seam whose only `needs` takes `[Fintype G]` (`Rep.ofMulActionDualIso`)
    is usually ambient `[Fintype G]` vs `Fintype.ofFinite`: rewrite or `subst` with `Subsingleton.elim`
    over the two instances, no tag (`port-slab-02-fix-4`, `-fix-5` notes).
    The `subst` route is `have hf : Finite G := …; have h : ‹Fintype G› = @Fintype.ofFinite G hf :=
    Subsingleton.elim _ _; subst h`; `hf` must be an opaque `have`, or `subst` fails with "occurs at"
    (`port-slab-02-fix-5`).
    A Mathlib lemma stated under `classical` (`groupHomology.indIso_naturality`) carries `fun a b =>
    Classical.propDecidable (a = b)`; bridge to the ambient `[DecidableEq (G ⧸ U)]` with
    `rw [show (fun a b => Classical.propDecidable (a = b) : DecidableEq _) = ‹_› from Subsingleton.elim _ _]` —
    `congr`/`convert` on the instance time out at 200000 heartbeats. Likewise keep a `Rep.ofHom ⟨_, equivariance⟩`
    out of rewrite targets: obtain it as `∃ ι, ∀ x, ↑(ι.hom x) = ↑x` (`sorry-cor-layer-coeff-transport`).
    Next time a sum runs over a type whose `Fintype` came from another module's private `instFintypeOfFinite<M>`, state
    the reindexing in your own file and bridge per summand with `rw [<def>]` under `Finset.sum_congr` (`rw`'s closing
    `rfl` identifies the two `Fintype.ofFinite`); `rw [Equiv.sum_comp …]` against the foreign instance reports "did not
    find pattern" and `convert` hides a seam (`port-profinitecohomology-l19-1`).
  - Objects that are defeq but not syntactic. `Functor.map_comp` needs all three objects to be
    literally `F.obj _`; one was stored as `(Rep.ihom trivial).obj A`, inherited from
    `Rep.unitIsoSelf`'s type.
  - `Eq` type indices (§C11 trap 5).

  Then derive the fact as a term (`congrArg Quiver.Hom.op h`), state any reassociation as its
  own `rfl` equation, and `rw` only with equations whose left-hand side appears syntactically in
  the goal.
- **What a `respectTransparency` flag marks: a plain `def` between two spellings.**
  - **Mechanism.** With `backward.isDefEq.respectTransparency` at its default (`true`), Lean
    checks implicit arguments, instance arguments and the types of metavariable assignments at
    `.implicit` transparency. That level unfolds `@[reducible]`, `@[instance_reducible]` and
    `@[implicit_reducible]` definitions, but not a plain `def`. Setting the flag to `false` raises
    those checks to `.default`. So each flag sits where a plain `def` separates two spellings of
    one object. In `DimensionShift.lean` (§C16) these were:
    - `x σ` with `x : ind A`;
    - `shiftDown A` against `kernel (normHom A)`;
    - `(ihom B).obj V` against `(internalHom.flip.obj V).obj (op B)` and `(Rep.ihom B).obj V`.

    The same seam shows up as `id (α := …)`, `show T from e`, `change` and `erw`.
  - **Fix.** Put `@[implicit_reducible]` on the `def`. An imported `def` can take only
    `attribute [local implicit_reducible] X` (a global one fails with "not defined in this file").
    For the port's seam gate a local tag is not enough ("Where a tag can live", below).
    A tag unfolds everywhere downstream, which is the difference from a flag scoped to one
    declaration. The whole build accepted §C16's seven tags unchanged. Still, a tag can break a
    proof that worked by accident: `shiftDownBaseIhomIso_kernelι_compat` failed until `shiftDown`
    was tagged as well.
  - **Method.**
    1. Strip every flag in the file and compile once.
    2. Group the errors by declaration.
    3. Add candidate `attribute [local implicit_reducible] X` lines and run leave-one-out, variants
       in parallel (≈35 s per compile here).
    4. Promote the survivors that are our own definitions to global `@[implicit_reducible]` on
       the `def`, then run the full build.

    Count errors with a pattern that sees `error(lean.…):` (§4, §F11). In §C16, 5 global and 3
    local candidates removed all 17 flags. One local tag (`MonoidalClosed.internalHom`) later
    proved unnecessary.
  - **A tag is not always enough.** A statement whose two sides mention a plain *recursive* `def`
    at a literal (`shiftUpIter A 1` against its unfolded `p + 1` branch) is not type-correct at
    implicit transparency. `rw` then refuses the goal, and the proof ends in a
    default-transparency `exact`. Tagging recursive definitions is a separate decision, not a
    default.
- **Is a removal clean? The absorber test (§C18).**
  - **Oracle.** `with_implicit tacs` (core, `Init/Tactics.lean`) runs `tacs` at `.implicit`
    transparency. That level unfolds only `[reducible]`, `[instance_reducible]` and
    `[implicit_reducible]` definitions, so a closing tactic that must unfold a plain `def` fails
    under it.
  - **Test.** Let O be the original text and D the edited text. In both, wrap in `with_implicit`
    the remaining tactics of the block, or better each later tactic that unifies against the goal
    (`exact`, `refine`, `apply`, `rfl`, `congr`, `ext`, `intro`, `simpa`, a term after `:=`).
    - If D fails where O passes, the edit moved unfolding into that tactic: keep the debt.
    - If both fail, the goals at that tactic must be identical in O and D (see "Goal identity").
      Otherwise keep the debt.
  - **Direct demonstration for a deleted `change`/`show`.** In D, re-insert the deleted tactic as
    `with_implicit change <deleted text>` at the deletion point. If it elaborates, it did only
    implicit-level work, and nothing later can have absorbed more. This condition is sufficient
    but not necessary. A deleted `change` that was itself default-level is still clean when the
    closer left behind passes `with_implicit`. In `tateSnakeInputHomL₀.comm₁₂/₂₃` the
    `change` was pure overhead: `with_implicit exact` fails with it and passes without it.
  - **The flag blinds `with_implicit`.** Under `respectTransparency false`, `isDefEqArgs` unifies
    implicit arguments through `withInferTypeConfig`, i.e. at `.default`, whatever the ambient
    transparency is (`Lean/Meta/ExprDefEq.lean`, the "Old behavior" branches).
    - Inside a flagged declaration, test each tactic as
      `set_option backward.isDefEq.respectTransparency true in with_implicit <tac>`. The
      tactic-level `set_option … in` accepts a tactic sequence (the rest of the block, unparenthesised); seamcheck sees only
      line-start markers, so declare one step as `focus` + indented `set_option … in` + one tactic (`port-tatenakayama-l43-1`).
    - For `erw` → `rw`: if the strict `erw` passes and the strict `rw` fails, the flag absorbed
      the `e`. If the strict `erw` fails as well, the step is entangled with the flag. Keep it in
      both cases.
    - In §C18, 25 of 38 dead `erw` were one of these two cases.
  - **Which definitions does a step unfold? The seam probe (§C20).** Paste
    `dashboard/tools/seamprobe.lean` after the imports of a probe copy. Then put
    `seam_change "t" T`, `seam_exact "t" e` or `seam_rfl "t"` before a tactic.
    - It unifies at `.default` through `withCanUnfoldPred`, recording every constant unfolded beyond
      `.implicit`. Then it drops those constants one at a time, keeping a drop whenever unification
      still succeeds at `.implicit` with the rest treated as tagged. The flag is forced on
      throughout.
    - The output, `NEEDS [c₁, …]`, is the seam: an API lemma or equation-lemma rewrite for those
      constants, or a tag.
    - Run it again after a fix. An unchanged `NEEDS` set on the next tactic means nothing moved onto
      it; a bigger one means the fix only moved the seam.
    - Probe the subterm, not the whole `exact` term: `seam_exact` on `(a_coe ..).symm.trans (congrArg Subtype.val h)`
      reports OK-IMPLICIT because its arguments are elaborated at default; on `congrArg Subtype.val h` alone it shows
      NEEDS (`port-classformations-l24-1`).
  - **In a flagged declaration, state lemmas in the goal's spelling.** With `respectTransparency
    false`, a plain `rw` compares a coercion's type arguments at reducible transparency, while the
    flag-on check uses `.implicit`. A lemma stated over `Representation.Coinvariants.mk` therefore
    misses a goal spelled through `Rep.coinvariantsFunctor`.
    - Either state the lemma over `((Rep.coinvariantsMk k G).app A).hom a`, or normalize first with
      `dsimp only [<the simps lemma>]`.
    - Conversely, `with_implicit rw` can match where a plain `rw` fails, because its `kabstract` runs
      at `.implicit`. So always compile the unwrapped text too.
    - Flag or not, `kabstract` checks a pattern variable's *type*: bind it at the goal's carrier (`port-debt-foundations-freetensorhomdualitynaturality-1`).
    - When a flagged helper is copied across modules, look for a statement-level variant without the seam: the
      `π.hom z` form needed no flag and follows from the flagged `mk z` form by `exact`, so one declaration in
      the tree carries the marker and every copy becomes a plain restatement (`port-classformations-l17-2-1`).
  - **Goal identity.** `set_option pp.all true in trace_state` elides deep subterms as `⋯`, so
    equal dumps prove nothing.
    - Compare a structural hash instead: `Expr.hash` of the instantiated target and of every
      hypothesis type.
    - When O and D are separate elaborations, close over the context first (`mkForallFVars`),
      because fvar ids differ.
    - The dashboard's `sigcheck.lean` hashes `pp.all` strings, which elide as well. The §C18
      whole-environment check hashed `Expr`s, types and proof-erased values, private
      declarations included.
    - Differences only in universe-level normal form are not transparency effects. Recognise
      them before refuting a removal.
    - When the rewrite closes the goal, split `erw` into `rewrite` + `try (with_reducible rfl)`
      to compare the intermediate goal. Alternatively, replay both paths from one state and
      compare the targets with `isDefEq` at reducible (a PATHEQ probe).
    - `trace_state` output inside `with_implicit` blocks is discarded. Capture goals in probe
      copies with `fail "PROBE"`. A sandbox tactic that runs `with_implicit tacs` and the strict
      flag-on variant from one state, rolls back, then runs `tacs` normally lets many wraps
      share one compile.
- **Use an injectivity lemma through `.eq_iff`; do not `apply` it.**
  `with_implicit apply Quiver.Hom.op_inj` and `with_implicit refine Quiver.Hom.op_inj ?_` both
  fail. `Function.Injective` is a plain `def`, and exposing its `∀` needs default transparency,
  so under a flag or a plain `exact` that step is a hidden default-level unfolding.
  `rw [← Quiver.Hom.op_inj.eq_iff]` takes the same step through an `Iff` lemma and passes the
  strict test (2026-09-27, the `homologyUnop_hom_naturality` twin, §C23). Check other
  `Function.Injective` hypotheses applied as functions the same way.
- **The strict-opt-in trap.** `set_option backward.isDefEq.respectTransparency true in` on a
  declaration *shadows* a file-level `false` for exactly that declaration. It caused the last 9
  bump errors and then survived as a dead line for a day. If a decl fails a `rw` whose pattern
  prints identically while the file has the flag, grep for `respectTransparency true`.
- **`simp [f]` on a `def` whose body carries a proof argument**
  (`LinearMap.intertwiningMap_of_isIntertwiningMap data proof`). `simp` rewrites inside the data
  while the proof keeps its old type, so the goal is well-typed only up to defeq. `rw` then
  fails its motive check and only `erw` is left; in `conj_mul` that cost 1.2M units (§C9).
  Expose such a `def` through a `rfl` `_hom_apply` lemma. When an error says the target became
  ill-typed after unfolding, look for the simp lemma whose unfolding exposed a `_proof_N`, and
  drop it from the set. The converse trap: a def body passing an inline `by simp only [d, …]` side proof gets the unfolded
  type, so every consumer that `rw`s/`simp`s the def open charges `d` — use `d`'s API lemma there (`kerQuotEquiv_mk`;
  `port-classformations-l51-2`, `-l52-2`, `…-deflationcupprojection-1`).
- **A flag and the tactics after it are coupled.**
  - Removing `respectTransparency false` can make a later `rfl` dead ("no goals", because `simp`
    now closes the goal). Restoring the flag can make a deleted trailing `rfl` necessary again.
    Keep or revert the two halves together, and record the dead tactic as part of the same item.
  - To learn what a flag actually protects, run the 2×2: flag on/off × `erw` kept/demoted to
    `rw`. In `StandardResolution` the flags protected the `simp only` steps *before* the `erw`s,
    which refuted the hypothesis that `MonoidalClosed.pre` caused them (§C22).
  - Diagnose each flag's cause on its own, even among look-alikes. One apparent
    ℤ-module-diamond flag was a semiring-path mismatch (`Int.instCommRing.toSemiring` vs
    `CommRing.toCommSemiring.toSemiring`) plus a `Rep.res`-of-trivial seam.
- **`erw` sets `.default` in its own configuration,** so `with_implicit erw …` restricts
  nothing. Test the demoted `rw` in its context. When two demotions are safe only together,
  accept or reject them as a pair.
- **Statement drift.** A declaration that compiles *without* the flag can still elaborate its
  **statement** differently than it did under the flag. Downstream `rw`/`simp` patterns then miss —
  in the same file or another — and flagging the *failing* declaration cannot help. Flag the
  **drift source**: the def/lemma whose statement the failing pattern mentions. Case study:
  `DimensionShift`'s `shiftUp` family vs `DimensionShiftFunctor`. A consumer file that never
  carried the flag re-elaborates against drifted imports and may need a small proof respelling
  instead — per-decl flags cannot reproduce its old world (`ShapiroResidual.tateSh_hom_comp_iso`).
- **Morphisms over propositionally equal group maps: compare the underlying maps, not `HEq`.**
  `ContinuousCohomology.map φ f n` takes `f : res φ X ⟶ Y`, so an identity such as
  `QuotientTopGroup.map U U (.id G) (le_refl U) = id` sits in the *type* of `f`. The first
  continuous-inflation file transported across it with `HEq` (a `subst`-able `heq_of_res_eq`
  helper plus two `_heq` lemmas). The better tool is a congruence lemma taking `φ = ψ` and an
  equation of the *underlying continuous linear maps*: `res` changes the action, never the
  carrier, so both underlying maps live in the same type. Mathlib already does this discretely
  (`groupCohomology.map_congr`); the continuous twin `ContinuousCohomology.map_congr` is
  staged (§C12). Check for the discrete twin before inventing a transport.
- **Type a coefficient map against the coercion its consumer elaborates.** `coeffInfl` was
  stated over `res (quotQuotMap h)` while `map (quotQuotHom h)` elaborated
  `res ↑(quotQuotHom h)` (the two continuous-hom spellings of `G ⧸ V ↠ G ⧸ U` this file has
  had; now `QuotientTopGroup.map V U (.id G) h`); the two are defeq, so every consumer needed
  `exact` where `rw` failed. Stating it over the continuous hom itself removed the bridge
  (§C12). When the consumer's spelling is not yours to choose (Mathlib's `inflιapp` is typed
  over `res (QuotientGroup.mk' N)`, `map` over `res ↑(QuotientTopGroup.mk N)`), retype it once:
  `abbrev coeffInf S : res (QuotientTopGroup.mk S) _ ⟶ X := inflιapp S X`. Then `rw [← map_comp]`,
  `π_map` and the rest of Mathlib's `map` lemmas match through `continuousInf`; the fallback is
  the term `(map_comp …).symm.trans (map_congr …)`, which crosses the seam by defeq. Whether
  `continuousInf` is a `def` or an `abbrev` makes no difference to this — `rw` failed both ways
  until the retyping (§C12).
- **A postponed coercion can turn proof irrelevance into a whnf explosion.** In a `Functor`
  structure instance over `(OpenNormalSubgroup G)ᵒᵖ`, writing `U.unop` where a `Subgroup G` is
  expected left the coercion as a metavariable in the fields' expected types (visible as
  `relInvariantsFunctor k ?m` in the trace). The `map_id` field then compared
  `QuotientTopGroup.map _ _ _ ?h₁ =?= QuotientTopGroup.map _ _ _ ?h₂` by unfolding it through
  `QuotientGroup.lift` and `MulAction.orbitRel` — the two `≤` proofs are equal by proof
  irrelevance the moment the subgroup is known. Without the ascription `map_id` had not
  finished after 900 s even at `maxHeartbeats 0`; with `(U.unop : Subgroup G)` in the `obj`
  field — the one load-bearing site, the other uses are for uniformity — the whole functor
  costs ≈500 units (§C12). When a structure instance is inexplicably slow, print the trace
  and look for `?m` where a coercion should be.
- **A polymorphic carrier universe can be a silent heartbeat sink.** `Inflation.lean` pins
  `X : TopRep.{u} k G` (carrier universe = `u` of `k` and `G`). Dropping the pin compiles that
  file, and `coeffInfl` quietly becomes universe-polymorphic while everything else stays
  pinned through `continuousCohomology`; `finiteLayerSystemCont` then costs about 1.2e9
  heartbeats instead of 5e5 (§C12). Pin the universe where the API is consumed at one, and say
  so in a comment, or the next reader "generalises" it back.

- **A spare universe switches off the defeq cache.** `shiftUp`, `shiftUpChange` and
  `shiftUpChange_id` inherit an extra universe from `variable {k G : Type*}` in
  `DimensionShift.lean` (`shiftUp.{u_1,u_2,u_3} : Rep.{max u_2 u_3} k G → …`). Mentioned inside a
  proof about `A : Rep.{u} k G`, each occurrence creates the level problem `max u ?v =?= u`, which
  Lean cannot assign and postpones; and **Lean caches no `isDefEq` result while a level constraint
  is pending** (`cacheResult` is skipped whenever `numPostponed` changed). Any expensive comparison
  in scope is then redone from scratch every time it recurs. The same statement measured 2M raw
  heartbeats in one context and 1.1 billion in another, depending only on whether `?v` was still
  live. Diagnose with `set_option pp.universes true` or `trace.Meta.isLevelDefEq.stuck`; fix by
  arguing from a lemma's own statement (so no new occurrence is elaborated) or by pinning fully,
  `shiftUp.{u, u, u}` — the existing `shiftUp.{u, u}` pins fix only two of three (§C13).
  Pins bind level parameters in declaration order. A partial pin can fix only the parameters
  already determined and leave the spare one to unification: the signature then looks
  single-universe while elaboration still gets stuck on `max ?u ?v =?= u`. Check the order with
  `#check @f` under `pp.universes`. Pending level metavariables also switch off `inferType`'s
  cache, which is off whenever the term has metavariables, level ones included. Spelling
  implicit objects explicitly, as `(X := …) (Y := …)`, took one `have` from 129.3M to 3.07M
  raw.
- **Equating morphisms at objects spelled differently is where the cost enters.** `𝟙` at mixed
  objects, an `Eq.trans` joint, or `Functor.map_id _` between `Rep.res (MonoidHom.id G) (shiftUp
  A)`, `shiftUp (Rep.res id A)` and `shiftUp A` forces Lean to prove those objects defeq. The
  wrapping layers (`Rep.of`, `Rep.res`, `resFunctor`, `quotientToInvariants`) are abbrevs, so Lean
  skips the compare-arguments-first heuristic and unfolds `shiftUp` down to the colimit cocone, then
  compares `Rep` and `MonoidHom` fields by eta. Each such check is cheap alone (0.2–1.3M raw);
  combined with the spare universe above it cost 330M. Prove identity laws pointwise instead:
  `LinearMap.ext fun x => Subtype.ext (congrArg (fun f => f.hom x.1) (shiftUpChange_id A))` stays
  inside the types `shiftUpChange_id` already has (§C13). And never trust a site comment that says
  "heavy `whnf`" without a trace: this one was `isDefEq`.
- **Without the flag, `@[reassoc]` can generate a left-associated `_assoc`.**
  - Where it bites: a lemma `c.app A ≫ kernel.ι … = …` whose composite passes through an object spelled two ways, for example `(kerInfShiftKerPcatFunctor H m).obj A` and `kernel (kerInfShiftPcat A H m)`. The two spellings are defeq only by unfolding a semireducible functor definition.
  - What goes wrong: `Category.assoc` does not match across that functor-object/kernel seam at the transparency `rw` and `@[reassoc]` use. The generated `_assoc` then comes out as `(f ≫ g) ≫ h = …`, and a consumer's `rw [Category.assoc, …]` fails with "not type-correct under the `implicit` transparency level". Under `respectTransparency false` both used to work.
  - Fix: state `_assoc` by hand, as `(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h') lemma).trans (Category.assoc _ _ _))`. Six lemmas in §C14 needed this.
  - The same error comes from a middle object `(F ⋙ G).obj X`: Mathlib's `Functor.comp` is a plain `def`, so no tag of ours helps. Prove the identity as a `have` on cleanly typed terms and close with `exact (Category.assoc _ _ _).symm.trans key`, or use `Iso.inv_hom_id_assoc (F.mapIso e) _` (`port-profinitecohomology-l07-2`).
  - Whenever `@[reassoc]` is (re)added, print the generated statement and check its associativity.
  - Inside proofs, prefer term chains (`Eq.trans`, `congrArg`) at such seams.
- **State change-of-group identity/composition laws pointwise.**
  - The natural-transformation form of a law such as `shiftUpChange (MonoidHom.id G) = 𝟙` forces Lean to identify the functors `shiftUpFunctor ⋙ Res id` and `Res id ⋙ shiftUpFunctor`. That is, it must equate `Res id (shiftUp A)` with `shiftUp (Res id A)`, which is the mixed-object mechanism above.
  - Measured cost: 20,000–100,000 heartbeat units per law (`maxHeartbeats` scale). For example, `shiftUpChange_id` via a generic `cokerFunctorChange_id` costs 102k, against 5.4k pointwise (§C14).
  - Consumers use the pointwise law. The natural-transformation form is `ext A; exact <pointwise law>` if it is ever needed.

- **`simp` rewrites a `Rep` carrier before it looks up your lemma.**
  - **The trap.** Mathlib's `@[congr] CategoryTheory.types_congr_hom` lets `simp` dsimp the *type*
    arguments of every `DFunLike.coe`. So `↑(Rep.leftRegular k G)` becomes `MonoidAlgebra k G`
    before the lemma lookup, and a `@[simp]` lemma stated over `(Rep.leftRegular k G).V` or `.ρ`
    never fires. `rw` with the same lemma works, which makes the failure look like a missing
    lemma. The linter sees the same effect: `simpNF` flags a lemma whose LHS carrier `simp`
    rewrites (`indTensorIso_inv_hom_tmul` in §C16; `indTensorRightIso_hom_tmul` through
    `Rep.tensor_V`/`Rep.tensor_ρ`).
  - **Fix.** State element lemmas over the reduced carrier:
    - `augmentationHom_single : DFunLike.coe (F := (Representation.ofMulAction k G G).IntertwiningMap (Representation.trivial k G k)) (augmentationHom k G).hom (single g c) = c`;
    - `augmentationIdealIncl` with codomain `MonoidAlgebra k G`;
    - `curry_hom_apply` with `(F := A.V →ₗ[k] X.V)`, the device Mathlib itself uses in
      `Rep.ihom_obj_ρ_apply`.

    Run `#lint only simpNF` whenever such a lemma gets `@[simp]`.
  - **The limit.** When the two sides of a lemma live on different `AddCommMonoid` instances of
    one carrier (`Rep.hV1` against `MonoidAlgebra`'s), it cannot be `@[simp]` at all
    (`normQuotientBasis_apply`). Use it with `rw`.
- **`abbrev`, `def`, `rfl` lemma and tag each have one job.**
  - **What goes wrong.** A reducible wrapper unfolds eagerly in *object* positions while
    *morphism* positions stay folded, so the goal becomes inconsistent with itself. With
    `ihomFunctor` and `ihomInto` as `abbrev`s, `F.map f ≫ F.map g` never had all three objects
    as `F.obj _`, and `Functor.map_comp` could not fire (§C22).
  - **The split.** Use a `def` to keep a term that appears in object positions folded and
    matchable, `rfl` lemmas to expose its definitional facts on demand, and
    `attribute [local implicit_reducible] X in` to unfold it at the one declaration that needs
    the defeq step. Lean rejects `implicit_reducible` on a constant that is already
    `[reducible]`, so such an `abbrev` must become a `def` first.
  - **When an `abbrev` is right, and what it costs.** A name that is only a Mathlib term applied
    to fixed data, with no API of its own, is a transparent spelling. Mathlib makes such names
    `abbrev`s (`map`, `cocyclesMap`, `continuousCohomology`), and `continuousInf`/
    `continuousInflationMap` became `abbrev`s for that reason (§C12). The gain: `rw [π_map]`,
    `simp only [π_map]` and `rw [← map_comp]` reach through the names, where a `def` needs
    `unfold` first. The cost, measured on identical text with only the two keywords changed
    (raw profiler heartbeats, 2026-09-23):
    - the cocone's elaboration rose from 7.70M to 9.97M, of which the `naturality` field went
      from 5.93M to 8.20M;
    - the kernel's re-check of the three law proofs rose from 0.91M to 1.34M, from 2.68M to
      3.97M, and from 2.65M to 3.52M.

    The cause is the reducibility hint. The unifier and the kernel unfold an `abbrev` head first,
    so matching a law's statement against a structure field compares the unfolded
    `homologyMap (cochainsMap …)` terms instead of two identical heads. Here the extra cost was a
    few percent of the default budget, and it is paid in every file that states laws against the
    names. Keep a `def` when the name has API of its own, when it appears in object positions
    (above), or when goals must stay compact; in each case, measure before claiming either way.
  - **Test.** To check whether an `_X`/`_d` lemma is free under an `abbrev`, try
    `with_reducible rfl`. `standardCochain_X` failed: its content sits in semireducible Mathlib
    layers (`mapHomologicalComplex`, `HomologicalComplex.op`).
  - **Dead tags.** Tags that a proof does not need are dead tuning, and a tag in a low-level
    file forces a rebuild of every importer. Run leave-one-out on the owner's tags as well: two
    of Edison's were unneeded.
- **Why a `rfl` lemma does not fire in `simp`: indexing and the defeq attribute.**
  - **Indexing.** `simp [c]` with a constant indexes `c`'s left-hand side deeply, down to
    `DFunLike.coe`'s implicit type arguments, so a goal that spells those types differently
    never retrieves it. `simp [c _]` passes a term, which gets `noIndexAtArgs := true`, i.e. a
    per-lemma `no_index` (Edison's `simp [Linear.leftComp_apply _]`). `simp -index` drops
    indexing for the whole simp set and timed out. The same key drift hides `@[simps]` lemmas
    whose declared type carries `(Rep.of _).ρ` projection nodes: simp's `dsimp` reduces them in
    the goal but not in the stored key (§C9).
  - **`@[defeq]` vs `@[backward_defeq]`** (Lean ≥ v4.31, lean4#13492/#13637).
    - A generated `rfl` lemma (`@[simps]`, `@[reassoc]`, …) gets `@[defeq]` only if its two
      sides are defeq at `.implicit`. Otherwise it gets only `@[backward_defeq]`, which `dsimp`
      ignores unless `backward.defeqAttrib.useBackward` is set.
    - `simp` rewrites in dependent positions (the implicit objects of `Iso`/`Hom`) only through
      `dsimp`, so a backward-only lemma never fires there ("this simp argument is unused").
      `dsimp only [it]` cannot retype, plain `rw` fails with "motive is not type correct", and
      `rw! (castMode := .all)` works by inserting casts.
    - A hand-written theorem whose proof is exactly `:= rfl` passes a lenient `.default` check
      and gets `@[defeq]`. `(rfl)`, `by rfl` and `Eq.refl _` get no tag at all, and lean4#13557
      may remove the lenient path.
    - On 2026-09-27 about 7,700 lemmas in our import closure were backward-only, 5,200 of them
      Mathlib's, so expect this elsewhere.
  - **Fixes.**
    - Upstream: put `@[simps, implicit_reducible]` on the definition (Mathlib #42107, #42648).
      Tagging the eight defs of `Algebra/Homology/Opposite.lean` this way is a PR candidate: it
      makes most of that file's simps lemmas `@[defeq]` and frees its `set_option` lines
      (measurements and the drafts to coordinate with in §C23).
    - Downstream, a local tag cannot change a stored attribute, and `[local defeq]` is rejected.
      What remains: `rw! (castMode := .all)` with Mathlib's lemma, which is what landed in
      `ShapiroGlue` (§C23); a named `:= rfl` twin, verified there but not applied, and itself a
      default-level seam, so check it with `by with_implicit rfl`; or the `useBackward` flag,
      which counts as a new flag (Part I §6).
    - `trace.Meta.Tactic.simp.backwardDefEq` (lean4#13640) lists what a `useBackward` flag is
      actually carrying.
  - **Two checks.** A clean `#lint only simpNF` does not prove a `@[simp]` lemma fires: run
    `simp` on its own left-hand side (`cocyclesMk_iCocycles` passed simpNF and was inert).
    Before adding `@[simp]` to a new `rfl` API lemma, check that it does not change `simp`'s
    behaviour elsewhere (`conjCoeff_hom_apply` did).
- **A membership proof applied as a function (`x.2 g s`) is a seam** (seamcheck `NOT-A-PI …
  toAddSubsemigroup.1`). Add a named projection lemma (`Rep.EquivariantValueFun.apply_smul`) next
  to the `mem_…` `Iff.rfl` lemma; build members with `(mem_… _ _).2 fun …`, not `⟨f, fun g s =>
  …⟩`. Two flags came free (`port-slab-02-fix-3-1-1`). `obtain ⟨c, rfl⟩ := X.mk_surjective _ w` applies a
  `Function.Surjective` the same way (NOT-A-PI; the default re-check timed out too): use the quotient's
  `induction_on` (`port-classformations-l17-3`). A Prop-valued predicate `def` (`∃`/`∀` body)
  takes the same cure (Mathlib's too: `LinearMap.mem_range.2 ⟨y, ?_⟩` / `obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hx`, not
  `⟨y, ?_⟩`; `hsurj.forall.mpr` for a bare `Surjective`, `…-tatecohomologyzeronat-1`, `…-tatelesboundaryzerosnakemixedhom-1`):
  an `Iff.rfl` `_iff` lemma used via `.mp`/`.mpr`, or `rw [Def] at h ⊢` before
  `obtain`/`refine ⟨…⟩` (slab 4, `port-triviality-l06-1`, `port-profinitecup-l07-1`). On a subtype element
  `z : ↥(S …)`, `rw [S] at z.2` fails ("motive is not type correct" / "Failed to rewrite using equation
  theorems": `S` also occurs in `z`'s type): `obtain ⟨v, hv⟩ := z` and rewrite `hv`, or state `mem_S` on `S`
  itself and use `(mem_S A).mp z.2`; `simp only … at` launders the seam (five slab-7 chunks, `port-classformations-l12-2`, `-l13-1` … `-l13-4`).
- **A seam inside a `Finset.sum_congr … (Eq.refl _)` that `simp` produced** (seamcheck's `err` names the failing
  application): before the `simp`, rewrite the offending term to `Subtype.mk` form with an `_eq_mk` lemma
  (`resFixedRepLinearEquiv_eq_mk`) whose proof is transported, `apply_val ▸ (e x).2`; the literal `⟨x.1, (e x).2⟩`
  is itself a seam (`port-classformations-l07-1`).
  - Next time `exact hmem` closes a goal across an evaluation wrapper (`augJTarget x V = x (toDual V)`), state the
    intermediate `have` at the wrapper (`… = augJTarget x W`) and rewrite with its `rfl` lemma at the end:
    `rw [← augJTarget_apply]` on the unfolded `x (toDual W)` fails ("pattern is a metavariable … not type-correct
    under the `implicit` transparency level") (`port-classformations-l13-1`).
  - Close `Set.Nonempty` with `Set.nonempty_of_mem (mem_X.2 …)`, not `⟨_, …⟩`: the `_` witness took its type by
    unifying through an `implicit_reducible` morphism's body and put an unrelated def (`SUdown`) into `L`, the
    load-bearing set (`port-classformations-l25-1`).
  - Watch for `set x := … with hx` followed by `rw [hx]` under a subtype literal `⟨x, hmem⟩`: the motive check
    fails for the same reason; `simp only [hx, …]` goes through (`port-classformations-l12-3`).
  Watch for the explicit-argument form `mem_S (A) : …`: `mem_S.mp h` reports "Unknown constant …mem_S.mp", not
  an arity error — write `(mem_S A).mp h` (`port-classformations-l14-4`).
- **A value goal on a `Rep.subrepresentation`/`quotientToInvariants` carrier: not `rfl` (§15's bare `rfl` is a
  seam under the port standard).** `simp only [<our wrapper>, Rep.of_ρ, Representation.subrepresentation_apply,
  LinearMap.coe_restrict_apply, Representation.ofQuotient_coe_apply]` closes it at `.implicit` (`port-profinitecup-l08-1`);
  a coercion it leaves that no `_coe` lemma matches: `rw` with a local `rfl` lemma on the carrier (`port-classformations-l08-2`).
- **`simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h` is silent on `congrArg (fun m => m.hom x) …`** when
  `x : layerTateZero A (ofDual (toDual V))`: ascribe `(… : layerTateZero A V)` inside the `congrArg` and it fires
  (`port-classformations-l09-2`).
  - Watch for `rw [OrderDual.ofDual_toDual] at h` on a `Rep.quotientToInvariants (ofDual (toDual V))`-typed term:
    "motive is not type correct". Leave the (Mathlib-convention) `OrderDual` unfolding alone and rewrite only the
    definition's `_coe` lemma (`layerNormLimitMap_coe`, `port-classformations-l23-1`).
  - Watch for Mathlib's `LinearMap.exact_lcomp_of_exact_of_surjective` / `lcomp_injective_of_surjective` on goals
    stated over `Rep.ihom` carriers: the `Rep.Hom.hom` coercion is not syntactically an `lcomp`, so the lemma does
    not apply and an rfl bridge does not rewrite it (`port-triviality-l20-1`).
  - A proof mixing `Rep.ihom X` with `ihom X` (`MonoidalClosed.pre`): put the functor-level rfl equation `rep_ihom_eq_ihom`
    (`CofinalLayerHomTNNonposRecon`) *first* in the `simp only`; every object and map moves onto `ihom` and plain
    `rw [← (MonoidalClosed.pre _).naturality _]` fires — a flag, 2 `erw` and a `show … from rfl` bridge gone; a statement that
    itself mixes the two stays an `::upstream::` row (`port-debt-classformations-nakayamatatenonposlayerresidualntequiv-1`).
  When a carrier/API `simp` does nothing on a `Rep` composite, use the `_toLinearMap` forms (`Rep.hom_comp`,
  `Representation.IntertwiningMap.comp_toLinearMap`, `Rep.resMap_hom_toLinearMap`): `Rep.resMap_hom_apply` is stated
  with a `DFunLike` instance on `M.ρ.comp f` and does not fire on `(resMap f p).hom.toLinearMap x`
  (`port-profinitecohomology-l20-1`). For a `Rep` morphism equality, `Rep.hom_ext (IntertwiningMap.ext _)` + those forms +
  `TensorProduct.ext'` cleared every `ext x; induction x; rfl` seam on `tensorFixedIncl`; `rw [Rep.resMap_hom_toLinearMap]`
  misses `(resFunctor f).map`, `simp only` hits it (`port-profinitecohomology-l22-1`).
- **An `ours` seam under a binder, where `rw` cannot reach and `simp only [foo_coe_apply]` reports the rfl lemma
  "unused"** (`Continuous fun a ↦ ↑(f a) τ`): close with `(…).congr fun w => (foo_coe_apply …).symm`. It removes
  the definition from seamcheck's `needs` with no `change` and no defeq ladder (`port-duality-l06-1`). Where
  the carrier is `OrderDual`-typed the lemma cannot fire at all (`flexTateNegOneLimitSubEval_apply`): the proof
  closes by defeq, so declare it (`.types`) and drop the dead simp args (`port-classformations-l17-1`). The same
  `ofDual (toDual V)`-vs-`V` index makes `rw [foo_mk]` "did not find" on `Submodule.Quotient.mk c`; `exact (foo_mk B _ c).symm.trans h`
  unifies at default and stays clean (`port-classformations-l21-1`).
- **Element-level `Submodule.Quotient.mk` closers across two presentations of one quotient.** Fuse the presentations
  with `Submodule.mapQ_comp` and rewrite the composite linear map, not the elements (`port-classformations-l09-1`).
- **`OrderDual.toDual_le_toDual.mpr h` ascribed to `toDual a ≤ U`** instantiates the index as `toDual (ofDual U)`,
  so later `rw`s miss syntactically; `OrderDual.toDual_le.mpr h` keeps the index `U` (`port-classformations-l26-1`).
- **Spellings `rw` cannot see, and the lemma that fixes each (slab 9).** `HomologicalComplex.restriction_d` (simps)
  leaves a term ill-typed at `.implicit` (the `X` carriers differ): use `restriction_d_eq` with the `restrictionXIso`
  casts, and for a lift built from components of chain maps on a restricted complex compose the chain maps first and apply
  `restrictionXIso_map_mem_ker` once (`port-classformations-l18-1-2`). A hidden `(groupHomology.functor k G n).obj X` among
  the implicit objects of `≫` (left by a `functor.map`-form API lemma) blocks `rw`: close with `(Category.assoc _ _ _).trans
  (congrArg (f ≫ ·) h)` (`port-profinitecohomology-l17-1`); for a `NatTrans.naturality` `h` over `(homologyFunctor ..).obj K`
  objects, `refine ((reassoc_of% h) _).trans ?_` — parenthesised: `reassoc_of% h _` parses as `reassoc_of% (h _)` — then
  `exact Category.assoc _ _ _` (`port-profinitecohomology-l23-1`). On a `(groupHomology.functor k G n).mapIso _ ≪≫ _` iso
  `Iso.trans_inv` is not type-correct at `.implicit`: add `_hom`/`_inv` `rfl` lemmas in the defining module; two defs that
  are one composite at two generalities get a `:= rfl` bridge beside the general one (`-l19-1`, `-l17-1`). If `rw [Iso.trans_hom]`
  still fails that way on an unfolded iso of ours, the defect is in the iso's *body* (an `IsColimit` over
  `finiteLayerCochainSystem ⋙ homologyFunctor` where `finiteLayerSystem` is expected): no consumer tactic fixes it — rebuild the
  body through an explicit diagram iso, or keep the declared marker (`port-profinitecup-l27-2`). After `_coe`
  lemmas stated on `.toLinearMap`, close `Rep.Hom.hom f` goals with `Representation.IntertwiningMap.toLinearMap_apply`,
  not `rfl` (`port-classformations-l20-2`).
- **A terminal `congr 1` from port-source closes its residual by default-transparency `rfl`** (a hidden `ours`
  seam): write `refine congrArg (· ≫ _) ?_` and prove the residual with `_mk`/`_coe` lemmas (`port-classformations-l16-4`).
- **Induced topology: `continuous_induced_dom`, not a homeomorph's `.continuous`** (`port-classformations-l24-2`).
  Replace `(Equiv.toHomeomorphOfIsInducing e.toEquiv ⟨rfl⟩).continuous` by `continuous_induced_dom` (inverse
  direction: `continuous_induced_rng.2` + `AddEquiv.symm_comp_self`): the homeomorph route makes the checker unfold
  `Equiv.toHomeomorphOfIsInducing`/`AddEquiv.symm` and the carrier equiv; the induced-topology lemmas need nothing.
  Continuity transported along presentation isos, both topologies `induced e.symm _`: `continuous_induced_rng.2
  ((hg.comp continuous_induced_dom).congr fun x => congrArg (·.hom x) hsq)` with `hsq : P.inv ≫ g = f ≫ P'.inv`, ~5 lines,
  no markers. `.comp` on `@Continuous` facts with non-instance topologies fails "failed to synthesize TopologicalSpace":
  bind the topologies with `let` or write `@Continuous.comp _ _ _ t₁ t₂ t₃` (`port-classformations-l28-2`).
- **`LinearMap.proj U` on an `OrderDual`-indexed product fails to synthesize without `.types false`.** Pin the
  family, `(φ := fun U => … (OrderDual.ofDual U))`, and replace `rw [mem_…]` on the resulting submodule by
  `refine (mem_…).mpr ?_`: that freed all four of a module's flags (`port-classformations-l15-3`).
- **An anonymous-constructor `exact ⟨…, lemma⟩` hides a fold/unfold as a defeq** (`tateNegOneClass` against the
  class spelled out in `phi0KerCompare_hom_negOneClass`): the checker re-derives it and can time out (an
  `hb_timeout` row). Rewrite the folded name with its unfolding lemma (`rw [tateNegOneClass_eq]`) before the
  `exact` (`port-slab-10-fix-1`).
- **`rw [h]` fails after unfolding a def whose statement carries `haveI` instances.** Next time, `h.trans` (or
  `convert h using 3`) still closes the goal at `.implicit`; confirm with seamcheck before reaching for a marker
  (`port-profinitecohomology-l18-1`).
- **A square whose `rfl` needs a `difficult` iso can close seam-free by `rw [thatIso]`** (its equation lemma)
  before `ext x; exact …`: seamcheck then sees only `Rep.mkIso`/`LinearEquiv.refl` (`tateLayerRelabelIso`,
  `sorry-cor-layer-coeff-transport`). A `whnf` timeout on the universe there is the spare-universe trap above:
  pin `(A : Rep.{u} k G)`.
- **Before restructuring a many-factor lift as one chain map, check what the target transition is.** If it is itself
  `homologyMap` of a chain map, the one-chain-map form pays off everywhere; if it is defined through homology isos, only
  the cocycle lemmas benefit and the descent lemmas do not: keep the factor-wise lift (`port-classformations-l18-1-2`).
- **`tateComplexIsoOfCompatiblePair` mixes `tateComplex _` with `(tateComplexFunctor k H).obj _` (a `≪≫`).** Every
  consumer that rewrites with `Iso.trans_inv` needs `.types false`: declare them, and note the upstream cure — a
  `tateComplexFunctor_obj` simp/`implicit_reducible` fix in Mathlib's `TateCohomology/Basic.lean` would free
  them all (`port-classformations-l15-3`; a Part IV candidate).
- **A proof that unfolds a Mathlib `@[simps!]` iso (`Functor.Initial.limitIso`) is an `upstream` seam with a
  one-line cure:** `rw` with the generated `_hom`/`_inv` lemma (`Functor.Initial.limitIso_inv`) instead of relying
  on defeq; it cleared the last seam of `unFlexibilityLimitRestrictedIso_hom_π` (`port-classformations-l16-3`).
- **`HomologicalComplex.i_cyclesMk` is stated in the `forget₂ … Ab` form.** Watch for `rw` with it failing on a
  `ModuleCat.Hom.hom` goal; keep the port-source `rw [show … from i_cyclesMk _ _ _ _]` spelling
  (`port-profinitecup-l24-1`).
- **Simp's delta-unfold of a def is a seam; `rw` with its equation is not (slab 12).** `simp only [f, Functor.map_comp]` on a
  tagged `f` also projection-reduces `(Rep.resFunctor e).map x` to `Rep.resMap e x`, after which `.map`-stated lemmas miss: use
  `rw [f]` (`port-profinitecup-l28-1`). An `.inv` formula of an iso composite: `Iso.inv_ext` + the `_hom` lemma + `rw`
  cancellations (`port-profinitecup-l29-1`), or `rw [← cancel_epi e.hom, Iso.hom_inv_id, e_hom_eq]; simp` when only the `.hom`
  lemma exists (`port-cup-l28-1`). Sides over `res (A ⊗ B)` vs `res A ⊗ res B`: do not `rw [Rep.hom_comp]` on the whole goal
  (ill-typed at `.implicit`, silently fails); compute each side in its own `have` and close with
  `Subtype.ext (hL.trans hR.symm)` (`port-profinitecup-l29-1`). A marker needed by one sub-`have` only: extract that `have`
  as the declared lemma and re-check the parent without it (`port-profinitecup-l28-1`). An API lemma
  stated through `show T from x` is a `have` term `rw` never matches: ascribe the type instead (`port-finitereciprocity-l57-1`).
  Slab 20: an `isoMk` square stated with `(eqToIso h).hom` closes by `(by rw [eqToIso.hom]; simp …)` — `simp` alone leaves an
  `eqToIso` dsimp seam (`port-duality-l85-1`, `-l86-1`); a `subst`-built cast (`ppCast`, `dualRaised`) takes an rfl `_rfl`
  lemma at the reflexive degree, `rw`n after `subst` once per instance (`port-duality-l82-1`).
- **A seam in the statement cannot be removed by the proof (slab-14 window, eight debt tasks).** Watch for statements
  crossing Mathlib spellings that agree only at `.default`: `(ComplexShape.down ℤ).symm` vs `up ℤ` (`TateCohomologyZeroCoind`,
  `compatiblePair_square`), `groupCohomology A n`/`groupHomology A n` vs `(inhomogeneous(Co)chains A).homology n` (every G-side
  flag of `ShapiroGlue`; `DeflationTateNegBridge`), `(tateCohomologyFunctor n).obj A` vs `(tateComplex A).homology n`,
  `(qtiF U).obj A` vs `A.quotientToInvariants U` (`Deflation`, `port-profinitecup-l47-2`), an `up ℕ` functor applied to a
  `(down ℕ).symm` complex (`standardCochain`, `difficult`). An `_inv`/`_hom` rfl lemma across them builds but is ill-typed at
  `.implicit`. Next time, read `rw`'s "not type-correct under the implicit transparency … Full error" tail first: it names
  the pair; annotate `upstream` with that Mathlib def and spend no budget (the cure is Part IV M26/M29).
  Your own earlier `change`/`_app` step can raise it by respelling one side: move it last (`port-debt-profinitecohomology-tateconnecting-1`).
  If the first `rw` of a flag-free copy shows the note on the *untouched* goal, the statement mixes spellings (`K.sc i` with
  `K.X i`; `Cup.evalPairing A C` in a `homRep A C` slot) and no `:= rfl` restatement helps: record `difficult` on the Mathlib def,
  or generalise the term into a hypothesis (`p`, `hp : p.hom (f ⊗ₜ m) = …`) so one instantiation crosses
  (`port-debt-classformations-restricteddeflationneg-1`, `port-debt-profinitecup-layerevalpairingbridge-1`).
  Before annotating `upstream`, check who owns *both* spellings: a Mathlib plain `def` (`CharacterModule`) only explains
  the difference; `qArrowCharEquiv : _ ≃ₗ (X →+ AddCircle 1)` used at `_ ≃ₗ CharacterModule X` is our debt
  (`port-debt-classformations-finitenakayamatatepontryaginnat-1`, `-2`).
  Slab-20 window, same class: a hypothesis `hSj : S.j = (MonoidalClosed.pre _).app C` against `homRep` (`port-duality-l83-2`);
  an ℕ-indexed `ConnectData` leg against `cochainComplex.X (Int.negSucc n)` (`…-completestandardhomcrossconnectdata-1`). When
  every tactic passes under `with_implicit` and the row still fails, the unfolding is in the stored term the statement forces:
  stop and record (`…-finitelayercuptnagreementpos-1`).
- **`rw` failing "target is not type-correct under implicit" on a Hom-complex goal: instantiate the lemma.** `rw [foo e H₂ B
  i f]` (and `Functor.map_comp`/`Category.assoc` with explicit arguments) skips the `?f` type check that fails between `X ⟶ B`
  and `↑((F.mapHomologicalComplex _).obj K.op).X i`; with `(Iso.inv_comp_eq _).mp L` instead of `rw [← L, ← comp_f,
  Iso.hom_inv_id]` that removed 10 of `TateCorHomComplexRelabel`'s 22 `erw` (`port-debt-foundations-tatecorhomcomplexrelabel-1`).
  The same goal, other shapes (slab-17 window): `refine Eq.trans ?_ (lemma args).symm` instead of `rw [← lemma]`; the
  iso algebra stated once as a private lemma over an arbitrary category and `exact`ed (PresentationHomologyIso 5 → 0 flags;
  the `ResCupCompat` fill's whisker bookkeeping); a variable retyped by `obtain ⟨ψ, rfl⟩ : ∃ ψ' : <spelling>, ψ' = ψ`.
  Slab-20 window: pin an ascribed argument, `rw [foo_apply (z := (t : Carrier))]` (`…-seamrangeprimary-1`); in a
  structure-literal field, write the field as a term (`(h₁ ..).trans (congrArg f h₂)`, `Bijective.comp`, `port-duality-l87-1`);
  replace a `rw` ladder by `congrArg (fun f => f.hom x) eq` chained with `Eq.trans`/`map_zero` (`…-unsurjectivity…-1`);
  restate the *morphism* at the other spelling in the `have` statement, since a composite's implicit objects are fixed by its
  first morphism (`…-posfunctorialitysquares-1`).
  Each only *relocates* a statement-level seam: the row stays FAIL and takes a `::upstream::` annotation (rule 6).
- **Integer degree literals inside dependent objects: dsimprocs, not `rw`/`change`.** `simp only [Int.reduceAdd]` / `dsimp
  only [Int.reduceSub]` rewrite `-2 + 1`/`0 - 1` in the objects too, where `rw [zero_sub]` fails ("motive is not type
  correct": the `eqToHom` proofs mention the literal) and a `change` costs `whnf` (291705 → 171524 heartbeats,
  `port-debt-profinitecohomology-deflation-1`; `port-profinitecup-l48-1-1`). The collars `-0 - 1`/`0 + -1`/`-1` are
  `.implicit`-defeq, so `rw [eqToHom_refl]` matches every collar: pass the object (`port-debt-tatenakayama-duality-1`).
- **Build maps from Mathlib's data, and test `rfl` before redefining anything.**
  - A component built from Mathlib's own functor data can match Mathlib's spelling at the
    boundary. `linYonedaMap f` built from `f i := ((linearYoneda k C).map f).app (op (X.X i))`
    and `comm' := (((linearYoneda k C).map f).naturality (X.d j i).op).symm` matches
    `linearYonedaObj`. It needs one tag fewer than an `ofHom (rightComp …)` construction and no
    `simp`, and none of its 41 uses changed. This was verified in a clone and not applied: the
    landed version (`d3391ae`, Edison's) is `ModuleCat.ofHom (Linear.rightComp _ _ f)` with
    `simp [Linear.leftComp_apply _, Linear.rightComp_apply _]` (§C23).
  - Next time two diagrams differ only by `Multiplicative`, build the forget-iso as
    `NatIso.ofComponents (fun U => (Multiplicative.toAdd : Multiplicative _ ≃ _).toIso) (fun _ => rfl)` with
    `hmul := fun _ _ _ => rfl`; the `rfl`s go through once the layer/transition wrappers are `@[implicit_reducible]`
    (`layerTateProfiniteGrpLC`, `tateProfiniteGrpTransitionLC`; `port-classformations-l18-1-1`).
  - Before proposing to replace an abstract definition by a concrete one, check whether the
    concrete description holds by `rfl` at default transparency. If it does, the fix is a `rfl`
    bridging lemma, as Mathlib does with `ModuleCat.monoidalClosed_pre_app`, and no
    redefinition is needed. The same test found a 7-line proof, `preApp_apply`, that was just
    `rfl` (§C22).
  - A `rfl` lemma about our own definition should unfold only that definition. `dualUnitIso`'s
    lemma reached through `unitIsoSelf → unitNatIso → conjugateIsoEquiv` until `dualUnitIso`
    was rebuilt with `Rep.mkIso` (§C16).
  - Write the `_val`/`_apply` rfl lemma with the definition, in the consumer's spelling: RHS in
    the form the consumer's goal has, argument typed by the object (`f : X.coind₁.coind₁`), not
    its carrier (`C(G, C(G, X.V))`). Without it every consumer grows a `have … := rfl` ladder or
    a `show … from rfl` that can hit max recursion (slab 3: `retLimitHom_val`,
    `truncHomTermIso_hom_apply`; a `(…).toLinearEquiv` over `ModuleCat ℤ` needs its own, since
    `Iso.toLinearEquiv_apply` fails on `Int.instSemiring` vs `CommRing.toRing`). Port-source's
    `have h : f x = … := fun _ => rfl` ladders name the missing lemma (4 definitions,
    `port-duality-l09-1`); a `maxRecDepth` on such a `have` moves into the lemma (`_f_apply`, slab 5).
  - `ModuleCat` coercions whose Mathlib apply lemma misses (`port-cup-l13-1`, `port-profinitecohomology-l06-2-1`):
    `ModuleCat.ofHom_apply` on an element of `𝟙_ (ModuleCat k)` (carrier mismatch) — state an `_apply (r : k) … := rfl`
    lemma on the definition, not a `change`; and `(Iso.toLinearEquiv e).toAddEquiv`, whose coercion after
    `LinearEquiv.coe_toAddEquiv` is `AddEquivClass.toAddEquiv` (no apply lemma) — hand-build it, `toFun := eqToHom _`.
  - On an internal-hom carrier (`Rep.ihom`), state the ext principle through the evaluation wrapper (`homApply_ext`)
    instead of `refine LinearMap.ext …; rw [← coe_apply_lemma …]`: the `rw` needed `respectTransparency false`, the
    ext lemma needs nothing (`port-profinitecup-l08-1`).
  - Before writing a `_val`/`_apply` lemma (or declaring the seam), grep the defining file: a small `where`-built def
    often already carries one, and `rw [foo_val] at h` after `congrArg Subtype.val` cleared a module's only `ours`
    seam in one call (`port-classformations-l15-4`).
  - Next time, give an `eqToHom` transport its target literally (`toFun := eqToHom p.symm`), not as
    `(eqToIso p).toLinearEquiv.toAddEquiv.symm`: the literal form needs no `change eqE (eqE.symm _)` seam
    (`port-profinitecohomology-l06-2-1`).
  - State a lemma at the index spelling its consumer uses: the generic `tateProfinite_of_pos` carries
    `(2 : ℤ).toNat`, which never matches `finiteLayerSystem _ 2` syntactically; a Nat-index twin
    (`hTwoProfiniteZ_eq_colimit`) closes it with plain `rw` (`port-profinitecohomology-l07-3`).
  - Before `e.apply_symm_apply` on a goal stated through a named abbrev (`modelSubgroup H`, not `e H`), rewrite
    with the abbrev's `_apply` rfl lemma: the term-mode coercion mismatch unfolds `MulEquiv.mapSubgroup`, a hidden
    upstream seam seamcheck flags while the build stays silent (`port-triviality-l07-1`).
  - Watch for the shortcut of applying a lemma directly over `(sc).Xᵢ` instead of `rw`-ing with an `sc_Xᵢ` rfl
    lemma stated beside the short complex: on `Rep` with monoidal `⊗` objects it hits a deterministic `whnf`
    heartbeat timeout (measured with `lake build CFT.Triviality.HomTensor`, `port-triviality-l20-1`).
  - Before reaching for `respectTransparency.types false`, repoint every `have h : f … = … := rfl` ladder to the
    definition's existing API lemma (check `dashboard/definitions/<def>.json`; a verdict there is a prescription, not
    a licence), and close `e.inv (e.hom x) = x` across a type relabel in term mode, `exact ModuleCat.inv_hom_apply e x`,
    not by `rw`/`simp`: together that removed both markers (`port-duality-l23-1`).
    A `have h : f.hom = … := by rw […]; rfl` on an `asIso`-built def is a hidden `ours` seam (the closing `rfl`
    unfolds the def at default): end with `rw [theDef, asIso_hom]`, the equation lemma, instead of tagging
    (`port-profinitecohomology-l11-2`).
  - Watch for a `simp only [someDef, LinearMap.compr₂_apply]` that only fires under a `.types false` marker: state
    the def's `_apply` rfl lemma and `simp only [someDef_apply, …]` instead — the marker then stopped being
    load-bearing and was deleted (`finiteLayerCup_inflation`, `port-profinitecohomology-l22-1`).
- **Which definitions may be tagged: the wrapper licence after slab 1 (2026-09-30)**, drawn by
  the review over 365 `tagged` verdicts in `dashboard/definitions/`.
  - **A wrapper** is one term applied to fixed data: `ShortComplex.mk` of known maps, a functor
    composite or image, an iso relabel, `(MonoidalClosed.pre i).app V` (`ihomPrecomp`),
    `MonoidAlgebra.lift ℤ ℤ G 1` (`augmentation`), an eval-at-1 `LinearMap`. Tag it in its
    defining module, even when that module has already landed. In a freshly ported module tag every such
    wrapper in one pass *before* the first seamcheck re-run: 20 tags cleared 15 of 18 `ours` rows in one 5-min run
    (`port-finitereciprocity-l49-1`; 10 of 12 in `port-classformations-l47-4`), where row-by-row costs a run each.
  - **Not a wrapper, even when the tag measurably clears the seam:** anything built on
    `Classical.choice`/`Exists.choose` (`bilinDescFun`, `transgression`), recursor bodies
    (`barCmpFamily`'s `Int.rec`, `barCmpDown`'s `Nat.rec` with a `.choose` step), `by classical`
    hand-built equivalences (`ihomIndLeftIso`), definitions whose content is a choice
    (`CompleteResolution.homotopyEquiv`). The cure is **one** characterisation lemma next to it
    (`transgression_apply … := h.choose_spec.choose_spec.2.2`, or `:= rfl` where it holds), which
    consumers `rw` with instead of `change`-ing through the definition. A verdict whose `reason`
    says "transparent wrapper" while its own `fix` concedes an `Exists.choose` is the tell. Write the `_spec`
    lemma (`rw [d]; exact (…).choose_spec`) with the `def`: consumers citing `(exists_….choose_spec)` directly are
    hidden seams on `d`, and a term-mode `:= (….choose_spec)` body is invisible to seamcheck (`port-cup-l22-1-1`).
  - **Where a tag can live.** Only in the defining file. From an importer a global tag is
    rejected, and a `local` one (even `… in <decl>`) compiles but leaves the seam for the gate,
    which rechecks the stored term where file-local settings do not apply (verified,
    `port-profinitecohomology-contcochain-api-2-1`). Once tagged globally, delete later `attribute
    [local implicit_reducible] X` lines: they error ("…is currently [implicit_reducible]").
  - **The tag exposes the body.** A Prop argument proved by a lemma about the unfolded form
    (`Subgroup.comap_mono` inside a `subgroupOf` wrapper) makes every consumer pay; use the lemma
    stated on the folded form (`Subgroup.subgroupOf_mono`). A tagged structure literal has
    reducible projections (freed `fixedPreimage`'s three BUMP A.1 markers). A definition used as
    a *type* in statements (`↥(resOpen U U')`) is beyond any API lemma: tag it (slab 3); so is a statement
    typed through a diagram's `obj` ("not type-correct under the implicit transparency level": tag the
    `Functor`/`Cone` literal, `port-classformations-l16-1`; `rfl` lemmas for `.π.app` do not help, the
    composite stays mistyped at `Category.assoc`, `-l17-1`). A tagged
    type synonym still hides its instances from instance search: supply them with an explicit
    `let` (`flexProd`, `port-classformations-l05-1`).
    A wrapper whose declared type is the restated object (`(dualStandardComplex k H).X 0`) while its body lives at
    the unfolded one (`(ihom X₀).obj k`): a tag clears the `CFT.*` needs but not the flag, since `rw [thatDef]`
    leaves a goal ill-typed at `.implicit`; freeing the flag means inserting the `X`-iso (`dualStandardComplex_xIso`)
    in the body — a definition change, not a tag (`port-slab-02-fix-3`).
    A `calc` that fails with `Trans Eq Eq ?m` after a `respectTransparency.types false` marker is dropped has a
    local `ShortComplex`/morphism wrapper in its step types: tag that wrapper `implicit_reducible`
    (`port-cup-l15-1`).
  - **Tags come in families.** Touching a landed module exposes its pre-existing hidden seams,
    usually cleared by the same family of tags: `port-profinitecohomology-l01-3-1` was asked for
    5 continuous-cochain wrappers and landed 17, `…-l01-7-1-1` was asked for 4 and landed 8.
    Budget the whole family. First `grep` the module in `dashboard/seam-baseline.json`: a module
    with no entry is *unmeasured*, not clean, and the gate charges all its hidden seams to you
    (`CompleteResolutionRestrictedLift`: 7, so the verified `gNegOne` tag was deferred, slab 2).
    Before an `api-lemma` verdict, read the `needs_ours` of *every* consumer, declared ones too: the
    lemma clears the consumers that rewrite, not a statement that mentions the definition; for an
    iso composite (`≪≫`, `NatIso.ofComponents`) try the tag first (`port-profinitecohomology-l07-2`). A verdict covers
    the definition, not a new consumer that `change`s or `unfold`s past its API: repoint that consumer (`<iso>_hom` +
    `Rep.hom_ofHom` + `IntertwiningMap.coe_mk` after `compatibleXMap_coe`), then retry deleting its marker — four of five
    built without (`port-profinitecohomology-l22-1`).
    Twins inherit verdicts: a `UN*` definition mirrors a `FlexibleFamily`/`RelBaseV` one, so read the twin's
    `dashboard/definitions/` files and port diff first (tags and `mem_` idioms — e.g. `(mem_layerNormLimit (A := A)).mp aL.2 h`
    for a bare `aL.2 h` on an `AddInvLim`-carved subgroup, `port-classformations-l26-1` — transferred in < 5 calls each,
    `port-classformations-l14-4`, `-l16-2`, `-l16-3`, `-l17-2`). Tag a quotient-diagram layer whole (range, `mapQ`
    map, `Functor.mk`, `NatTrans`, whiskers, `ShortComplex.mk`): outer tags alone leave `.obj V` types stuck at
    `.implicit`; 14 together took 9 hidden `ours` to 0 (`-l16-2`). Where two towers are compared as *types*
    (`finiteLayerHomologyEquiv` vs `wholeLayerHomologyEquiv`) a pointwise API lemma cannot help: if one twin is tagged and
    the other has an `api-lemma` verdict, tag the other (`port-duality-l26-1`). Tag at sight a `Rep.ofHom
    ⟨Submodule.inclusion/codRestrict …, fun _ => rfl⟩` wrapper (clears the `_self`/`_comp` ext seams with no proof edit,
    `port-classformations-l28-1`) and a local `Functor.mk` system whose `C.obj U` blocks `rw [ModuleCat.comp_apply]` in a
    former `.types false` proof (`port-profinitecohomology-l26-1`), and a `Cone.mk` of named data whose `IsLimit.lift`
    a def body types at `c.pt` (`port-profinitecup-l27-1`). A port-source term-mode `congrArg`/`Category.assoc` calc written
    "to avoid `rw` across a junction" is a list of untagged composites: tag them, then retry a plain `rw` chain (two
    200-line calcs → 3 lines each, `port-profinitecup-l28-1`). A NatTrans/NatIso component goal closed by `rfl`/`show`
    wants an `X_hom_app := rfl` lemma: `rw [NatIso.ofComponents_hom_app]` re-runs the `naturality` auto-param (aesop) and
    fails (`port-profinitecohomology-l25-1`).
  - **A `cast` along a degree equation is not a wrapper.** Watch for `cast (h : Int.negSucc ((-i - 1).toNat) = i)` in a
    lift: do not tag it; the twin's verdict (`dashboard/definitions/CFT.ClassFormations.flexTransitionLift.json`)
    already names the cure, `rw [<def>, cast_eq_iff_heq]` (`port-classformations-l18-1`).
  - **Verify that a tag is load-bearing, then sweep the markers it frees.** Dropping the six
    `UniversalNorms` tags brought back 10 seams; the `NormSnake` tags freed 3 of 4 flags and a
    `maxHeartbeats 800000`, the `ShapiroGlue` tags 8 of 18 flags. Port-source's `have e : … :=
    rfl; rw [e]` ladders around a since-tagged definition are dead too: delete them first
    (`midShortComplex`, `restrictedTateComplexHomologyIso`, slab 3). Slab 7: tag first, then comment out every
    marker in one build and restore those whose declaration errors: 1 tag freed 7 `.types` markers
    (`port-classformations-l14-4`), 7 tags 7 (`-l12-3`), 2 tags 3 of 4 (`-l14-1`). Deep tags are cheap:
    `h0CoeffNorm` (Deflation, 210 dependents) ~2 min of dependent rebuild, 3.5 min full (`-l13-3`).
  - A module that seals its wrappers with `attribute [local irreducible] … in` still wants `@[implicit_reducible]`
    on them: the local seal wins inside the sealed declarations, build time did not move, and one batch of 12 tags
    cleared all 5 `ours` rows (`unSnakeInputTransition_f₀_τ₃` needed 7 at once, `port-classformations-l11-2`).
  - A `-- … seal …` docstring saying a def is kept opaque for performance is no reason to skip the tag: it
    changes only `.implicit` unfolding, not default `whnf`, so rebuild timings do not move (`corLayerShapiroCoeff`:
    same timings, 3 seams gone, `port-profinitecohomology-l10-1`).
    Watch for the `--` comment above a stripped `set_option … in` marker: it stays as stale prose plus a blank
    line inside the command and the `emptyLine` linter fires — delete the comment block with the marker (`-l13-3`).
    Test each candidate tag by removing it and re-running seamcheck (≈12 s per module) and, for defs, the seam probe:
    `normKerTowerTypeFunctor`'s tag is invisible to seamcheck but changes the probe's NEEDS set
    (`port-classformations-l24-1`).
  - Write `@[implicit_reducible]` on the declaration (`sig_set` strips leading attributes, so
    standalone `attribute` lines were never needed). After every `git merge port/cft`, grep the
    touched module for **both** spellings: a clean textual merge can leave both, and the second
    fails the build ("failed to set [implicit_reducible] … is currently [implicit_reducible]"),
    while a `--theirs` resolution can silently drop yours (§F31). A seam in the *statement*
    (`tateSh_comp_tateNegIsoHomology_delta_square`) is cured at the definitions or declared.
    Watch for linear maps typed on a `Submodule` subtype reused under `Submodule.mapQ` on a `Rep.subrepresentation`
    carrier: `mapQ_apply` then needs `.types`; the fix is the definition's type (`repNormKerRep`), which a port cannot
    change — declare it (`port-classformations-l26-2`).
  - **A tag does not help keyed matching** (§C11's rule): `rw [Iso.eq_comp_inv]` / `rw [←
    Functor.map_comp]` still miss across `implicit_reducible` wrappers; use the term form
    (`(Iso.eq_comp_inv _).mpr key`), and cite a `NatTrans`'s `.naturality` rather than `ext; rfl`,
    which unfolds the components (`port-profinitecohomology-l09-1`). Or raise the matcher, not
    the proof: `rw (transparency := .implicit) [h]` sees through `implicit_reducible` wrappers and
    `.implicit` defeqs (`2` vs `1 + 1`, `𝟙_ (Rep k G)` vs `Rep.trivial`) and is seam-free by construction
    (plain `rw` matches at `.instances`). It replaced `have h' : <restated> := by exact h` / `erw` /
    `:= rfl` bridges and port-source's `attribute [local reducible] shiftUp` lines, and collapsed a
    114-line junction ladder to 11 (`port-cup-l11-1`, `-l17-1`, `port-cyclic-l20-1`, slab 6). It is the cure
    for port-source's `attribute [local reducible] D` too (tag `D` first); only failing both, scope
    `allowUnsafeReducibility … in attribute [local reducible] D in` on the one declaration and declare it
    `construction` with `D` in `needs`: the attribute hides `D` from seamcheck. Re-run seamcheck after replacing a
    terminal `exact`: the default re-check can time out, leaving the row uncaptured (`port-profinitecohomology-l13-1`).
    On `forget (ModuleCat k)`, `rw [F.map_comp, types_comp_apply, h]` no longer matches `ConcreteCategory.hom
    (forget.map _)`: respell `Functor.map_comp` + `ConcreteCategory.comp_apply`, close with `Cocone.w` in the same
    `rw` (`port-profinitecohomology-l14-1`).
    Prefer `dsimp only [<wrapper>] at <haves> ⊢` (or one rfl junction lemma), then plain `rw`, over `rw (transparency := .implicit)`
    where a `have`'s type or a `𝟙`'s object carries the wrapper and the morphism its unfolding (an `erw [Category.comp_id]`): it
    respells both sides, not only the match (`port-debt-classformations-restricteddeflationtransition-1`, `port-debt-profinitecup-rescupcompat-1`).
  - **Port-source's `attribute [local irreducible] X` is section-wide.** Scope it to the one declaration that
    needs it with `set_option allowUnsafeReducibility true in attribute [local irreducible] X in theorem …`,
    and measure which consumers need it (only one of two did, `port-profinitecohomology-l07-3`).
  - **Stripping port-source's `attribute [local reducible] shiftUp shiftUpShortComplex` + `maxHeartbeats`.** Next
    time, delete them all in one build: under the upstream `implicit_reducible` tags the only breakage was
    statement-embedded `eqToHom (by rw [deg])` casts, which close again as `(by rw [deg]; rfl)` (7 s, `port-cup-l16-1`).
    Slab 12 again: all 7 per-declaration `respectTransparency` markers of `port-profinitecohomology-l31-1`, an
    `allowUnsafeReducibility` + `local reducible` pair on an already-tagged def (`port-cup-l28-1`) were dead; and re-run the
    comment-out-all-markers build *after* tagging — 4 of 10 markers died only then (`port-profinitecohomology-l30-1`).
  - When an applied `map_sum` stalls on an instance diamond after the `.implicit` rewrite replaces the
    `attribute [local reducible] D`, name the map (`map_sum (f).hom.hom`, `port-profinitecohomology-l13-1`).
  - `rw [Hom.comm]` misses when the goal spells `(inhomogCtsSES S).X₂.d` and the lemma `(contCochainComplex S.X₂).d`:
    try `rw (transparency := .implicit) [Hom.comm]` first (above); failing that, restate the square with a type
    ascription, `have hcomm : … := (….g.comm i j).symm`, which passes seamcheck because `inhomogCtsSES` is
    `@[implicit_reducible]` (`port-profinitecup-l09-1`).
  - Watch for `simp only` lemmas stated at `n + 2` against goals at `n + 1 + 1` (or `1` vs `0 + 1` after
    `induction`): the discrimination tree misses them silently and the lemma reads "unused"; `rw` inside a
    `funext` `have` matches (`port-profinitecohomology-l02-1-1`).
    Bridge `(forget₂ (ModuleCat k) Ab).map f x` to `f.hom x` with `rw [ModuleCat.forget₂_map,
    AddCommGrpCat.ofHom_apply, AddMonoidHom.coe_ofClass]`, never a `change`: `LinearMap.toAddMonoidHom_coe` never
    matches and `AddMonoidHom.coe_coe` is deprecated (`port-profinitecup-l09-1`). Likewise a coercion through
    `MulEquiv.subgroupCongr`: `rw [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulEquiv.subgroupCongr_symm_apply]`,
    not a `have … := rfl` (`port-profinitecohomology-l25-1-1`). An `api-lemma` definition's `_coe` lemma inside an
    `Eq.trans` chain takes all its explicit arguments: with `_` the compatibility hypotheses fail to synthesize
    (`restrictedCoeffNormLE_coe`, `port-classformations-l27-1`).
  - **Descend along a surjection with `Rep.liftHomOfSurj`**, never `(Rep.resFunctor e).preimage`
    under a local `Full` instance: `preimage` is `Exists.choose` (no tag licence, its
    characterisation lemma is a seam); with `liftHomOfSurj` it is `rfl` (`port-classformations-l10-1-1`).

## 9. `set_option … in` placement — four parser traps

Each of these bit us at least once, three of them during automated insertion:

1. It goes **above** the docstring. Between docstring and declaration is a hard parse error
   (`unexpected token 'set_option'`). The converse bites a script that inserts a *lemma* "above the docstring":
   walk up over the target's `set_option … in` / `omit … in` / `open … in` lines and their `--` comments first, or
   they re-attach to the new lemma (two `linter.unusedVariables` and an `omit` moved, seen only as new warnings,
   `port-cup-l22-1-1-2`).
2. Docstrings here often *end* on a `-- blueprint.tex … -/` line. A walker that checks for a
   leading `--` before checking for a trailing `-/` steps **into** the docstring, and the flag
   becomes inert prose. Check `-/` first — for any inserted command, `omit … in` included
   (`port-profinitecohomology-l06-2`).
   Trap 1 also covers attributes: `omit … in` goes above the docstring and above any `@[simp]`; an `omit` between
   the attribute and the `theorem` is a parse error (`port-classformations-l13-1`). On a declared theorem write
   `omit … in` *above* `set_option backward.isDefEq.respectTransparency false in`: the other order builds, but seamcheck
   reads the theorem `declared: false` and rule 2 fails (`port-profinitecohomology-l27-1`) — a multi-line `omit` too: its
   `[…] in` continuation line stops seamcheck's upward walk (`port-profinitecohomology-l37-1`).
   The mirror trap: a standalone `-- blueprint …` line comment *between* docstring and declaration (Part I §2's
   nasty sample, step 4). A walker going up from `theorem` must skip it, or the `omit` lands after the docstring
   ("unexpected token 'omit'; expected 'lemma'", `port-profinitecohomology-l13-1`; the same variant cost §F17 five
   parse errors).
3. Above a `/-! … -/` **module-doc block** the flag binds to the doc block, which is its own
   command — a silent no-op for the following declaration.
4. Docstring prose containing `/-` as a substring ("degrees -2/-1") breaks naive block-comment
   tracking. Match comment delimiters at token boundaries only. This hid two file-level flags
   from the scanner entirely.

## 10. `erw`

`erw` is `rw` with default-transparency `kabstract`: it unfolds what `instances` transparency
cannot (`ComplexShape.symm`, reshape-`rfl` junction objects) to match patterns that are defeq to
the goal but spelled differently. **Every `erw` marks a place where two statements disagree
syntactically** — the same pathology the transparency flags paper over, embedded in a proof
instead of an option. Tracked as debt: 170 sites in 47 files.

- **Removal recipe**, in order of preference: restate the source lemma at the spelling the goal
  carries → insert a `show` of the reduced form → add a `@[simp]` seam lemma at the junction →
  `@[implicit_reducible]` on our own `def` between the two spellings (§8; §C16's tagging
  commit alone took `DimensionShift` from 12 `erw` to 2 and 31 `change` to 21) → only then a scoped
  transparency flag. An `erw` after `rw [← ShortComplex.π₁_map]` is usually that `rw` leaving a
  term ill-typed at `.implicit`: `change` the goal straight into the `πᵢ.map` form and plain
  `rw` matches (three sites, `port-profinitecohomology-l03-3`). Tag first, sweep second: the
  `phi*`/`mixed*Iso` tags alone turned two BUMP-era `erw` into `rw`, and `sweep_erw.py run` after
  the tags demoted 13 of 23 in `Cup.DiagonalComposite` (`port-cup-l05-1`, `-l07-1`). `rw` cannot match a
  `colimit.ι (F ⋙ G)` lemma against an `@[implicit_reducible]` alias of `F ⋙ G`: `change` to the composite spelling first
  and `rw` replaces the `erw` (`ContinuousInfResMidColimit`, `port-profinitecohomology-l24-1`).
  - `sweep_erw.py run --files CFT/Cup/Tate` also re-tests every landed module whose path contains the substring
    (~10 min for one target): pass the exact file path to keep the run to the target (`port-cup-l11-1`).
  - Re-testing `erw` sites by hand: convert at most one site per proof per compile (the k-th site of every proof in
    compile k), so one whole-file compile tests a site in every proof at once (`port-slab-02-fix-1`).
  - Next time an `erw` carries the "BUMP (A.1): tuple typed `Fin (termEntries ↑p)`" comment, grep
    `CFT/Cup/Diagonal.lean` for the primed `_single'` restatement first: it turns the `erw` into a plain `rw` for free
  - Debt-reduction tasks on landed modules (`port-debt-*`, Edison's 2026-10-03 principle) follow this recipe and §F40's
    no-hiding test: a `change`-only bridge or a flag↔`erw` swap is not a reduction.
    (`port-cup-l08-2`).
  - A rewrite that errors "did not find" right after a `simp only` naming the same lemma is dead, not a seam:
    `erw [Rep.hom_tensorHom, …]` after `simp only […, Rep.hom_tensorHom]` fails because the simp set already did the
    step. Drop the `erw` rather than keep it as "`rw` was tried" evidence (`port-cup-l05-1`).
  - **Check Mathlib's API before keeping an inherited bridge.** For any inherited `have h : _ := rfl; rw [h]`,
    `show … from rfl` or goal-restating `change` (§C18), look for a `@[simps]`/API lemma first (`homologyFunctor_map`,
    `homologyMapIso_inv`, `Iso.hom_inv_id_apply`, `ModuleCat.forget₂_map` + `AddCommGrpCat.ofHom_apply` to strip
    `forget₂` to `Ab`). Sweep the whole file in one pass, not only the steps a review names (`port-profinitecup-l23-1`).
- **When `rw` fails where `erw` works, the mismatch was baked in earlier, in a term you wrote.** Look
  for an under-ascribed proof argument (`le_rfl` elaborated at `subgroupOf ≤ subgroupOf` where
  `≤ comap` was expected: ascribe it with `show`), a `𝟙 _` in a `have` (write
  `𝟙 (modifiedHomologyZero B)`), or a codomain typed at the `c.pt` of a local `Cocone.mk` def (tag
  it). Each cured an `erw` (`port-profinitecohomology-l05-2`, `-l07-3`).
  - Watch for `erw [ModuleCat.hom_ofHom]` near `homologyIsoSc'`: it matches `homologyIsoSc'.inv` first (unfolding
    it to an `ofHom`), not the intended term; keep a commented `show … from rfl` there instead
    (`port-profinitecup-l23-1`).
  - Watch for `eqToHom` in the goal when an `erw [h]` on a `tateDegCast`-shaped lemma fails as `rw`
    (`isTateCupAssoc_iff` unfolds the casts): `rw [← tateDegCast_eq_eqToHom _ (show a = b by ring)]`, passing the
    degree proof explicitly, or `rw` leaves an `a = b` side goal (`port-cup-l18-1`).
  - Watch for an `erw [← Category.assoc, …]` that instantiates on the *other* side and closes the goal by default defeq:
    `trace_state` after `rewrite (config := {transparency := .default})` shows it (`port-profinitecohomology-l37-1`).
  - An `erw` cancelling `iso.inv ≫ iso.hom` across two bridge isos: rewrite the *other* side to the same bridge prefix
    (a component API lemma) and the cancellation disappears; for a tactic-built `coconePointUniqueUpToIso` def, add the
    `colimit.ι … ≫ e.hom = …` lemma in its defining module (`IsColimit.comp_coconePointUniqueUpToIso_hom`); when
    `rw [← Functor.map_comp]` folds the wrong pair, repeat it or pass arguments (`port-profinitecohomology-l28-1`). Do not
    write "`erw`" in a comment: seamcheck's `weak_markers` greps proof text and reports it (`port-profinitecup-l28-1`).
- **Failure mode**: on deeply nested reshape objects `erw`'s `whnf` can **diverge**
  (measured: >250s at 4M heartbeats in the `ShapiroResidual` CRUX2 assembly). The structural
  alternative used there was a proof-internal
  `set_option backward.isDefEq.respectTransparency false in rw […]`, under which `kabstract`
  identifies the junctions directly and plain `rw` fires cheaply.
- **A blanket `rw` → `erw` pass is not a fix.** During the bump, one pass over sites whose
  pattern "looked identical" left 5 of 7 unchanged, and its line-walking script broke a working
  module (§F18). Where the transparency flag already failed, `erw` is not the instrument. Read
  the site (§8, `pp.explicit`).

**Counted per rewrite (2026-08-31).** `erw [l1, l2]` is two defeq bridges, and they are not
equally guilty: the tracker counts each lemma as its own item, and
`dashboard/tools/sweep_erw.py` *proves* which ones need erw — for each call it greedily tries
each lemma as plain `rw` (rendering order-preserving splits like `erw [l1]; rw [l2] at h`,
wrapped under the 100-char linter budget so style noise cannot veto a verdict), accepts only
when the whole file recompiles under the build's options with an identical warning multiset,
and re-verifies accepted splits per file in combination. Verdicts for sites inside defs are
gated (`needs-downstream-check`): there the rewrite produces a *term*, and demoting it can
change that term up to defeq. `run` never touches the tree (scratch copies only); `apply`
rewrites verified sites and refuses a dirty tree. First full run: §C10. Its survivors are the
"`rw` was tried and failed" evidence the port standard asks for: say so at each site or in one
comment naming the run (slab 2's 30 `HomologyRestrictionShapiroDesc` survivors are documented
only in commit `5329c9c2c`'s message; no gate check sees a missing site comment).
Watch for `erw` inside `def` bodies (Prop fields like `comm'`): `run` tests them but gates the verdict, and `apply`
skips them without `--include-defs`, so an `erw` still there after a sweep is not "`rw` was tried and failed"
evidence — read the `run` verdict (`port-slab-02-fix-1`).
**Its acceptance test is compile-only, and that is not enough (§C18).** Inside a declaration
flagged `respectTransparency false`, a demoted `rw` can match only because the flag unifies
implicit arguments at default transparency. That moves the `e` into the flag. Before applying a
verdict in a flagged declaration, re-test it with the flag switched on for that one tactic (§8,
absorber test). A `.types false` marker counts too: `Eq.trans` unification uses it silently, so re-test under
`set_option backward.isDefEq.respectTransparency.types true in` (`port-debt-profinitecup-basic-1`).

**`change` is the same pathology, tracked soft.** A `change` restates the goal up to defeq —
it succeeds silently where the honest fix is `dsimp only [the definitional lemmas]` or a
named `rfl` seam lemma (§C9's rule). The scanner counts every `change` tactic site as a
*soft* debt item (severity `soft`, excluded from the strict total): recommended to fix, not
scaffolding that blocks calling the tree clean.

## 11. `MonoidAlgebra` migration (Mathlib #38714)

`MonoidAlgebra` became a structure, no longer a `Finsupp` synonym.

- `Finsupp.lmapDomain k k f` → `MonoidAlgebra.mapDomainLinearMap k k f`; the pair
  `Finsupp.lmapDomain_apply, Finsupp.mapDomain_single` → `MonoidAlgebra.mapDomainLinearMap_single`.
- `Finsupp.lhom_ext' fun c => …` → `MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring …`
  (there is **no** unprimed `MonoidAlgebra.lhom_ext`).
- `Finsupp.induction_linear` → `MonoidAlgebra.induction_linear`, **but check the nesting**: in
  `α →₀ MonoidAlgebra k G` the outer stays `Finsupp`.
- `Finsupp.smul_single, smul_eq_mul, mul_one` → `MonoidAlgebra.smul_single', mul_one`.
- `Representation.ofMulAction_apply` → `Representation.coeff_ofMulAction`.
- `CategoryTheory.Limits.cokernel.congr` → `cokernelIsoOfEq` (takes only the proof).
- **No linear mirror of `Finsupp.lcomapDomain` exists.** Sandwich it through `coeffLinearEquiv`,
  **name the composite**, and prove one `@[simp] …_coeff … := rfl` lemma; downstream proofs then
  go through coefficients and stay short.
- **Over-conversion tells** — sites that must stay `Finsupp`: `failed to synthesize Semiring ↑A`
  (the coefficient lives in a `Rep` carrier); anything feeding `Finsupp.linearCombination` /
  `llift` / `lcomapDomain`. A bare-`single` regex also rewrites `| single s r =>` case names —
  exclude `| `.
- `Finsupp.single_apply_left` (`single (f x) y (f z) = single x y z` for injective `f`) is the
  workhorse for injective-reindexing goals.
- **Look for the mirror before writing a bridge; it existed every time.** Mathlib has
  `coeffLinearEquiv`, `lsingle`/`lsingle_apply`, `coeff_injective`, `coeff_sum`/`coeff_add`,
  `mapDomainLinearMap`/`mapDomainLinearEquiv`, and `MonoidAlgebra.basis`, the mirror of
  `Finsupp.basisSingleOne`, which took `DualStandardComplex` from 7 errors to 0 in one edit.
  #38714 is an ancestor of v4.32.0, so no intermediate tag avoids it. No transparency flag can
  fix it either: a structure and a type synonym genuinely differ.
- **Elements are no longer functions.** Write `a.coeff g` for `a g`. Structural `Finsupp`
  reasoning about an element drops to coefficients first:
  `apply MonoidAlgebra.coeff_injective; conv_rhs => rw [← Finsupp.sum_single a.coeff]; rw [Finsupp.sum, MonoidAlgebra.coeff_sum]`.
- **`lhom_ext'` changes the binders.** Used with `LinearMap.ext_ring`, it quantifies over the
  index only and checks the scalar at `1`. A `change` body that named the old scalar `r` must
  say `(1 : k)` instead. It needs a `Semiring` coefficient and does not apply over a general
  module. `Finsupp.lhom_ext'` on a `MonoidAlgebra` domain leaves a stuck `Module ?m ?m`.
- **At `coeffLinearEquiv` boundaries,** `rw` does not match through the coercion arrow but
  `simp` does. Where the step is definitional (`MonoidAlgebra.single σ r` is
  `ofCoeff (Finsupp.single σ r)`), `show` the reduced form.
- **The symptom is a timeout.** A `whnf`/`isDefEq` heartbeat timeout next to `MonoidAlgebra` is
  the unifier grinding on `↥H →₀ k =?= MonoidAlgebra k ↥H`. Raise the limit only to read the
  mismatch (§18).

## 12. Warning hygiene

The post-bump cleanup took **791 → 2** warnings. Recipes that generalize:

| kind | fix |
|---|---|
| `haveI`/`letI` on a Prop goal | `have`/`let` — but `Adjunction.rightAdjoint_preservesLimits` / `leftAdjoint_preservesColimits` need `haveI` or explicit `.{u, u}` universes. The `haveILetI` "Try this" sites are mechanical: a 15-line script over the build log's line:col cleared 50 in one round (`port-classformations-l20-1`; 96 in `-l18-1`, columns counted per codepoint); the `letI` warning masks `unusedSectionVars` on the same theorems, so re-check after (`-l19-2`) |
| deprecated names | bulk-rename, then **let the build find statement flips** — `Equiv.apply_eq_iff_eq_symm_apply` → `Equiv.eq_symm_apply` flips orientation; one site needed `rw [← …]` |
| unused simp args | drop them — expect a fresh crop after any transparency change (the scoping conversion exposed 80) |
| unscoped `maxHeartbeats` | usually obsolete post-migration — 6 of 7 were deleted; scope the rest to one declaration |
| `simpa … using x` where `simp` suffices | plain `simp` (drop the `using` term) |
| `unusedSectionVars` | `omit [...] in` **above** the docstring, and only for binders the linter shows inside `[...]`. Omitting a named hypothesis (`omit hS in`, or the `hS` of a mixed `omit [Finite G] hS in`) changes the explicit arity and silently shifts every positional caller. `[_ : T]` does not parse; drop the binder name instead. Fixes cascade: a lemma that drops a binder stops its callers from using it (174 → 81 → 31 → 9 → 2 over rounds). Iterate to a fixed point, and regenerate the list from a fresh cold build each round. When every theorem of a file omits the same binders, drop them from the `variable` line instead (`port-profinitecohomology-l15-1`). A `have` extracted from a `def` body into a private theorem auto-includes the section instances: `omit` the unused ones on it at once, or they propagate into the `def` and every downstream `omit` breaks with "cannot omit referenced section variable" (`-l19-2`). Placing `omit` by script: §9 trap 2 |
| cascade rounds | re-list from a targeted `lake build CFT.X` (~5 s), not a cold build (`port-classformations-l13-5`) |
| multi-goal linter after `rw [lemma _ _ x]` | the `_` proofs that occur only on the right-hand side stay goals until a later tactic assigns them, and every tactic in between warns: pass the named witnesses, or chain the rewrites in one `rw [a, b, c]` (`port-classformations-l31-2`) |
| `maxHeartbeats` linter on a commented `set_option … in` | the justifying comment goes directly *below* the `set_option … in` line, not above it (`port-profinitecohomology-l32-1`) |
| a failed `omit` | read the message. `Unknown identifier X`: the binder is local to the declaration, so edit the signature. `cannot omit referenced section variable` / `failed to synthesize`: the proof needs it, so weaken to `Finite` or add `classical`. The linter reports the binder's line (often the `variable` line); under `set_option … in` it reports at the `set_option` line (`getRef`, Mathlib TODO #31729, theorems only) |
| `omit` cascade | `omit … in` on every theorem at once; drop what the build rejects (`port-classformations-l17-1`) |
| changing a section binder (`[Fintype G]` → `[Finite G]`) | first grep the file for `omit`/`include` lines naming it; they become "did not match any variables" errors |
| Prop-valued `def` | `theorem`, and drop any `@[reducible]` (meaningless under proof irrelevance); a `noncomputable def … : ….ShortExact` trips `defLemma` — in a reshaped module sigdiff then prints it RESHAPED: tell the reviewer (`port-profinitecohomology-l36-1`) |
| `unusedFintypeInType` | weaken to `Finite`, in Edison's pattern: drop `[Fintype H]` from the section `variable` line and re-add it per declaration only where the *statement* needs it. Where only the proof does, state `[Finite H]` and use `have := Fintype.ofFinite H` inside. Retire blanket `attribute [local instance] Fintype.ofFinite` **(PORT TRACK ONLY — the reshape/upstream-prep branch `debt/g20-build-certifiable` REVERSES this: it prefers the blanket attribute form, which the reviewer requested and which is upstream-idiomatic; the port gate's rule-1 ban is not run there. See §3430 and §C26)**. Try plain removal first. The theorems get stronger, and stale `haveI : Finite Y := …` lines go |
| `unusedDecidableInType` | means the type does not depend on *which* instance, not that none is needed. If removal errors inside the statement, the remaining option is `open Classical in`, which is another warning. Treat "unfixable" as tentative: Edison later cleared both. Where a port-source statement binds `[DecidableEq _]` explicitly (sigdiff forbids dropping it), `set_option linter.unusedDecidableInType false in` works only as the *outermost* wrapper, above any `maxHeartbeats … in`; an `omit … in` above `set_option maxHeartbeats` raises "Unscoped option", so put `omit` directly above the docstring (`port-profinitecohomology-l10-1`) |
| `auxLemma` (`foo._proof_N` referenced) | prove the obligation inline, typically `(by simp)` for `ComplexShape` prev/next facts. `_proof_N` numbering follows elaboration order, so an unrelated edit renumbers it, and the reference breaks or binds to another proof |
| `openClassical` | `open Classical in` scoped to the definitions that need it, the `classical` tactic in proofs, explicit decidability assumptions in statements |
| `linter.flexible` | temporarily write `simp?`, build that module, paste the `Try this: simp only [...]`, then minimise it (§13). The list cannot be produced by reading, which is why agents fail at this class |
| sole `simp only [x]` argument unused | one build-verified experiment per site (delete it, `rfl`, or the right bare tactic such as `group`), with each file backed up so a rejected experiment reverts alone. The absence of an `unusedTactic` warning does not prove the tactic does work |
| references to generated instance names (`instMonoModuleCatFH1InfRes`) | `inferInstance`, with the Mathlib type stated explicitly where the goal uses a project spelling |
| long lines after a rename to a longer name | rewrap by hand, or with a wrapper that tracks paren depth. Never split `(n + 1)`, a type ascription, or a named argument between `:`/`:=` and its value; never strand `by`; leave box-drawing diagrams alone; touch only lines the change introduced. A blanket rewrap produced 60+ wraps that parsed but read wrong |
| linter asks for `@[reducible]` | it changes behaviour: decide, don't paste. `push_neg` is deprecated for `push Not` |
| a helper named like a root lemma (`map_neg`) in a commonly opened namespace | rename it (`map_id_neg`). Every file that opens the namespace sees an ambiguous name, and the error surfaces far from the edit |
| `linter.style.header`: "module doc-string … first command after the imports" | move the `/-! … -/` block directly under the imports; an `attribute [local instance] …` line and the comments that explain it go right after it (Mathlib #40347 started flagging this; §F16) |

Rewrapping after a rename: never indent a docstring's continuation line (markdown renders it as a code block), and
reflow `--` comment text into the next `--` line, never a bare continuation (`port-classformations-l18-1`).

Unused simp arguments are mechanical too: read the `This simp argument is unused` line:col pairs from the build
log, delete right-to-left within each file so earlier columns stay valid (120 sites, one rebuild), then re-join
the `simp only [` lists the deletions left split (`port-cup-l08-1`).

A linter can flag only some of several byte-identical lines, so pick the occurrence to edit by
the column it reports.

**Structure-instance literals that span lines** (e.g. after a rewrap): align every continuation field with the
first field's column, or `sepByIndent` rejects a less-indented field with "unexpected identifier; expected '}'"
(`port-duality-l08-1`).

**Unused-looking `letI`/`let`s of explicit topologies are load-bearing.** A later `continuous_induced_dom` or
`Continuous` step finds the instance by search (`(tateComplex M).X _`), so turn a `haveILetI`-flagged one into `let`
rather than deleting it (else `failed to synthesize TopologicalSpace …`, `port-duality-l24-1`); delete the rest one
at a time with a build; when extracting a lemma, `let`s go before the first `refine` (`port-classformations-l14-3`).

Convert `letI`/`haveI` to `let`/`have` only at the sites the `haveILetI` linter names: inside a `def` body (a
`Functor` literal's `map`) the `letI` is data and must stay (`port-classformations-l13-4`).

The `show` linter on ported proofs: a `show` that restates the goal up to defeq becomes `change` (soft debt, §10),
or a named rewrite such as `rw [Representation.norm]`. Deleting it instead usually breaks the next `refine`/`rw`
when the topology is a non-instance `@`-argument (`port-duality-l05-1`).

The gate's rule 5 linter set is stricter than port-source's build: `linter.style.haveILetI`, `linter.style.show`
and `unusedSectionVars` all fire on files that built warning-free in cft, so budget a warning pass for every
chunk, clean or not (`port-classformations-l17-2`).

**Never silence a linter with `set_option linter.X false`**: it defeats the repo's purpose. The
one sanctioned exception is `include hrep` in `CorestrictionTransfer.lean`, kept for a uniform
section interface. A kept suppression carries a comment naming its reason. Keep
statement-changing and judgement warnings (`unused*InType`, `overlappingInstanceParams`,
`auxLemma`, `openClassical`, `sorry`) out of agent sweeps, and hand them to Edison as a scoped
list. Many dissolve as side effects of the mechanical fixes: Fintype/Decidable-in-type went
61 → 27 with no statement touched.

Scoped `maxHeartbeats` flags with in-source `-- measured >X, <Y` comments are **measured costs,
not guesses**, but only if they were measured on the **final text**. §C11 shipped a
"measured >200000" taken from a mid-golf draft whose final proof needed about 18,600, and §C15
deleted two claimed timeouts that no longer held. Budgets come from bisecting
`maxHeartbeats N` (§15), and are re-measured once the underlying transport is respelled. Drop a
heartbeat flag only with headroom: the final text must compile under `set_option maxHeartbeats
150000 in` (75 % of the default 200000). Check that by compiling, not from a profile. On
2026-09-28 the profiled run of `…_intertwines_resCoindYoneda_residual` timed out at 200,100
units with tracing on, while the budget compiles passed at 150000 and failed at 137500. When a
flag goes, update every docstring and comment that cites its budget ("passes at 800000").

---

## 13. Proof golf — getting to a Mathlib-standard proof

Learned refactoring `contractible_of_homotopyEquiv` (Part III §C5) from four `sorry`s and a
127-line commented-out draft down to a short proof plus a reusable module.

**Block a normalization instead of fighting it.** The recurring failure is *not* that `rw`
cannot find a lemma, but that `simp` has already rewritten the goal into a different normal
form. Here `simp` pushes casts outward (`↑(i+1) ⇝ ↑i + 1` via `Int.natCast_add`), after which
lemmas stated at `↑(i+1)` no longer match — which cost a `rw [chainComplex_d,
Int.ofNat_eq_natCast, …]` chain, a `simp only`, and an `exact` to cross the residual defeq. The
one-token fix is to **switch the offending simp lemma off**:

```lean
simp [-Int.natCast_add, contractingHom, ChainComplex.id_eq_of_homotopyHomInvId_succ eL]
```

Whenever a goal and a lemma "print the same but do not match", ask which simp lemma moved one of
them, and subtract it. This is the normalization-induced twin of the spelling mismatch in §8, and
`simp [-foo]` is cheaper than every workaround in that section.

**A lemma that "should be `rfl`" may simply be false.** `d_ofNat_negSucc : h.d n (negSucc m) = 0`
looked like it should hold definitionally and would not close. It is false: at `n = m = 0` the
match arm for the seam fires and returns `h.d₀`, as the neighbouring `d_zero_negOne` states.
Before hunting for a proof of a "surely definitional" fact, instantiate the smallest indices and
check it is true.

**Dependent pattern matches do not reduce on variables.** Even where it is true, that lemma is
not `rfl`: the compiled matcher splits on the *second* index first, so `cases m` is needed before
the `ofNat (n+1)` arm is selected. Case-split before expecting `rfl`.

**`first | simp | grind` commits to `simp`.** `first` takes the first tactic that *succeeds*, and
`simp` succeeds when it makes progress without closing the goal — so the `grind` branch is never
reached. Write `first | (simp; done) | grind`, or check whether one tactic handles every case
(here `grind [ComplexShape.up_Rel]` closed all eight, and the split was illusory).

**`simp?` output is bloated — minimize it.** Pasting the suggestion is not "Mathlib standard";
most reported lemmas *fire* without being load-bearing. Dropping one at a time and rebuilding
took a 26-lemma union down to **3** (`contractingHom, ComplexShape.down_Rel, neg_eq_zero`) and a
7-lemma set down to **3**. Worth scripting: the loop is `for l in set: if builds(set - l): set -= l`.

**Iterate with `lake env lean` on a scratch file, not `lake build`.** A scratch file importing the built module
costs ~3–5 s per attempt (`lake env lean .lake/scratch/X.lean`, `port-cup-l08-1-1-1`); a copy of a 17k-line draft
compiled in 22 s (`lake env lean -DmaxSynthPendingDepth=3 <copy>`, parallel elaboration; §14 on passing
`[leanOptions]`), so one compile per batch of extractions is affordable: extract aggressively (`port-cup-l22-1-1-2`).

**The `linter.flexible` warning wants `simp only`, not a narrower location.** Restricting
`simp … at *` to `at hij ⊢` does not silence it; the linter objects to a *flexible* tactic whose
output later tactics depend on. Only an explicit `simp only [...]` (or `suffices`) clears it.

**Read the goal, do not guess it.** `trace_state` before a `sorry`, then build the proof against
what is actually there, beats reconstructing from a commented-out draft — the draft here referred
to helper lemmas that had since been commented out and to a `set_option` that had been removed.
The converse trap: in a file the owner is restructuring, a commented-out block can hide a scoped
`set_option` or a helper above the theorem that the proof depended on. Check for one before
trying proof variants; missing it cost several rounds of `simp`/`reassoc_of%` attempts on
2026-08-18.

**Restore exploratory imports.** A bare `import Mathlib` (convenient while exploring) had replaced
`import Mathlib.Algebra.Homology.Single`; it is not Mathlib standard and costs build time.

**Smaller moves that each cost a round to find.**
- **Fixes in a rewrite chain are coupled.** Cancelling `α.inv ≫ α.hom` at the end of a chain
  with `Iso.inv_hom_id` + `Category.comp_id` (not `_assoc`, since nothing follows) changes the
  next step too: `hcomb`, not `reassoc_of% hcomb`. Changing one tactic per guess cannot find a
  coupled fix; read the whole goal.
- **`rw [he]` with `he : e = …` rewrites every occurrence of `e`.** That includes the copies inside other terms of
  the goal; target one side with `conv_rhs => rw [he]` (`sorry-extension-classification-section`).
- **`set w := A v - v` is undone by the next `map_sub`.** The rewrite re-expands the abbreviation inside `A w`, so
  the unfolded `w` reappears; prove the step for an arbitrary `w` and instantiate (`sorry-compact-bounded-exponent`).
- **Read the lemma before believing a claim about simp-normal form, an agent's included.**
  `coinvariantsMk_comp_H0Iso_inv_apply`'s LHS is `((coinvariantsMk k G).app A) x`, not
  `Coinvariants.mk`. A `show … from rfl` bridge can move the goal away from a `@[simps!]` form,
  or be what makes it match, so test both. Where `ConcreteCategory.hom` and `ModuleCat.Hom.hom`
  spellings mix, `simp only` fails and plain `simp` reconciles them.
- **`tensorHom_apply_tmul` is stated through `ConcreteCategory.hom`.** After it, `rw [h]` misses the right tensor
  factor while `simp only [h]` with the same lemmas matches both; use `simp only` there (`port-cup-l09-1-1`).
- **A coercion-path mismatch** (`↑E` via `toLinearMap` vs `⇑E`): do not restate the hypothesis.
  `LinearEquiv.coe_coe` normalises to `⇑E`, so a restated LHS never matches. Unfold `E` in the
  goal with the simp set that proves the hypothesis, then close with `rfl`.
- **`rw [LinearEquiv.coe_coe]` rewrites only the first coercion instance.** Next time the goal carries several
  distinct `↑E` coercions, repeat the `rw` once per instance before the lemmas that need them (`port-cup-l20-1`).
- **A `let`-bound composite in a hypothesis can time out `refine` at `whnf`.** `refine lemma … key` with `key`
  mentioning `(toLp).comp B₀` hit 200000 heartbeats; `simp only [B, T, comp_apply] at key` first
  (`sorry-compact-bounded-exponent`).
- **Identities under functors.** An identity under a functor application defeats
  `rw [comp_id]`/`simpa`; compose explicitly (`comm.trans (Category.comp_id _).symm`). For
  `𝟙 ≫ 𝟙 = 𝟙`, add `Category.comp_id, Category.id_comp` and close `𝟙 X = 𝟙 Y` with `rfl`.
  `rw` cannot see the `𝟙` inside a constant functor's `map`; run `dsimp only` first.
  Watch for `exact (ladder).trans (Category.comp_id _).symm` across `Representation.IntertwiningMap.comp`: `exact`
  unifies the `_` through it and leaves an upstream seam. With the short complex `implicit_reducible`, discharge a
  `delta_left` ladder hypothesis by `rw [MonoidalCategory.tensorHom_id]; exact <ladder lemma>` — not by
  `simpa [shiftDownShortComplex, shiftDown]`, a hidden seam (uncaptured DEFAULT-FAIL row; `port-cup-l14-1`).
- **Inside `namespace CFT…` with `open CategoryTheory`, a bare `Functor.map_id` resolves to Mathlib's
  root `Functor.map_id` (`Control/Functor.lean`, `(id <$> ·) = id`).** The error lands on the
  rewrite ("did not find … fun x => id <$> x"; `simp only` "made no progress"), not on the name;
  spell `CategoryTheory.Functor.map_id` (`port-profinitecohomology-l07-2`).
- **`Representation.IntertwiningMap.tensor_apply` does not fire on `(f ⊗ₘ g).hom (a ⊗ₜ b)` in `Rep`** after
  `Rep.hom_tensorHom`. Next time, state a `rfl` lemma `(f ⊗ₘ g) (a ⊗ₜ b) = f a ⊗ₜ g b` on `Rep` and `rw` with it
  (`port-cup-l08-1-1`).
- **Element chases.** Prove one composition-level form of each commuting square and zero
  composite (`comm_hom_comp`, one `funext` each), then do the algebra with
  `map_comp_sub`/`map_comp_add`/`map_comp_neg`. Pointwise-descent steps went from 14 to 0.
- **A restated sum.** Before `rw [show BIG = BIG' from ?_]` over a whole sum, try `simp only [Fin.sum_univ_three,
  <smul/tmul/map distrib lemmas>, Finset.sum_add_distrib, Finset.sum_neg_distrib] at h`, then
  `rw [← sub_eq_zero, ← h]; abel`: 58 lines became 18 (`port-cup-l23-1`). Conversely keep `rw [show <goal-LHS> = … from
  lemma]` when the lemma is stated over `S.X₃` of a concrete short complex: `rw` matches syntactically (`port-cup-l24-1`).
- **`Function.comp`** is only `implicit_reducible`, so `simp` cannot key through it, and a bare
  `congr_fun` on a composite equation does not give the pointwise form.
  `(Function.comp_apply ▸ congr_fun hc' idx :)` does.
- **Keep `MonoidHom.mem_ker.2` before `ext`.** Without it, `ext` works on the membership goal
  only by unfolding (`with_reducible ext` fails).
- **Term proofs.** An argument whose expected type cannot propagate (the result type ends in
  `n`) stays a `by` block; a bare `rfl` elaborates too early and assigns `?g := ?f`. A
  multi-line `.trans (by …)` does not parse, so restate the step as a `have`. `rw […]` followed
  by a side-goal bullet reads better as `exact … (by …)`.
  - Watch for `obtain ⟨x, hx⟩ := lemma … ?_ (fun p ↦ ?_)`: it does not expose the `?_` side goals as bullets
    ("No goals to be solved" on the next line); prove the side conditions as `have`s first
    (`sorry-profinite-surjection-section`).
  - Next time elaboration hits `maximum recursion depth` at a local hypothesis passed to an extracted lemma, pass
    `(fun x => ?_)` there and discharge it as a side goal: elaborated against the lemma's expected type (with the
    `set`-abbreviated `ψ`) the same statement succeeded instantly (`port-profinitecohomology-l01-6-1-1`).
- **Index arguments fixed only by a proof argument: pass them by name.** A `by rw [Int.negSucc_eq]` proof runs with
  `?b` unassigned, closes by `rfl` and assigns `?b := -↑n - 1`: the lemma elaborates with the wrong index and the next
  `rw` finds no pattern (`port-cup-l08-1-1-1`); a positional `by ring` cannot infer `d_eq_eqToHom_comp_d_comp_eqToHom`'s
  `{a b a' b'}` at all (`port-cup-l08-1`). Write `(a := …) (b := …)` at every such call.
- **A `rw` lemma with free arguments can miss its instance under `Function.Surjective ⇑(…).hom`.**
  `rw [resolutionMap_succ]` did not find `resolutionMap ?φ ?f (?i + 1)` there; passing the arguments
  explicitly (`resolutionMap_succ (ContinuousMonoidHom.id H) φ i`) made it match (`port-profinitecohomology-l04-1-1`).
- **Instantiate a degree-indexed lemma family at one `n` on both sides.** Next time `d_termIso_inv_single_of_eq_*`
  (or any lemma with a free degree) appears on both sides of an equation, pick the same `n` wherever the degree
  hypotheses allow (`P + S`, not `p.toNat`): the face sums then share an index type and only the `τ`-sum needs
  `Fintype.sum_equiv` (`port-cup-l08-1-1-1`).
- **BUMP-era closers are stale too.** Before keeping an inherited `exact rfl` on a `Fin.val` bound, try plain
  `simp` first: all eight such closers in `DiagonalNegNeg` went through on rc3; the BUMP comment was stale
  (`port-cup-l09-1`).
- **Beta-redex existentials** (§C11 trap 2) also yield to Edison's in-place `dsimp% hx`.
- **ℤ-indexed homotopies.** Rewrite `dNext`/`prevD` with explicit `Rel` witnesses
  (`by decide`). `show` the readable form, because constructor forms `Int.negSucc`/`Int.ofNat`
  do not match lemmas stated at `-1`/`0`. Use `reassoc_of% h`, because `simp` normalises
  composition to the right. Kill off-seam terms with `isZero_single_obj_X … |>.eq_of_tgt`.
- **Literal ℤ arithmetic in a declaration header.** `Fin (termEntries (-1 + -1 + 1 : ℤ)) =?= Fin 1` fails in a
  header (the literal instances are still pending) though the same check succeeds in a proof body; spell such
  arities `termEntries (Int.negSucc 0)` in the header, and callers unify by default defeq (`port-cup-l10-1-1-1`).
  Watch for defeq-only degree spellings (`Int.negSucc (M+1)` vs `-↑(M+2)`) between an element's `termIso` and the
  enclosing `eqToHom` source: they come from helper statements and cost one `erw` (or a restated helper); pin the
  target degree once with `obtain rfl : P = Int.negSucc _` so the mismatch sits in one place (`port-cup-l09-1-1`).
- **Exactness of cochain families comes from Mathlib.**
  `map_cochainsFunctor_eval_shortExact hX (n+1)` together with
  `moduleCat_exact_iff_function_exact` gives it with no `Function.Exact.comp_left` and no
  pointwise choice. Mathlib has absorbed the Pi-lifting into
  `LinearMap.range_compLeft`/`ker_compLeft`. The abstract AB4* route is a dead end for `Rep`
  (2026-08-31 survey).
- **Quotient-group laws: `ext ⟨_⟩; rfl`.** It replaces
  `ext x; induction x using QuotientGroup.induction_on; rfl`. Stating the functor laws as single
  terms (`(map_congr (by ext ⟨_⟩; rfl) (by ext; rfl) n).trans (map_id _ n)`) cut 11 lines to 6
  and elaboration by about a quarter (§C12 review).
- **Tuple identities under `succAbove`: `fin_cases j <;> rfl`.** Do not swap it for `simp`: plain `simp` leaves
  `Fin.succAbove` goals unsolved on `![…] ∘ succAbove` identities; `rfl` is the working form (`port-cup-l23-1`).
- **Shrinks (slab 4).** Prove a duplicate declaration from the earlier one
  (`port-profinitecohomology-l05-2`); pick a section of subsingleton fibres by `choose` +
  uniqueness, not a sections functor (`port-duality-l07-1`); transport limits by `preservesLimitIso
  … ≪≫ HasLimit.isoOfNatIso … ≪≫ (preservesLimitIso …).symm` (`port-duality-l07-1`); extract a
  repeated `eqToHom`-bridged square generic in `h : R = …` (`port-profinitecohomology-l07-2`).
  Next time port-source proves a `Nonempty` equivalence and then rebuilds the same equivalence as data, derive the
  theorem from the data (`⟨d.field⟩`) and move it below: the duplicate and the theorem's seam go together
  (`port-duality-l25-1`).
- **Before porting a hand-rolled construction, grep Mathlib and the landed dependency for the extracted form.**
  `layerNormTransition_coe_sum` replaced two 9-line norm-expansion `have`s (`port-profinitecup-l07-1`); an
  existing `isColimit_forget_finiteLayerCocone` beat rebuilding the colimit with `TopModuleCat.ofCocone`,
  which has no `ι_app` lemma, so every elementwise step through it is a seam (`port-profinitecohomology-l05-1`).
  Slab 13 again: the side conditions of an unfolded `def` were named theorems in its defining module (−70 lines,
  `port-classformations-l33-2`), a sibling port had extracted the value square (`residualBridge_tensorCoeff_compat`: an
  `erw` pair, two file-level local instances and a marker gone, `port-profinitecup-l30-1`), and a private helper had a
  public twin (`iCycles_cyclesCup_cochainCup`, `port-profinitecup-l32-1`) — grep all three places before declaring.
  Slab 14: Mathlib too — `Functor.IsEventuallyConstantFrom.isIso_ι_of_isColimit` (85 → 4 lines,
  `port-classformations-l34-1`); `exists_iso_comp_inf_eq_inflationMap` (`-l33-1`), `layerNormToTop_continuous` (`-l45-1`).
  Slab 15: a generic Φ mirror or a `WholeU` near-copy has a ported sibling — tag its wrappers by the sibling's verdict files
  (11 tags removed every hidden seam and marker, `port-profinitecohomology-l36-1`) and diff the sibling's proofs before
  declaring (an `erw`, two markers, a 40-line proof, `-l38-1`; a 4-definition declaration, `-l40-1`). A statement-identical
  upstream lemma replaced a flagged private helper (`port-debt-foundations-corestrictionresolution-1`), and an existing
  `_as_map` fold a `groupHomology.functor` seam (`port-debt-classformations-restricteddeflationtransition-1`).
  Slab 19: the cofinal family repeats one 30–50-line `Module.Finite`/`Module.Free ℤ (Rep.quotientToInvariants …)` telescope —
  `module_finite_fixedRep`/`module_free_fixedRep` (`CofinalLayerHomTNPosResidualASideMatch`) cut proofs by a third (`-l65-1`,
  `-l66-1`, `-l67-1`); group-iso relabels have `_mk` lemmas (`cofinalResidualQuotientEquiv_mk`, `-l62-1`, `-l64-1`); pointwise
  `•` on `→+`/`→ₜ+` is `AddMonoidHom.nsmul_apply`/`ContinuousAddMonoidHom.nsmul_apply` (`port-duality-l73-1`, `-l76-1`, `-l79-1`).
  Slab 20: a Duality `…_bijective` assembly splits at an `_of_resolution` lemma over the presentation data (`ρ πA hSEA finR
  freeR finF freeF hAd hFd hRd U₀ hfix*`): the `P.sa.Xᵢ` instance bridges collapse to `by convert finX using 2` and the linter
  surfaces unused hypotheses (`port-duality-l85-1`, `-l86-1`, `-l87-1`); an iso component's surjectivity/injectivity is
  `ModuleCat.range_eq_top_of_epi`/`ker_eq_bot_of_mono` (`…-generaldegreeinclusionsquare-1`); a flagged proof whose goal a
  flag-free twin later in the file proves becomes a one-line delegation (`…-completestandardcomplexgroupiso-1`).
- **Colimit-vanishing arguments: forget to `ModuleCat` first.** Port them through `Concrete.isColimit_exists_of_rep_eq`
  on the forgotten cocone (`isColimit_forget_finiteLayerCocone` + `Functor.Final.isColimitWhiskerEquiv`, as
  `JointSurjectivity` does); moving the `TopModuleCat` apex by `coconePointUniqueUpToIso` cost `erw` and three
  `:= rfl` ladders (`port-profinitecohomology-l09-2`).
- **`homologyIsoSc'` naturality: use the ForMathlib object-level lemmas.** Mathlib has only the functor-level
  `homologyFunctorIso'`; `CFT/ForMathlib/Algebra/Homology/ShortComplex/HomologicalComplex.lean` has the object-level
  forms, `ShortComplex.homologyMap_comp_moduleCatHomologyIso_hom` the `ker ⧸ range` map. Prove a `LeftHomologyMapData`
  on `moduleCatLeftHomologyData` by `rfl`/`ModuleCat.hom_ext`, not `ext`+`rw` (`port-profinitecohomology-l01-6-1-1`).
- **A pasted "`homologyIsoSc'` square + `homologyMapIso` square" pair is one lemma.** Use
  `HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom_comp_homologyMapIso_hom_assoc`; when the chain map's type
  is spelled through a functor (`tateComplexFunctor.obj`) apply it as `exact (… F _ _ _).trans`, not `rw`, and in a
  `rw` name `eK`/`eL`, or `HasHomology ?S` gets stuck (`port-profinitecohomology-l01-6-1-1-1`).
- **Transport shapes (slab 5, the largest shrinks).** Along `eqToHom` degree frames, work on
  elements: one `eqToHom`-on-basis-single lemma with the object equality left free, plus the core
  formula at arbitrary degrees with `ha : a = …` hypotheses (179 → 15 lines, `port-cup-l08-1-1`).
  State a `termEntries`/`.toNat` branch residual as a lemma over bound `ℕ` arities with each
  `finCongr` proof a hypothesis, `subst` inside, `exact lemma … (by omega) rfl` at the caller
  (177 → 34, `port-cup-l09-1-1`). Extract a hand-rebuilt snake representative as an existential
  lemma and `obtain` it (−50 lines per δ-Leibniz proof, `port-cup-l09-1`). Again in slab 14: three copies over
  free degrees, 940 lines → two ~45-line lemmas (`port-profinitecup-l47-1`).
- **Read a residual goal with `extract_goal` under `set_option pp.proofs.withType true in`.** Run it in a truncated
  copy of the file (`lake env lean -DmaxSynthPendingDepth=3 .lake/scratch/X.lean`, ~13 s to line 1500 against ~60 s
  for the module): the `⋯ : T` proof types it prints are exactly the relabel equations to bind as frame hypotheses,
  and callers then close with `exact frame … _ _ _ (by omega)` (`port-cup-l10-1-1-1`).
- **`Fin.append` blocks and `Equiv.arrowCongr`.** `Equiv.arrowCongr_apply` is the unapplied `e₂ ∘ f ∘ e₁.symm` form;
  under `Fin.append` pass the recast block by values (`append_cast_right_apply`'s `hys`) instead of rewriting it
  (`port-cup-l08-1-1-1`).
- **Shrinks (slab 6).** A primed "generalised" twin of a section that uses nothing in between: move
  it up and make the special case a `toPrime` structure literal tagged `implicit_reducible`, so each
  law is `D.toPrime.law` (−430 lines, ~15 seams); derive an iso twin from the hom one by an `rfl`
  lemma `(isoX φ).hom = homX φ.hom`. A calc that only pastes squares across object spellings becomes a
  private lemma over an abstract `{C} [Category C]`, which dropped a `maxHeartbeats 800000`
  (`port-classformations-l10-1-1`); a generic iso-composite `have key` cured an `hb_timeout` (`port-profinitecohomology-l10-2`).
- **Shrinks (slab 10, sub-objects).** When a 100+-line proof applies a "global" hypothesis to a sub-object (a class
  module restricted to `K`), extract the sub-object statement with its own `[Finite K]` binder: the instance `let`s and
  the cardinality chase move with it, and the extraction compiled first try (~4 s; `port-classformations-l23-1`).
- **A `Nonempty (A ≃+ B)` theorem whose proof builds the equivalence.** Next time a consumer needs the projection
  property, extract the equivalence as a `def` + `_π` lemma in the theorem's module and prove the theorem as `⟨def⟩`;
  re-deriving it downstream is a copy the reviewer rejects (criterion 4; `port-classformations-l19-2`).
- **Shrinks (slab 8).** `have h := hcup.functorial …; rw [map_id …] at h; exact h` (or `simp only … exact h`) blocks are
  `tateCup_comp_map`/`tateCup_map_comp` (`TransportApi`) plus one two-cup fold (`tateCup_right_fold_pair`): collapse
  each to one `rw`; extract the fold before measuring length (`port-cup-l14-1`, `-l15-1`). When the three-questions
  answer says a seam-typed restatement removes the term-mode steps, do it in the same task: 3 builds, 95 → ~30 lines.
- **Test an extraction before rewriting the proof around it.** Tactic-local `∀`-`have`s (elementwise
  `cyclesMap_i`/`cyclesMap_comp`) moved out as private lemmas made the `simp only` that used them report "simp
  argument unused" (`port-profinitecohomology-l13-1`). Where a lifted lemma misses but the local `have` fired, see §8
  (indexing): pass it as a term (`have h := lemma k H`) or keep the local `have` (`port-cup-l10-1-1`, `-l10-1-1-1`).
- **Which inline `have` is the lemma to extract.** One that quantifies over its own `{H} [Group H] (M)`, or never
  mentions a local of the proof, is already a standalone statement: lift it before writing the three-questions
  comment (`PORT_STANDARD.md` rule 7; `port-classformations-l11-1`).
- **Extracting a `by_cases` branch (slab 6).** State `private theorem <parent>_<branch>` with the parent's statement
  plus the branch hypotheses, and move every `rw` the parent did *before* the split into each branch theorem, so the
  parent's goal is the original statement and each branch closes by `exact`; a python dedent script did all five
  branches green on the first build (`port-cup-l10-1-1`).
- **Grep the name before lifting a local `have` to a private lemma.** The file already had an
  `eqToHom_termIso_inv_single_coeff` with a different (`Fin.cast`) RHS; a clash surfaces only when the proof that
  used the local `have` is rebuilt against the other statement (`port-cup-l10-1-1`).
- **A repeated identity-pairing ladder step: state it once, in kernel form** (`P 𝟙 ≫ kernel.ι = (κ ▷ Y) ≫ iso`).
  Each `shiftDown` square is then one `rw (transparency := .implicit)` chain with `associator_naturality_*_assoc`
  (`port-cup-l11-1`).
- **Shrinks (slab 7).** Before extracting from a long proof, try an engine already in the file (`exact engine …`,
  then `with_implicit exact` for the residue): 69 lines and two planned lemmas became 11 (`port-classformations-l12-4`).
  Carry a sign `(-1)^n` as a scalar (`Linear.comp_smul`, `ε * ε = 1`): `rcases Int.even_or_odd` doubled two 170-line
  proofs (`port-tatenakayama-l21-1`). A proof copied across modules with only the coefficient changing goes to
  `CFT/ForMathlib/` over a bare `(M : Rep R Q) (τ : TopologicalSpace M)`; `git grep` the statement *shape* for copies
  (nine private copies, one renamed, became one public lemma; `-l13-2-1`, `-l17-2-1`; deleted names in landed files stay
  as one-line wrappers, §21). Slab 9's engines, each re-built inline at least once before someone grepped: the term
  topology `tateComplex.termTopology*` (`CFT/ForMathlib`, a fifth copy carried a declared seam), `limitAddEquivOfForgetIso*`
  (`ProfiniteCohomology/Tate.lean`), `exists_limit_lift_of_compact_fibres` (König/Cantor over a `ModuleCat` limit, −90 lines)
  and `exists_forall_mk_eq_of_isClosed` (`port-classformations-l19-1`, `-l19-2`, `-l20-1`, `-l21-1`). Before answering "(2)
  extract?" with "the degrees differ", state the lemma at `n` over `Fin (n + 1)`: `0 + 1`, `1`, `q + 1` all unify
  (`port-cup-l22-1-1-2`); two iterate proofs differing in family and step are one lemma with both as hypotheses
  (`port-profinitecohomology-l16-1`).
- **Shrinks (slab 10).** A `show … from rfl` restating `homologyMap (isoSc' …).hom = (homologyIsoSc' …).hom`:
  unfold the CFT def with `simp only [<def>, ShortComplex.homologyMap_comp]` and close with
  `simp [HomologicalComplex.homologyIsoSc']` (Mathlib's def is `homologyMapIso (isoSc' …)`): 56 → 7 lines
  (`port-duality-l22-1`).
- **Shrinks (slab 9).** Next time several proofs share one `let`/`have`/`congrArg` skeleton (four homeomorphism
  transports here), state one lemma over abstract topologies with continuity of `iso.inv.hom`/`iso.hom.hom` as
  hypotheses, passing the existing `Equiv.toHomeomorphOfIsInducing … ⟨rfl⟩` terms unchanged
  (`port-classformations-l19-1`).
  The `-l12-4` engine applied because two topologies `@[reducible] induced` across `@[implicit_reducible]` equivs
  with the same body are one construction: generic lemmas about one apply to the other by `exact`, no redefinition
  needed (`port-classformations-l12-4`).
- **Shrinks (slab 12).** A hand-built Kőnig fibre system (fibre functor + `nonempty_sections_of_compact_t2_cofiltered_system` +
  `isLimitEquivSections`) is `exists_limMap_eq_of_compact_fibres` against `(Functor.const J).obj M` at `limit.lift Q ⟨M, 𝟙 _⟩ x`
  (≈120 → 50 lines, `port-classformations-l30-1`). Hand-written continuity descents have engines: `scLayer_continuous_homologyMap`
  (47 flagged lines → 1), `groupHomology_map_continuous_of_tateLayer` for `tateNegIsoHomology` conjugates, the
  `tateComplex.termTopology_continuous_*` instances for a `tateTermTopo` term (`let := Fintype.ofFinite _` in the body; it also
  removes the file-level instance) (`port-classformations-l29-2`, `-l30-3`). Before writing "no lemma to extract", grep the
  key lemma (`grep -rn tateNegIsoHomology_hom_naturality CFT`) and `git grep -n mirroring port-source -- CFT`. A round trip
  repeated per degree and direction: state the cancellation once for `e` and a left inverse `e'` (`∀ g, e' (e g) = g`), not
  for `e`/`e.symm` (`port-profinitecup-l29-1`). Two theorems sharing a body (one is `⟨0, …⟩` of the other): derive one from
  the other in the first pass; a length comment saying "shares its middle third" is a rule-6 rejection (`-l30-1`).
- **Shrinks (slab 13): extract generically.** A > 100-line proof's closing `have <cycles identity>` or `congr 1` branch of
  eqToHom/iso bookkeeping, stated over arbitrary Reps/pairings (`NeZero` as instance arguments, eqToHom proofs inline),
  compiled first try and the call site matched by proof irrelevance (`port-profinitecup-l30-1`, `-l32-1`). A repeated
  dimension-shift induction stated over an arbitrary `Linear k` category with every object implicit pays the `.X₃`-vs-
  `Rep.res` defeq once in unification: three `.types false` markers went (`port-cup-l28-1-1`). Extract a limit-side
  naturality lemma's colimit dual in the same pass (`colimit.pre_map` restatements, `port-profinitecohomology-l32-1`).
- **Small traps (slab 12), each worth one failed build.** Applying a lemma as a term (`refine (lemma _).mpr`, terminal
  `exact`) still unifies at default transparency: it builds without a `.types false` marker and seamcheck reports a hidden FAIL
  (`port-classformations-l29-1`). A `respectTransparency false` marker can break an unrelated `rw [Rep.tensor_ρ, …]` in the
  same proof: repoint to the def's API lemma (`port-cup-l28-1`), or keep the seam declared with the `.types` variant, which
  leaves the `rw` working (`port-profinitecup-l32-1`). `(m+1)-1` vs `m` is not a missing API lemma: instantiate the
  existing one at the shifted degree and let `tateδ_eqToHom` move the cast (`-l28-1`). `rw [induced_compose]` on a
  `@[reducible]` layer topology matches the LHS first: pass `(f := e)` (`port-classformations-l29-2`). `Category.comp_id` at
  a `let`-bound `ModuleCat` object: `exact (Category.comp_id _).symm`; `limit.π _ V x'` with a placeholder diagram inserts
  no coercion ("Function expected"): name the diagram (`-l30-1`). `mono_comp' inferInstance …` fails where named `have`s of
  the instances work (`port-profinitecohomology-l27-1`). `reassoc_of% h` leaving `(f ≫ g) ≫ k` means an object seam:
  close with `congrArg (a ≫ ·) (….trans (Category.assoc _ _ _).symm)` (`-l28-1`). A `have h : <restated> := lemma …` that
  only fixes `↑(1 : ℕ)` vs `(1 : ℤ)` stays (direct `rw` misses); a one-shot `have` whose type is an unfold goes into the main
  `rw` chain (−25 lines, `-l29-1`). A terminal `rfl` after `simp only [ModuleCat.hom_tensorHom]` on `TensorProduct.map … (x ⊗ₜ y)`:
  add `ModuleCat.MonoidalCategory.tensorHom_tmul`, `LinearMap.id_apply` (`port-profinitecup-l27-1`). Replacing a private
  helper by a generic lemma: keep the private declaration as a one-liner, sigdiff counts its removal (`port-classformations-l30-3`).
  A verdict citing "the row that named it" is measured by toggling the tag and diffing two seamcheck JSONs (`port-cup-l28-1`).
- **Generic cores and long-proof splits (slab 14).** A port-source module that is a landed proof with one parameter generalised:
  extract the generic core into the landed module (−120 lines, `-l35-1`). Split a > 200-line proof along its own `have hL`/
  `have hR` blocks, `set` locals expanded in each statement and re-`set` inside (336 → 69 + 109 + 92, first try, `-l48-1`).

---

## 14. Sweeping scoped `set_option`s mechanically

`dashboard/tools/sweep_set_options.py` retests every scoped `set_option … in` for removability
(Part III §C6). The method, and what each part protects against:

**Per file, on a temp copy, against the current `.olean`s.** Each file is elaborated with
`lake env lean --json` on a copy in `.lake/sweep/work/`, never in place — the IDE's Lean server
would otherwise recompile on every probe. Imports resolve through `LEAN_PATH` to the existing
`.olean`s, so the build must be up to date and consistent with `HEAD` before a sweep. Every
candidate text is regenerated from the committed file (`git show HEAD:`) plus a set of removed line
indices; no transform reads its own output (§3.1).

**Pass the lakefile's `[leanOptions]` explicitly.** `lake env lean` sets `LEAN_PATH` and nothing
else: `maxSynthPendingDepth`, `weak.linter.mathlibStandardSet`, `relaxedAutoImplicit`,
`pp.unicode.fun` from `lakefile.toml` are *not* applied. Without them one file failed its baseline
outright (an instance search that needs depth 3), `linter.*` suppressions were removed "safely"
because the linters were off, and 10 accepted removals broke the real build (§F10).

**Reject on any of four signals, compared against a baseline compile of the same file:**

1. an error;
2. a warning whose text is not in the baseline (error cascades are ignored while errors exist, and
   re-checked once the erroring flags are restored);
3. **statement drift** — a `run_cmd` block (`dashboard/tools/sigcheck.lean`) is appended to every
   compile and logs, for each declaration of the module, a hash of the `pp.all` type and of the
   proof-erased value. Any hash that differs from the baseline rejects the removal *even though the
   file compiles*. The drift caught in §C6 was in three `@[reassoc]`-generated lemmas whose
   statements (a `Category.assoc`-normalised form) re-elaborated differently; their parents did
   not change. Appended code lands after the file's `open`s: write it **fully qualified** —
   a bare `some` was ambiguous (`Finsupp.some` vs `Option.some`) in 9 of 91 files;
4. a slowdown of the flagged declaration, measured with `-Dprofiler=true` per declaration:
   rejected when `after > 2 × before` **and** `after − before > 1 s`. In §C6 this never fired
   (dropping `respectTransparency false` does not slow proofs; it either works or fails).

**Search order.** Try all flags at once (2 compiles settles most files); if every failure is
attributable to a removed flag — the error position falls inside its declaration, or the drifted
name is its declaration — retry without those; otherwise fall back to a sequential greedy pass in
file order, each step compared to the baseline, which also catches intra-file cascades. 16 of 91
files needed the sequential pass; the 50-flag file took 50 compiles at ~30 s.

**Apply last, and verify the file still matches the snapshot.** Results are written per file; the
`apply` step re-reads the tree, refuses any file whose hash differs from what was swept, and only
then deletes lines. The real `lake build` afterwards is still the final oracle.

**Attribution sweeps: freed, or dead all along?** (§C17–§C19)
- Use two built trees, one with the change and one without.
- Screen each debt kind by stripping all of it, then test items one at a time. A
  `set_option … in` covers only its own declaration, so for flags strip-all equals single
  removal.
- For items inside declarations that already error, append a renamed copy of each declaration,
  attributes stripped, with exactly one item removed. One compile then tests every item in its
  original context.
- Replace removed lines with blanks so line numbers stay put.
- Compile both texts in both trees (Part I §4, attribution).

**Hashes, and what they cover.**
- `sigcheck.lean` drops private declarations and hashes `pp.all` strings, which elide. When an
  edit lands in a private declaration, add an `Expr.hash` over every constant of the module,
  private ones and `_proof_N` included.
- State the coverage of any whole-environment hash. Iterating
  `env.header.moduleData[m].constNames` includes private names, `_proof_N`, `eq_N` and
  `congr_simp`. One tool over `env.constants.map₁` missed every `.eq_N`, and another hashed
  non-theorems only. Run the hash twice to confirm it is deterministic.
- Classify auto-generated constants before calling a diff drift:
  - `simp only` creates `congr_simp` lemmas on demand;
  - `rw [f]` materialises `f.eq_1`, and `unfold f` does not;
  - deleting `simp` proofs removes `_simp_1_*` auxiliaries;
  - `_proof_N`/`_abel` helpers renumber.

  Lean accepts duplicate auto-generated theorems on import.
- An edit to a proof embedded in a statement, such as a subtype literal's membership proof,
  changes the raw type hash. Accept it only when the proof-erased type hash is identical
  (§C20).
- `lake setup-file <file>` prints the options a file is built with.

**Probe variants obey Lean's layout.**
- An `erw` → `rw` replacement keeps the tactic's column: write `rw ` (padded after), not ` rw`.
- A multi-line `change` re-inserted after `with_implicit ` needs its continuation lines shifted
  right by 14 columns (`checkColGt`), or joined onto one line.
- A probe's own parse error is not a verdict.
- When inserting per failing error, dedupe by enclosing declaration.
- Build a verifier for a sweep's proposals from the sweep's own renderer and scanner, so each
  edit is tested exactly as it would be applied. Validate the verifier on a file with known
  verdicts.
- A source review (2026-09-26) found defects in `sweep_erw.py` and in `generate.py`'s
  declaration finder. Re-test the sweep's verdicts before applying them. The defect list is the
  open item "Defects in the dashboard's tools" in `dashboard/roadmap.json`, not here.

## 15. Profiling one slow declaration by heartbeats

**Tool.** `python3 dashboard/tools/hbprof.py <file> <decl>` (Part I §13's option trap is handled:
it elaborates under the lakefile's `[leanOptions]`). It copies the file truncated after the
declaration, puts `set_option trace.profiler true` + `trace.profiler.useHeartbeats true` +
`set_option diagnostics true` in front of the declaration's `set_option`/attribute/docstring
stack, reads the profiler's root `[Elab.command]` node plus the `[Elab.async]` proof node, and
aggregates the trace tree into: total heartbeats; heartbeats **per tactic step**;
instance-synthesis goals, top-level `isDefEq` problems and `whnf` targets ranked by cost; and the
`diagnostics` counters (which constants were unfolded, how often). Nothing in the working tree is
touched. `#count_heartbeats` is not used: Edison found it unstable and sometimes misleading.

**Units.** 1 unit = 1000 raw heartbeats, the scale `maxHeartbeats` is written in. Profiler
heartbeats are for *comparing* two texts, not an operational budget. They include tracing
overhead: trace-node allocation counts, so the threshold shifts elaboration figures, though not
kernel figures. 330M raw profiled corresponded to a `maxHeartbeats` need of about 220,000
(§C13). Get a budget by bisecting `set_option maxHeartbeats N in`, one file per budget;
`maxHeartbeats 0` means unlimited.

**Async trap.** Theorem *proofs* are elaborated asynchronously: their cost sits in a separate
top-level `[Elab.async] [N] elaborating proof of <name>` node, not under the `[Elab.command]`
root of the declaration (a `def`'s value is synchronous and *is* under the root). Reading only the
root under-reports a theorem by everything but its statement — `conj_mul`'s root was 350 while
its proof was 1 206 501. `hbprof.py` adds the async nodes since 2026-08-30; in hand-made
`trace.profiler` runs, grep for `Elab.async`, and keep `trace.profiler.threshold` below the proof's
cost or the node is filtered out silently.

**How to read it.** Three numbers answer most questions:

* *header vs value*: if the header (statement) dominates, the cost is in elaborating the
  statement — instances and coercions in the type — and no proof change will help;
* *the per-tactic list*: one tactic almost always owns >50 % of the value; that is the one to
  rewrite;
* *the defeq/whnf tables*: a problem of the form `?ρ =?= …` or `(f ?a) =?= (g b)` with a large
  count of `Non-easy whnf: <abbrev-headed term>` means a lemma's LHS pattern is being unified
  against a term whose head is hidden behind reducible definitions — every candidate match
  re-unfolds the same layers.

**The pattern this found (§C9).** `Rep.quotientToInvariants`, `Representation.quotientToInvariants`,
`toInvariants` and `Rep.of` are all `abbrev`s; `ofQuotient` is a `Con.lift`, and its
`ofQuotient_coe_apply` is `rfl`. A nested `(A.quotientToInvariants H).quotientToInvariants S`
therefore has *no visible head symbol* at reducible transparency: `simp` and `rw` see the `.ρ` of
an `abbrev` of an `abbrev` of `Rep.of`, and every lemma whose LHS is `(ofQuotient ?ρ ?S) ↑?g`,
`(subrepresentation ?ρ ?W ?h) ?x` or `↑((e : _ ≃ₗ _) ?x)` costs thousands of heartbeats to match,
mostly in `checkTypes` on the `?ρ` assignment (the type `Representation k _ ↥(invariants …)` is
compared through `Set`/`SetLike.coe`/`DFunLike.coe`). Unfolding the equivalence
(`simp [QuotientGroup.quotientQuotientEquivQuotient]`) or the abbrev itself in the simp set makes
it worse — the latter re-synthesises `Representation.IsTrivial` for the exposed `ofQuotient`
(22 000 heartbeats of instance search in the original proof; that was the reason for its
`synthInstance.maxHeartbeats 800000`).

The rule: **when both sides reduce on representatives, prove it definitionally on
representatives.** After `QuotientGroup.induction_on`, `e.symm ↑a = ↑↑a` is `rfl`
(`quotientQuotientEquivQuotient` is `MonoidHom.toMulEquiv _ (QuotientGroup.map …)` and
`map`/`lift` reduce on `mk`), and both invariants layers act by `A.ρ a` on the underlying vector,
so the equivariance is `LinearMap.ext fun _ => Subtype.ext rfl` — even a bare `rfl` works. The
  (Under the port's seam standard that `rfl` is an upstream seam: see §8's `Rep.subrepresentation` recipe.)
elaborator then checks one defeq instead of searching for a rewrite path through it. Corollary
for reading old proofs: a `have he : … := by simp […]` that the following `simp` never mentions is
dead weight, and a `simp [<abbrev>]` on a `Rep.of`-built object is the signature of this trap.

**Is a default-transparency `rfl` "defeq abuse"? Measure what it unfolds.** The honest test is
the *tactic* `rfl` under `with_reducible` / `with_reducible_and_instances` / `with_implicit`
(Lean 4.34: reducible ⊂ instances ⊂ implicit ⊂ default). Do **not** test with
`with_reducible exact Subtype.ext rfl` — a term-mode `rfl` inside `exact` passes under
`with_reducible` even when the tactic `rfl` fails at every level below default (observed on
`infTransCoeffIso`; the same `with_reducible exact rfl` on the bare `he` equation fails). To find
*which* definitions a default `rfl` sees through: run `set_option diagnostics true` (its
"unfolded declarations" list is the non-reducible set), then re-run the tactic `rfl` under
`with_implicit` with `attribute [local implicit_reducible] <candidates> in`, leaving one out at a
time. For §C9 this gave exactly 19 definitions, 18 of them guarded by a Mathlib `:= rfl`/`simps`
lemma (`ofQuotient_coe_apply`, `Con.lift_coe`, `Quotient.liftOn'_mk''`, `subtype_apply`,
`codRestrict/domRestrict/coe_restrict_apply`, `subrepresentation_apply`, `mk'_apply`, `lift_mk`,
`map_mk`, `toMulEquiv_symm_apply`, `coe_toMonoidHom`, …) plus the repo's own `simps` lemma; the
one unguarded step was the delta-unfold of `QuotientGroup.quotientQuotientEquivQuotient` (Mathlib
has *no* lemma about the group version; the `RingCon` version has `_mk_mk`/`_symm_mk`). That is the
step to isolate as a named lemma — and to upstream. Mathlib itself proves this exact definitional
stack by `rfl` (`Representation.quotientToInvariants_lift := ⟨Submodule.subtype _, fun _ ↦ rfl⟩`,
`Rep.resOfQuotientIso := Iso.refl _`), and `respectTransparency`/`#defeq_abuse` concern implicit
arguments, not an explicit goal closed by `rfl`.

Robustness is asymmetric, and both failure modes are loud: a definitional proof breaks if an
unfolded `def` is made `@[irreducible]` (the simp proof survives); a simp proof breaks if the
`abbrev`s it matches through are demoted to `def` (the definitional proof survives). The only
*silent* failure mode is the one §C7 guards against — a `simp only` list with dead entries and a
terminal `change`/`exact` doing unstated work. A bare `Subtype.ext rfl` states exactly what it does.

**The `rw→exact` flag-in-disguise — a `respectTransparency` flag that `exact` can "absorb" (§G1,
2026-10-11).** A `rw`-chain ending in the tactic's terminal auto-`rfl` runs that `rfl` at *reducible*
transparency; when a flag props it up, the flag is supplying the extra transparency the `rfl` needs to
cross a diamond. Splitting the terminal rewrite out — `rw […]; exact <lemma>` with the last rewrite's
target lemma — lets you *delete the flag and still build*, because a plain `exact` elaborates its
argument against the goal at **default** transparency, i.e. it quietly does exactly what the flag did.
This is **hiding**, not a reduction (the flag is gone from source but the defeq crossing is not), and
unlike the `exact rfl` caution above, for a **named lemma** `with_reducible exact <lemma>` *is* a valid
probe: the lemma's conclusion must unify with the goal at the ambient transparency, so under
`with_reducible` it fails iff the two sides differ by a non-reducible defeq. The 4-variant honesty probe
(§F40, §G1): (A) merged `rw`+flag, (B) merged `rw` no flag, (C) `rw`; `with_reducible exact <lemma>`,
(D) `rw`; plain `exact <lemma>`. An **honest** reduction needs **C** (reducible) or **B** (merges into a
flag-free `rw`) to pass. If only **D** passes — the measured result for `H0Iso_hom_eq_groupHomologyIso`
across the Action/Rep `.hom` diamond — restore the flag and annotate it `upstream`; the honest reduction
would be an upstream `@[simp]`/reducible seam at the goal's spelling, not a transparency the `exact`
smuggles in.

**Accounting.**
- Nested command roots are counted once: a `lemma` and the `theorem` it expands to, or an
  `omit … in`.
- Keep elaboration (command plus async proof), kernel (`addDeclCore`) and linters apart. An
  early §C14 table double-counted every `lemma` and dropped roots below the threshold.
- `-DElab.async=false` puts each proof under its command's root, at the price of an unrealistic
  wall time.
- Per-declaration `-Dprofiler=true` lines go to stderr, not into the `--json` stream.
- Whole-file traces can exhaust memory (exit 137). Thresholds below about 1M raw can run for
  more than ten minutes. Profile one declaration, or raise the threshold.

**Measuring a fix.**
- The "before" number is the *new* text with only the fix reverted, never the old text's
  number. §C12's 281,605 units came from a different mechanism.
- Test each site of a claim like "at each use" separately before writing it down. Only one of
  six ascriptions was load-bearing.
- To locate a regression between two variants, profile texts that differ only in the one
  change, and slice out any field the cut-off hid.
- A site comment's or annotation's diagnosis is unverified until a trace confirms it (§8,
  §C13).
- Fixes that removed heartbeat markers in the slab-15 window: scope a `rw [foo_apply]` over big carriers with `conv_lhs => rw […]`
  — `kabstract` tries every same-head `DFunLike.coe` and each failed `isDefEq` unfolds the other side's equivs (349k → 92k,
  `port-debt-classformations-tateprofinitezeropadicbridge-1`); write an iso-composite `def` body as `(e ≪≫ f.symm).hom`, not
  `e.hom ≫ f.inv` (232,864 → 981, still `rfl`-equal, `port-debt-profinitecohomology-homologyrestrictionshapirocoeffalignmentdegonenaturalitypush-1`).
  Degree-spelling `congrArg`s and statement-text costs: `port-debt-cup-diagonalchain-1`'s notes.
- Slab-20 window. A statement that inlines `letI`/`haveI` proofs: profile with `useHeartbeats` at threshold 1000000 (hbprof.py
  exceeded 590 s); a `rw` whose traced children are a few % of its cost pays `kabstract`/motive work over the inlined proofs —
  `refine (lemma …).trans ?_`/`congrArg` chains, `have` for `set … with` (51k alone), and a small `rfl` equation on the
  differing subterm for a 40-line ascribed `have` dropped both flags (292k → 73k, `…-cofinallayerhomtnnonposasidetransportrecon-1`).
  A `maxRecDepth` on `ext x` into an `Additive _` codomain is `ext` iterating `Additive.ext`: `refine ModuleCat.hom_ext
  (LinearMap.ext fun x => ?_)` (`port-debt-foundations-hminustwonaturality-1`).

**`Rep`-level goals** (promoted from §C9).
- A goal built from `Rep.of`-abbrevs is closed by `rfl` or by `dsimp only [named lemmas]; rfl`,
  never by `change` or by `simp [<own def>]`.
- Anything that needs `simp` becomes a `Representation`-level lemma, lifted once. The carrier
  fields of a `Rep` (`hV1`/`hV2`) meet `Submodule` instances in every lemma match and re-walk a
  42,000-character carrier. simp's `dsimp` normalises terms, not the types of local variables.
- Use `.1` rather than `(… : A)` coercions to avoid `CoeT`/`CoeFun` searches.

## 16. Coefficients: prove over a general ring, specialise at the consumer

Learned on `DimensionShift.lean` (Part III §C16), where the dual clause and the duals of `I_G`
and `J_G` had been proved over ℤ only. This was the reason Edison gave: "we do not need ZDual at
all, everything should work over a general CommRing; this is why group cohomology is not set up as
a ℤ-module". The same holds for universes: a lemma stated at `ProfiniteGrp.{0}`/`ModuleCat.{0} ℤ` is generalised under a
new name and the old one becomes an `@[implicit_reducible]` specialisation — the statement gate stays green and no proof is
duplicated (`port-classformations-l18-1-1`).

**The `Rep ℤ` diamond.**
- **Two instances.** A `Rep k G` bundles its own module structure, `A.hV2 : Module k A.V`. At
  `k = ℤ`, Mathlib also supplies `AddCommGroup.toIntModule`. The two are propositionally equal
  (`Module ℤ` is a subsingleton), but they are not defeq for an abstract `A`.
- **What breaks.** Any `Module ℤ …` instance problem written by hand finds `toIntModule`, while
  every lemma elaborated from the `Rep` API uses `hV2`. So each of these silently fails to match:
  - a `[Module.Free ℤ A.V]` or `[Module.Injective ℤ V.V]` binder;
  - `inferInstance : Module.Free ℤ (augmentationIdeal ℤ G).V`;
  - a `(φ : M.V →ₗ[ℤ] V.V)` binder;
  - an explicit `forget₂ (Rep ℤ G) (ModuleCat ℤ)`;
  - `(ind A).ρ.norm x τ = …` written over ℤ;
  - `groupCohomology.mapIso`'s `e'` argument at `k = ℤ`: state the helper over a general `k`; `Representation.equivOfIso
    (asIso φ)` gives the linear equivalence (`port-profinitecohomology-l30-1`).

  A Mathlib-only control (`(A : Rep ℤ G) … A.ρ.norm x = A.ρ.norm x := rfl`) fails the same way,
  so this is Mathlib's, not ours.
- **The old workaround, now retired.** Seven `attribute [-instance] AddCommGroup.toIntModule in`
  sections, `attribute [local instance 100000] Rep.hV2`, and ℤ-only restatements of general
  lemmas. It was a second source of `respectTransparency` flags and spellings.

**The rule.**
- State over `[CommRing k]` or weaker. Instantiate `k := ℤ` only at the call site, and let the
  general lemma elaborate its own instance problem.
- Do not write ℤ-module binders by hand. If one is unavoidable, pin it with `letI := A.hV2` or
  `@Module.Free ℤ _ _ _ A.hV2`, or bridge with `convert inferInstance; exact Subsingleton.elim _ _`.
- An implicit `k` that nothing in the call determines needs `(k := ℤ)`.
- A local `eqToHom`/carrier helper that elaborates `.toLinearMap` at ℤ: state it over `{k H : Type} [CommRing k]
  [Monoid H]` and pass the target object explicitly (`(W := Rep.res …)`); with `W` left to unification the `exact`
  fails with an identical-looking "Application type mismatch" (`port-duality-l21-1`).
- An `_apply` lemma stated under `letI` module instances does not `rw` into a goal elaborated under tactic `let`s
  ("Did not find an occurrence of the pattern"): use it as a term, `have h := lemma _` (`port-duality-l09-1`).
- `Rep.hV2` carries instance priority 1100 in Mathlib itself (#44219, in since §B3; it was staged
  here as `CFT/ForMathlib/RepresentationTheory/Rep/Basic.lean`, §C17). `ModuleCat.isModule` has the
  same priority. A hand-written `Module ℤ` binder over a `Rep ℤ` carrier therefore elaborates with
  `hV2` and matches the API. Never scope such a priority locally: `attribute [local instance 1100]
  Rep.hV2 in` on one declaration changes its statement's instance, and a caller in another file
  fails with `failed to synthesize Module.Finite ℤ ↑B`.
- **Port-source at `k = ℤ` (BUMP A.1 sites).** Delete its `attribute [local instance N] Rep.hV2`
  lines first: dead since §C17 except a few `Module ℤ` pins on `quotientToInvariants` carriers
  (`port-profinitecup-l07-1`). When golfing, do not lift a `have` over `Representation.norm ρ w` or
  `.hom.toLinearMap z` into a top-level lemma (it elaborates at `toIntModule`): state it at the
  `.hom y` level (`port-duality-l07-1`). A `LinearEquiv` between `Rep` carriers is not
  `LinearEquiv.ofEq`: `Submodule.module` vs `hV2` makes it ill-typed (`port-classformations-l07-1`).
  Two `ℤ`-actions on `ModuleCat ℤ` morphisms: a generic-`k` lemma at `k = ℤ` uses `ModuleCat.instSMulHom`, a literal
  `(n : ℤ) • f` `instSMulIntHom`; bridge with `ext x; exact int_smul_eq_zsmul _ _ _` (`module` gave a kernel type
  mismatch). A def built `by rw [Subsingleton.elim …]; exact f` across the diamond is an `Eq.mpr` transport: rebuild it
  as `@LinearMap.mk` with `map_smul'` from `int_smul_eq_zsmul`, so its apply lemmas are `rfl` (`port-tatenakayama-l21-1`, `-l22-1`);
  an equiv as `(AddEquiv.refl N).toIntLinearEquiv (modM := m₁) (modM₂ := m₂)`, so its `_tmul` lemmas are `rfl` (`port-duality-l54-2`).
- **Coercing `n • ⟨y, h⟩` out of a submodule with `n : ℤ`.** `((n • ⟨y, h⟩ : S) : M) = n • y` is
  `AddSubgroupClass.coe_zsmul`; `SetLike.val_smul` fails, there is no `SMulMemClass … ℤ …` instance
  (`port-classformations-l06-1`).
  - Next time a port-source file carries `attribute [-instance] Rep.hV2` (so `toIntModule` wins module-wide), replace
    it with one named `local instance` of priority above 1100 on `Rep ℤ G` returning `AddCommGroup.toIntModule`: the
    661-line `TateNakayama.SplittingModule` built unchanged, where deleting the attribute gave ~30 errors
    (`port-tatenakayama-l22-1`).
  A `Rep ℤ` coefficient leg that needs `LinearMap.ext` and hits `AddCommGroup.toIntModule` vs `.hV2` ("synthesized
  type class instance is not definitionally equal"): `refine DFunLike.ext _ _ fun z => ?_` (the `FunLike` instance is
  unified from the goal, nothing synthesised at ℤ), not `letI : Module ℤ _ := _.hV2` pins; `let` for `letI` fails
  too: the let-fvar instance breaks the next `rw [Rep.hom_comp_toLinearMap]` (`port-duality-l21-1`). Where an internal-hom
  carrier (no `DFunLike`) meets the clash: `Rep.hom_ext (DFunLike.ext _ _ fun x => Subtype.ext ?_)` outside, then
  `@LinearMap.ext ℤ ℤ _ _ _ _ _ _ (Rep.hV2 _) (Rep.hV2 _) _ _ _ fun b => ?_` on the ihom vectors (a `_` slot is synthesised as
  `toIntModule`), pointwise lemmas stated as `(show A.V →ₗ[k] B.V from f.hom φ) a = …`; it refuted two `difficult` verdicts (§F45).
  The named form `LinearMap.ext (R := ℤ) (M := A.V) (M₃ := C.V) fun b => ?_` does the same (the codomain binder is `M₃`); a
  pure-tensor step that fails at `IntertwiningMap.tensor_apply` takes the generic-carrier `CFT.Cup.tensorHom_apply_tmul`, and a
  `Subtype.val` is pushed through a morphism at linear-map level *before* `ext` (`port-slab-18-followup-1`).

**Explicit bases instead of the PID route.** Over ℤ, freeness of `I_G = ker ε` and `J_G = coker N`
came from "a submodule of a free module over a PID is free", plus Noetherian finiteness and a
torsion-free quotient. That route exists only over a PID, and it needed the `hV2` priority hack.
The explicit basis is shorter and works over any ring:
- `restrictNeOne : k[G] →ₗ ({1}ᶜ →₀ k)` and `extendNeOne` go the other way.
- `restrictNeOne ∘ incl` is bijective on `I_G`, giving the basis `{[g] − [1] : g ≠ 1}` for any
  monoid `G`.
- `π ∘ extendNeOne` is bijective onto `J_G`, giving the basis `{π[g] : g ≠ 1}` for finite `G`.
- `Module.Free.of_basis` and `Module.Finite.equiv` give the instances, and Mathlib then derives
  `IsTorsionFree` over any domain for free (at literal ℤ a hand-written instance problem hits the
  diamond above; pin with `letI := (augmentationIdeal ℤ G).hV2`).

When a structure theorem needs a PID or a field, look for the basis first.

**Where the assumption boundaries fall** (measured by whole-file probes, §C16):

| needs | because of (Mathlib) |
|---|---|
| `[Semiring k] [Monoid G]` | `structure Rep`, `Representation.coindV` |
| `[Ring k]` | cokernels and kernels in `Rep` (`Abelian` is stated at `Ring`), `Rep.leftRegular`, `Rep.trivial k G k`, `forget₂ … (ModuleCat k)` |
| `[CommRing k]` | the monoidal structure, `⊗`, `Rep.ihom`/`MonoidalClosed.pre`, `Module.Dual`, invariants and coinvariants, `Rep.coind`, `groupCohomology`/`groupHomology`, Tate cohomology |
| `[Group G]` | `ind` (the action uses `σ⁻¹`), `Rep.ihom`, `normElementHom` (N_G must be translation-invariant) |
| one universe for `k` and `G` | the monoidal/closed structure on `Rep k G` (carrier in `k`'s universe) combined with `ind A = (G → A)` (carrier in `G`'s universe); `augmentationHom`/`normElementHom`, which join carriers `MonoidAlgebra k G : Type (max u v)` and `k : Type u`; `Rep.standardComplex` |

- **Weaken by splitting sections, not by per-declaration binders.** `variable [Monoid G]` followed
  later by `variable [Group G]` places `[Finite G]`, if it came first, before the group instance.
  Declare the algebraic class before `Finite`, so positional `@`-applications keep Mathlib's
  order.
- **Universes too.** `Rep.ihom` accepts an argument in another universe, so a statement about
  `(Rep.ihom (Rep.leftRegular k G)).obj (Rep.trivial k G k)` can take `{k : Type u} {G : Type v}`
  even though the file's section says `{k G : Type u}`. Check the section `variable` lines of
  *upstream* files as well: in §C16, three of them (IhomShortExact, StandardResolution,
  DualStandardComplex) were the only reason for a shared universe downstream.

**The `CharacterModule` diamond is intrinsic.** `Module R (CharacterModule A)` is defined by
precomposition, `(n • f) a = f (n • a)`. At `R = ℤ` it agrees with `AddCommGroup.toIntModule`
only through `map_zsmul`, never definitionally, not even under `with_unfolding_all` (§C17).
- **Keep that spelling out of statements.** A hand-written `→ₗ[ℤ]` type, `ModuleCat.of ℤ` and
  `.toLinearMap` all re-synthesise `toIntModule`, and so does `ModuleCat.ofHom_apply` under the
  strict flag. Use `ConcreteCategory.hom_ofHom` and the `LinearEquiv`/`CharacterModule.congr`
  lemmas.
- **Bridge provably equal instances with an iso that reduces:**
  `(AddEquiv.refl _).toIntLinearEquiv.toModuleIso`, not `eqToIso (Subsingleton.elim …)`. The
  latter does not reduce, and it forces helper lemmas and `erw`; the swap deleted five helpers
  and four `erw` sites.
- **Build equivalences with instance-agnostic constructors** such as
  `(AddEquiv.ofBijective e hbij).toIntLinearEquiv`, not with `hmod ▸` casts.

**Why `toIntModule` wins, and what a priority cannot do.**
- At equal priority, `synthInstance` tries candidates from the end of its list. That is why
  `ModuleCat.isModule`, and now `Rep.hV2`, carry priority 1100.
- `AddMonoidHom.toIntLinearMap` is hard-wired to `toIntModule`. The `Pi` diamond
  (`Pi.Function.module` vs `toIntModule` on `G → B`) needs a cast.
- An instance attribute changes only what is elaborated after it; declarations already compiled
  with the old path, Mathlib's or ours, are unaffected. Restoring `priority := 75` locally did
  not rescue `Shapiro` (§C21). Test a priority change globally, in a file every module imports,
  and rebuild.
- At literal `k = ℤ`, bridge a hand-written `[Module.Finite ℤ A]` with every instance
  positional:
  `@Module.Finite.equiv ℤ A A _ _ (AddCommGroup.toIntModule A) _ A.hV2 _ (AddEquiv.refl A).toIntLinearEquiv`.
  The non-`@` form fails with "synthesized instance not defeq to inferred". The better fix is
  the general statement.
- Diamonds can be found semantically (§C17). Telescope each constant's type and record where
  every `Module ℤ X` instance argument came from. Then test pairs on one carrier with `isDefEq`
  at `.instances` and `.default`, under a heartbeat cap.

## 17. Kernel cost: when a file is slow because of defeq between spellings

**Symptom.** A module's time is dominated by the profiler's "type checking" and by `[Kernel]` nodes of
the heartbeat trace (§15), while elaboration is flat; the kernel's unfold counters (`set_option
diagnostics true`) explode on `DFunLike.coe`, `AddHom.toFun`, `HAdd`, `SMul`, `LinearMap.toAddHom`,
`ConcreteCategory.hom`. Since Lean `v4.34.0-rc2` (lean4#14806) the kernel no longer treats two terms as
equal modulo subterms it already proved equal, so every cross-spelling defeq is paid per occurrence.

**Localise.** Split the proof into standalone scratch theorems (each is kernel-checked on its own) and
read their `[Kernel]` nodes; the statement alone has a cost too (its "floor"). Heartbeats are
deterministic; wall times of single runs on a loaded machine are not.

**Fixes, in order of preference.**
1. Prove the fact once at the generality where both spellings are cheap to compare (an abstract linear
   abelian category instead of `Rep k G`), then instantiate.
2. Rewrite with equation lemmas stated in the target spelling (`…_eq_trans`) instead of unfolding a
   definition whose body carries abstracted instance proofs (Mathlib's `groupCohomologyIso`).
3. Avoid `rfl` for arguments whose type forces a different spelling of an index (`(by simp)` for a
   `ComplexShape.Rel` proof).
4. For `Rep k ↥H` (Mathlib #40156): reuse `[Group H]` lemmas at a single instance path; a statement that
   mixes `SubmonoidClass.toMonoid` and `Subgroup.toGroup` has a kernel floor no proof can remove.

**Why the kernel pays** (Lean v4.35 kernel source).
- `lazy_delta_reduction` compares arguments first only for regular-hint definitions.
  `Functor.obj`, `Quiver.Hom` and `CategoryStruct.comp` are projections with abbrev hints, so the
  kernel whnf's them fully: 7.3M for one object comparison, 82M for the functor.
- Its positive defeq cache covers only identical pairs, so two identical `rfl`s cost twice.
- Measured first-time costs within one declaration: about 7–15k khb per distinct
  cross-instance-path `Ext`-object comparison, and about 27k per `Functor.map` comparison.
- Definition bodies always have their non-atomic proofs abstracted into `_proof_N` constants
  (`AbstractNestedProofs`, with no opt-out), while statements keep the canonical instance
  proofs. When a canonical path contains a proof, as `Monoid ↥H` does after #40156, every
  unfolding of such a def pays a bridge. Mathlib's `groupCohomologyIsoExt` costs about 7.5M per
  unfolding whatever the tactic. Pay it once, in shared `_eq_trans` lemmas.

**Localising, continued.**
- Turn a `have` or a statement into an `axiom`. The difference bounds that step's cost, and the
  axiom version of a statement gives its floor. This bounded the hypothesis "`extδ`'s unfolding
  is the cost" to at most 10k (137k with the axiom, 147k without).
- To prove an instance-path mechanism, count instance-path constants in the declared type
  against those in the proof term's type: 70 `SubmonoidClass.toMonoid` / 64 `Subgroup.toGroup`
  in the type, against 6 / 128 in the proof term.

**Elaboration-side shapes that cut cost** (§C21):
- elaborate `have h := lemma args; exact h` without the goal as the expected type;
- read an iso off an existing lemma's statement rather than respelling it with universe
  metavariables;
- use one `rw` chain (`rw [← cancel_mono δ, …]`) instead of a `calc`/`Eq.trans`/`congrArg`
  ladder (a 7-step `calc` and one type-ascribed `have` beside it cost about 173M together);
- pass the statement's own right-hand side explicitly (`Iso.inv_hom_id_assoc _ h`);
- use `unfold f` rather than `rw [f]`, which also pays for a motive check (Mathlib definitions;
  for our own `dite` definitions `rw [f]`/`f.eq_1` avoids a seam and wins, §20 — for any non-recursive `CFT` def too:
  `unfold` deltas and leaves an `id` cast seamcheck charges to the def; keep `rw [f]` a separate step, since folded into
  `simp only [f, …]` the def stays load-bearing and `with_implicit` on the closer cannot see it, `port-profinitecohomology-l21-1`);
- pin universes (`Rep.coind.{u, u, u, u}`).
- when `rw [invLimEval_apply]` under a `⊗ₜ` times out at `isDefEq`, rewrite backwards with the composite's
  `_coe_apply` lemma (`← tateProfinite_zero_addEquiv_invLim_coe_apply`, `port-classformations-l33-2`).

**Traps.**
- Bundling a mixed-spelling map with its spec into a structure multiplies kernel cost, because
  the generated recursor, `noConfusion` and `sizeOf` each re-check the field (144k for the
  structure alone).
- A type ascription on a one-line `def` can halve repeated seam unification (16.82M → 9.33M),
  while explicit arguments made a sibling worse (8.19M → 11.39M). Measure both.
- `by rfl` for a structure-level equation cost 36M more in the kernel than `by ext; rfl`.
- A reducible `abbrev` (`continuousInf`, `homogeneousCochains`) is unfolded by the unifier before it compares a `.X₁`
  argument: spell the coefficient by its value (`A`, not `(contShiftUpShortComplex A).X₁`). One `rfl` between the two
  spellings exceeded 20000 heartbeats, the statement ≈45 s at 3.2M (`port-profinitecohomology-l09-1`).
- A functor-first rebuild can move cost from elaboration to the kernel: in §C14, elaboration
  fell 17 % and kernel time rose 162 %. Measure the kernel separately after any structural
  refactor.

Log: §C21.

## 18. Bump triage — reading a broken tree

Learned on the 1406-commit bump (Part III §B) and the routine ones after it (§B2–§B4).

**Setup.**
- Copy prebuilt oleans from a sibling checkout whose `lake-manifest.json` is byte-identical, and
  prove the harness with one green build. After the bump, `lake update` against a commit with a
  published cache downloads it. Confirm with `lake build --no-build Mathlib` that nothing will
  be built from source.
- Iterate with single-module builds (`lake build CFT.Foundations.X`, seconds). Run anything
  longer than the shell's two-minute limit in the background.
- After the toolchain moves, the owner's VS Code server keeps running the old one until
  restarted, so its squiggles are stale. Tell him to restart it, and rebuild the moved files in
  his tree so the editor does not recompile them on open. Its `lake serve`/`lean --worker`
  processes are not your builds.
- Land the toolchain bump as its own commit, separate from the cleanup it enables.

**Reading the error list.**
- **The first count is a floor.** `bad import` and failing roots skip every dependent. Fix the
  roots, rebuild, then plan (Part I §4: count modules cleared, not errors).
- **Count root causes, not errors.** Most `unknown identifier`/`unknown constant` errors come
  from one early failing declaration or one missing upstream name (89 of 244 at one point).
  Count from the error message bodies, not from a grep of the log with context: "58 errors
  mention `MonoidAlgebra`" was really 26 of 118.
- **Fix only the first error of a chain.** Lean reports only the first failure per elaboration
  unit. Errors downstream of a failed statement are secondary damage:
  - `Invalid field notation: Type of i is not known` next to a failing `single`;
  - `invalid argument name k` or `Unknown identifier` because the statement elaborated to
    `sorryAx` and auto-bound variable inclusion dropped `{k}`;
  - `declaration uses sorry` on a declaration whose dependency failed. Check the diff for a
    literal `sorry` before worrying.
- **A heartbeat timeout** (`whnf`, `isDefEq`) is usually a type mismatch the unifier cannot
  refute (`H →₀ k =?= MonoidAlgebra k H`). Raise the limit only to read the real mismatch, then
  drop the raise.
- **A `whnf` heartbeat timeout reported at a declaration's first line can be an unknown identifier** — a retired
  name (`infTransEquiv`) left inside the proof, not real cost. Raise `maxHeartbeats` once to read the name error,
  fix the name, drop the raise (`port-classformations-l15-5`).
- **What the log can fix.** `unsolved goals` prints the goal and can be fixed from the log. A
  bare `rw … did not find` usually cannot; do not burn build cycles guessing at it.
- **`No goals to be solved`** means Lean got stronger. Delete the trailing tactic; do not
  repair it.
- **The same signal from a linter.** Since the rc3 bump, `convert … using 2` closes its instance goals itself, and a
  `<;> exact Subsingleton.elim _ _` tail trips `unusedTactic`/`unreachableTactic`: delete the tail
  (`port-classformations-l08-1`).
- **The transparency pathology** looks like this: an `rw` pattern that prints identically,
  unsolved naturality squares, `simp made no progress`, or "target expression is not
  type-correct under the implicit transparency level". Try the scaffolding flag before
  diagnosing API drift, then re-run that sweep on every new frontier (§B).

**Fixing.**
- **Sweep an idiom change repo-wide.** When an idiom changes (`a g` → `a.coeff g`, a renamed
  lemma), grep the whole repo and pre-check the rest of that API family before rebuilding.
  `DoubleCoset.out_eq'` cost one full rebuild per file while it was grepped file by file (§B4).
- **Copy the migrated idiom.** Before hand-writing a fix, copy the idiom Mathlib's own migrated
  code now uses: grep `.lake/packages/mathlib` (`freeLift`, `Resolution.lean` unfolding
  `linearizeOfMulActionIso`, `simp [toSingle₀Equiv]`). A green sibling file in this repo may
  already handle the same goal.
- **A missing import file may be a move.** #41144 moved `ContinuousCohomology` to
  `RepresentationTheory/Homological/ContCohomology`. Repointing the import is not the fix: grep
  the dependents for every name they used from it, and confirm the new module defines each one.
  Dependents "compile" only while nothing downstream has been elaborated. Read the upstream diff
  before calling a port blocked (§B).
- **A deprecated alias can resolve** while its companion lemma was not aliased, and the
  target's arity can differ: `kernel.congr` → `kernelIsoOfEq` takes only the proof, and
  `kernel.congr_hom` is gone.
  `TensorProduct.induction_on` → `inductionOn` drops the `zero` alternative: delete that case rather than
  re-prove it (`port-cup-l12-1`).
- **Keep scaffolding flags until the tree is green** (§B), then retest each one. A flag added
  while the module also had a genuine type mismatch may have been masking the mismatch. A flag
  is not free either: one made a module worse (1 → 2 errors).
- **Keep breakage and new warnings apart in reports.** With `weak.linter.mathlibStandardSet`,
  the linter set moves with Mathlib, so a new warning on unchanged code is not bump damage. It
  still counts against the target (Part I §4, §F16).
- **Resolving a merge after a bump:** update docstrings and headers that name files deleted on
  the other side. Cold-build the merged tree in the clone, fast-forward the owner's checkout,
  and remind him to run `lake exe cache get`.
- **Lean 4.34 details met here:**
  - A term-level `match` on `Int` no longer reduces `n + 1` to `Nat.succ n`, so split every
    scrutinee the definition distinguishes (§13).
  - `LinearMap.comp_apply` is stated for `∘ₛₗ`, so `∘ₗ` terms need
    `simp only [LinearMap.coe_comp, Function.comp_apply]`.
  - A `to_additive` docstring is written `@[to_additive /-- … -/]`, not as a string literal.
  - `[Category* C]` is valid universe-polymorphic binder syntax.

## 19. Build time: measuring it and attributing a regression

Learned in the 2026-09-27 audit and §C21.

**What sets it.**
- Cold-build *wall* time is the import-graph critical path, not total CPU and not the core
  count; CPU time measures total work. Between the port and 2026-09-27, CPU fell about 20 %
  while wall time rose about 13 %, because two files on the path got slower.
- Removing debt off the critical path buys robustness, not speed. Compute a what-if critical
  path from measured per-module times to see which files are worth fixing and where the gain
  stops: after ShapiroGlue fell to 11 s, another chain was only 0.6 s behind.
- Proofs elaborate in parallel, so a file whose wall time is dominated by kernel checks barely
  responds to elaboration savings. Halving one such file's elaboration heartbeats moved its wall
  time only from 61.6 s to 57–60 s, so predict wall-time impact from the kernel total.
- Report wall and CPU time, and say which matters where:
  - a many-core cold build is bound by the critical path;
  - a few-core CI runner is bound by CPU ÷ cores;
  - an incremental rebuild is bound by per-file time.

  Give improvements as "27 % less time" and the speed-up ratio (1.36×) separately.

**Measuring.**
- Build separate clones per commit, never in the owner's tree. Run at least 3 cold builds per
  commit, alternating the order each round, on an idle machine. Pre-read the package oleans, and
  check that no Mathlib module was rebuilt.
- Run-to-run spread reached 11 s (≤ 5 %), so ±3–4 s steps are noise. The first build of a
  session ran about 9 s slow, and later phases about 5 s slower than earlier ones; never mix
  phases in one median.
- Compare user CPU. Sys time swung between 114 and 228 s per run.
- Lake prints module times of 10 s or more as integers, so a critical path computed from
  `Built … (t)` lines carries ±3–4 s of rounding.
- Wall times taken while agents compile are not evidence. Neither are single-file walls under
  `-DElab.async=false`, or times that include waiting for a compile slot. Report kernel
  heartbeats plus a quiet cold build. Sync the clone to the owner's current `HEAD` first.
- Have an independent agent recompute every headline number from the raw logs before it reaches
  a PR. The audit corrected the spread (±3 s → 11 s), a misattribution and the CPU metric.
- Per-module CI benchmarks (the closed PR #14):
  - CPU time is the primary metric, with a significance floor of 10 % + 3 s; always record peak
    RSS.
  - CI wall-clock differed by −17 % to +25 % on identical trees.
  - Hosted runners have no PMU, so there are no instruction counts.
  - `trace.profiler` totals cost 13–36× a build, which makes them unusable per commit.

**Attributing a regression.**
- **Rule a suspect out with a swap test before optimising it.** Replace only the suspect in an
  otherwise identical clone, and time both versions. The `linYonedaMap` defeq was a natural
  suspect for `ShapiroGlue`'s slowness. Swapping in the seam-free definition (§C23) left
  `ShapiroGlue` and `Shapiro` at the same times. The real causes were Lean's rc2 kernel change
  and Mathlib #40156 (§C21).
- A "main vs branch" comparison is confounded when the branch also bumps the toolchain. Time the
  intermediate commits and attribute each segment.
- A bump commit also edits files in its fix-up. ChangeOfGroup's 14 → 60 s sat entirely in a file
  that the bump commit itself had edited, so it was not upstream's. Check this before booking a
  regression as upstream.
- Profile deterministic heartbeats per declaration, kernel and elaboration apart, on both sides
  of a step where the source is byte-identical. Profile every module that moved at that step,
  not a panel chosen in advance; Shapiro and CorestrictionResolution were once left out.
- Bisect the upstream range with a Mathlib-only probe that reproduces the cost. Its `[Kernel]`
  heartbeats are bit-deterministic, at 6–10 s per point with no project build (65,730 →
  30,156,625 raw across one step). A twin under `set_option maxHeartbeats N in` turns the probe
  into a pass/fail test, because the kernel honours the limit.
- Bisecting the project itself across Mathlib needs source variants tied to the commits where
  APIs changed: staged ForMathlib names that clash once upstreamed, silent renames, arguments
  made implicit. Make the cache-completeness check look only at the import closure.
- Split a Lean part from a Mathlib part by building both Mathlib's last commit on the old
  toolchain and the toolchain-bump commit. Say "by elimination" when no revert build was
  possible.
- Before choosing a recovery, check how upstream responded. Mathlib answered the rc2 kernel
  change by removing defeq abuse in proofs (#43236; #41703 predates rc2 but is the same kind of
  fix), not by reverting. A global instance-priority revert would undo a deliberate upstream
  mitigation, and it needs an up-front warning (Part I §6).

## 20. Seams: measuring what a proof unfolds

A **seam** is a proof step that typechecks only because a plain `def` unfolds at `.default`
transparency. Marker counts (`set_option`, `erw`, `change`) get laundered: on 2026-09-29, 870
theorems of `CFT_clean` depended on such unfolding and only 227 carried a marker
(`PORT_STANDARD.md` §0). The port gate counts seams, with `dashboard/tools/seamcheck.py`.

- **The method.** Rerun the kernel's application rule on each theorem's *stored proof term*
  under `withTransparency .implicit` (argument types against parameter types, function types
  exposed as `∀`, nested arguments included). Recheck a failure at `.default`, record every
  non-implicit constant that unfolds, and minimise leave-one-out to the **load-bearing set** `L`.
  ≈2 ms per theorem after a 20–60 s module load; outliers: a large Mathlib `L`
  (`HomologyRestrictionShapiroMidSES`, ≈480 s), `Deflation.lean` (≈45 min, commit `f3b375735`).
  Next time an API lemma's natural home is `Deflation` (6870 lines, 362 dependents), put it in the nearest small
  module stating the same shape: editing `Deflation` adds ≈45 min of seamcheck to every gate run
  (`port-profinitecohomology-l20-1`).
- **Oracles that do not work.** `Meta.check` forces `.all`. Tactic-level `with_implicit` (§8)
  misses seams in application arguments, where the elaborator raises transparency (`exact ⟨…,
  rfl⟩` passes): fine inside a proof, wrong for auditing a stored term. A `local` tag does not
  help (§8, "Where a tag can live"). `rw [show … from rfl]` and `obtain` pass the tactic-level probe for the
  same reason and still fail the term-level check (`port-classformations-l17-3`).
- **Tool gotchas, each of which cost a session or a silent pass.**
  - A `run_cmd` holds back its messages *and* standard streams until it finishes, so a timeout
    discarded every row and the empty result read `hidden ours 0` (§F26). Stream rows to
    `$SEAMCHECK_ROWS` (one flushed line per declaration, pid-unique name) ending in a
    `SEAMCHECK-DONE` sentinel, so a legitimate `checked = 0` differs from a killed run
    (`UNMEASURED`).
  - CoreM's `try … catch` rethrows runtime exceptions (heartbeats too): use `tryCatchRuntimeEx`.
  - Parsing `L` from wrapped `MessageData` truncated it (commit `6028b9237`): emit rows.
  - `Meta.isProp` can throw and skip a declaration (`HomologyRestriction` read `checked = 0`,
    2026-09-29), and until `port-slab-02-finalize-1` the `internalName` substring filter skipped
    every `private` theorem and every user name containing `_eq_` (now Lean's
    `Name.isInternalDetail`, self-test `dashboard/tools/test_seamcheck_names.py`; +440 theorems
    tree-wide). Look at `checked` before trusting a clean module.
    Watch for the rows the private filter adds: 2 of 3 seams in slab 1's re-measure sat in private `_compat` lemmas
    closed by `rfl` or `simp only [<def>]` beside the wrapper `def` they characterise — tag that wrapper
    (`port-slab-01-remeasure`).
    Next time a filter or row format changes, measure the delta before landing: diff old vs new filter over each
    module's `moduleData[i].constNames` (import modules one at a time; two slab modules can clash on auto-named
    instances), then probe only the changed names with the template plus an `unless [...].contains n.toString`
    line (~20 min for 132 modules, `port-slab-02-finalize-1`).
    Watch for `env.contains` in a `run_cmd`: it is false for constants realized in the same file (reserved
    equation lemmas `f.eq_1`) while `env.find?` sees them; use `find?` in filters and self-tests
    (`port-slab-02-finalize-1`).
  - Find a marker (above the docstring, §9 trap 1) with `re.MULTILINE` over the whole attached
    block, excluding docstring prose; a 3-line window without `re.M` saw it only under two-line
    docstrings, and three docstrings were shortened to fit (`port-foundations-p15-seamtags`).
    `source_markers` still reads a docstring line starting with a declaration keyword (`class of …`) as a
    declaration, and a stray `-- … -/` after a proof re-attaches the previous marker: the marker lands on the
    wrong theorem (a false `declared` beside a real hidden row; `port-classformations-l17-2`,
    `port-profinitecohomology-l13-1`). Reword; check with `source_markers(Path(f))` from `dashboard/tools`.
  - `erw` and `change` do **not** declare a seam; counting them hid the `ihomPrecomp` seam §P1
    found. Any core `set_option … in` does (`maxRecDepth` too): compile without it first; 3 of 3
    such markers re-tested in slab 2 were dead (`port-slab-02-fix-4`, `-fix-5`), 8 of 16 in
    `port-cup-l08-1`, and BUMP-era `.types` markers in five more slab-5 chunks (one build each).
    Batch it: blank every candidate marker of a module in one scratch copy, map the errors to
    declarations, confirm the dead set with a second compile (`lake env lean`, no `.olean` touched):
    27 of 33 dead in one 60 s build (`port-cup-l10-1`), 18 of 46 in ~3 min against ~60 min of
    seamcheck, which cannot tell a dead marker from an elaboration-needed one (`port-ledger-hygiene-1`).
    A flag dead after a proof edit can still be its row's only *declaration*: re-read the row before deleting (`port-debt-profinitecup-rescupcompat-1`).
    Heartbeat bumps the same way (`sed -E '/^set_option (synthInstance\.)?maxHeartbeats [0-9]+ in$/d'` into the copy;
    14 → 5 in four ~25 s compiles, `port-classformations-l31-2`), and an all-`erw`→`rw` copy beside it (TateLES: 2 of 8
    options, 1 of 9 `erw` load-bearing, `port-profinitecohomology-l32-1`). A kept bump *declares* its row: when that row
    names `ours` constants or goes uncaptured, split the expensive step into its own lemma so the rest is measured (`-l31-2`).
    Compile scratch copies with `lake env lean -DmaxSynthPendingDepth=3` (the lakefile's option): without it
    spurious errors make dead markers look load-bearing (`port-classformations-l15-2`; 11 of 20 dead in 47 s
    with `xargs -P 8`, `port-profinitecohomology-l13-1`). Slab 8 again: 4 of 6 port-source markers dead
    (`port-profinitecohomology-l14-1`), all of them in `port-classformations-l16-4` — delete first, then decide.
    Slab 9: 6 of 7 dead once the module's wrappers were tagged (`port-classformations-l19-1`); a load-bearing one guarded
    a dead `have` (`port-classformations-l20-1`): check the failing step is used before keeping it.
    Headroom check for the kept heartbeat bumps, in the scratch copy above: put file-level `set_option maxHeartbeats
    150000` and `set_option synthInstance.maxHeartbeats 15000` (75 % of the defaults, §12) at its top and compile once:
    every declaration whose bump was removed must pass, or its bump goes back (`port-classformations-l31-2`).
    Inherited bumps sed-ed to 150000 in one compile: 4/4 (`port-classformations-l42-3`) and 7/7 (`port-profinitecup-l46-1`)
    obsolete. To lower a kept bound, compile one scratch copy per candidate bound in parallel (34 copies ~100 s). A bump on a
    *statement*: `#check` its defs under `pp.universes` first — one spare-universe pin removed three 800000 bumps
    (`port-debt-profinitecohomology-corlayercoefftransportdelta-1`, `-1-1`).
    With `shiftUp`/`shiftDown` and their short complexes tagged, all 25 section seals and heartbeat options of a
    Cup module were dead in one 12 s build; the only fallout is `rw`-closing `rfl`s on `.X₁`/`.X₃` junction goals
    (add `; rfl`; `port-cup-l15-1`).
    Next time you split a > 100-line proof whose theorem carries a marker, re-test the marker on each half (one
    targeted `lake build` per removal): only the algebraic half needed it, and its `.types` companion was dead
    (`port-classformations-l13-1`).
  - A `captured: false` row (minimisation failed; `needs` is the raw trace) is skipped by the
    gate but judged by the reviewer, so it needs verdicts — for the trace constants the irreducible probe below does
    not clear (§F37) — and, if declared, an annotation. Do not
    annotate the raw trace. If the default re-check hit "maximum recursion depth", re-run the
    template filtered to that declaration with a raised `maxRecDepth`: 11 names became 4, cleared by
    one rfl-API lemma (`port-slab-02-fix-2`). To show a trace constant `D` is not load-bearing,
    compile once with `attribute [local irreducible] D in` above the theorem (~20 s,
    `port-slab-02-fix-3`). `scripts/seamprobe.py <Module> <decl>…` re-measures named rows (~2 min).
    A heartbeat-`DEFAULT-FAIL` row's raw trace is a *prefix*, not a superset of `L`, and
    `dashboard/tools/seam_allow_probe.py` fed the whole trace times out; feed it a short guessed
    candidate list (`MIN [Rep.quotientToInvariantsFunctor]` in 0.9 s). Clear `ours` trace constants
    module-wide: `set_option allowUnsafeReducibility true` + `attribute [local irreducible] D` after
    the imports judges every row of the module in one compile (4 modules in ~1 min, slab-4 finalize;
    check that the attribute bites with `D`'s own `rfl` lemma, or for every probed constant at once with a
    MetaM `isDefEq (mkConst c) info.value` at `.default`, which must fail, `port-classformations-l16-4`). It is not optional: one of slab 5's
    12 such rows was a real seam (§F34). Scope: `set_option allowUnsafeReducibility true in attribute [local irreducible] D`
    expires with the `in`, and a `local` attribute inside a `section` at its `end`; put both at top level after the imports, or
    a global `attribute [irreducible] D` after a module-local `D` (`port-cup-l22-1-1`).
    Watch for `seamprobe.py`'s defaults: it truncates each row to 400 chars (dropping `needs_ours`) and writes a
    fixed `.lake/seamprobe.lean`, so parallel probes collide — copy it with `print(line)` and a distinct path, or
    rerun `lake env lean .lake/seamprobe.lean` and split the `SEAMCHECK` row on tabs (~7 s per probe); a probe that
    loads a whole module (`ContinuousInfResDimShiftSES`) takes ~20 min, not ~2: run it under `nohup`
    (`port-slab-02-fix-4`, `port-cup-l20-1`).
    Never call a `captured: false` row `convention`: that bucket means `L ⊆ dashboard/convention.json`, and an
    uncaptured trace has no `L`. Split the proof with `seam_change`/`seam_rfl` (§8) for per-step `NEEDS`
    (`port-slab-02-fix-3`).
  - **The module-wide irreducible compile is not the gate's measure** (PR #27, 2026-10-02). It re-elaborates the proof with
    `D` sealed, and elaboration can find another path — `simp` applying an `rfl` lemma definitionally, a `congrArg …
    (Category.id_comp _)` unified against the goal — while the *stored* term still needs `D`: the two
    `RestrictedNormSnakeDeltaTransport` rows judged clean this way (slab 8, §4.1) failed the checker's own `.implicit`
    re-typecheck with every `CFT.*` constant blocked and passed with `restrictedInvCoeffNormRow'` allowed, at 4M and 40M
    heartbeats. An uncaptured or `hb-timeout` row is judged by the **stored-term probe**: render the template
    (`seamcheck.render_template`) with `units := 4000000` (40M for heartbeat-`DEFAULT-FAIL` rows), filter it to the row, and run
    `SeamCheck.run v .implicit` twice — with s0 minus its `CFT.*` constants allowed and with all of s0 (40 s–10 min per row;
    `/tmp/hbprobe7c.py` does a module's rows in one process, `7d` prints the error text, `7e` the leave-one-out over the `CFT.*`
    constants). `upstream-only-allowed: OK` clears the row; `FAIL` with an `ARG` mismatch and `all-s0-allowed: OK` is a seam
    (`all-s0-allowed: FAIL` too, e.g. on instance paths, cannot decide: compare the two error texts, §P9, or block the `CFT.*`
    set at `.default` with a `withCanUnfoldPred` that refuses it, `port-profinitecup-l26-1` — now
    `dashboard/tools/seam_blockours_probe.py <Module> <names>`, 6–105 s per row: it decided all 9 of slab 12's uncaptured
    hidden rows naming `CFT.*` constants, where both two-run checks failed on 8, and found 2 seams, §P12); a
    `(deterministic) timeout` in the upstream-only check is a budget artefact — raise the units; so is an `ours` name in a min
    row of a ~200-line monolith that the leave-one-out drop timed out on: `seam_allow_probe.py` with the Mathlib candidates
    decides it, and after the rule-6 extraction the same row minimised to `[CategoryTheory.ihom]` (`port-duality-l85-1`:
    extract first, then judge the row). A superset row (`needs_ours_superset`): remove its `simp only` rfl steps first and
    re-measure the module alone (8 `ours` names → 2, `port-duality-l83-1`). `hb-timeout` rows (6 of slab 11's
    8 passed at 40M, 2 were seams, §P11) are now judged by the tool: seamcheck keeps them (`hb_timeout_rows`) and
    `--hb-recheck-units N` (the gate passes 40M) re-checks each in-process — a pass is OK, a failure gets ONE upstream-only check
    at N (marker `hb-superset`; leave-one-out at a raised budget burns the whole budget per failing check: 107 × 14 s at 200k),
    a second timeout is named by `port_gate_check.py seams`. To measure an *old* version of a module, compile it to a scratch
    name (`lake env lean -o .lake/build/lib/lean/CFT/Scratch/X.olean old.lean`, 18 s) and seamcheck `CFT.Scratch.X`; delete the
    olean after (`port-slab-11-finalize-1`). The irreducible compile stays the
    quick way to *find* a candidate `D` (it pointed at the right lines of `Duality`), not the verdict.
    It is also the evidence for a *superset* row: `--upstream superset-ours` (the `--cache none` gate default since
    `52583283e`) replaces minimisation by one block-all-ours check whose FAIL names every `ours` of the unminimised set
    (over-reports, never hides; `--assume` is no what-if there); a compile with `attribute [local irreducible] <them>`
    shows which are not load-bearing (`port-debt-profinitecohomology-corlayercoefftransportdelta-1-1`, §F42). A row failing
    with `maximum recursion depth` is the checker's `run_cmd` cap (2048 since `20b3a39d2`), not the statement's.
    Watch for `let some x := e | alt` in a probe's `do` block: it leaves the whole block unless `alt` ends in
    `continue`; and write rows to an `IO.FS.Handle` and flush, since `run_cmd` output is buffered
    (`port-slab-02-fix-1`).
    Once the module is built under `PROBE_ROOT`, a single row is cheap (`PROBE_ROOT=$PWD python3 .lake/probe7d.py <Mod>
    40000000 <name>`: 3–4 s per row on `TateExplicit`), so probe the private original a copy came from and the public
    lemma the fix now cites too, not only the reported row (`port-slab-10-fix-2`).
    Watch for two `probe7d` runs on the same module: the script copy and its `.rows` file are named per module, so the
    second run clobbers the first; give the second copy a suffix (`probe7d_b.py`) (`port-slab-11-finalize`).
    Run `seam_blockours_probe.py` at 1M units, one process per row in parallel (6–105 s per row); one sequential run
    at 4M sat > 15 min on a single row without deciding (`port-slab-12-finalize`).
    Until 2026-10-03 the script's `PROBE_TAG` never reached its file names (`Path.with_suffix` cut
    `blockours-CFT.Cup.FunctorialTate-<tag>` to `blockours-CFT.Cup.lean`), so parallel runs on one module clobbered each
    other and a log could report another run's row; fixed, but check that the row name a probe prints is the one you
    asked for (PR #32 check).
    Next time a strict check hits `HB-TIMEOUT` at 400k, re-check it at 2M–40M before probing anything else: the
    400k timeout is a search artefact, not a slow proof — slab 11's `tateLayerCor_naturality_atoms_zero` took 18 s to
    time out at 400k and FAILED with a real `ARG Eq.refl …` in 24 s at 2M (`port-slab-11-finalize-1`).
    A row still undecided at `.default`: read the first error of `SeamCheck.run v .implicit` on it (3–6 s; a Mathlib-convention step in
    3 of 4 rows, `port-slab-14-followup-1`). A background probe keeps the `.olean` it loaded: kill and rerun it after a rebuild.
    Since `port-slab-12-finalize-1` seamcheck runs the ours-blocked check itself on undeclared uncaptured rows naming `ours`
    constants (`--uncaptured-ours-check-units`, 1M in the gate; column `blockours`, a FAIL is charged as hidden `ours`). A
    `blockours: None` row was measured without it: re-run at 1M before judging. A `blockours: HB-TIMEOUT` row is only listed:
    decide it with `BLOCK_UNITS=6000000 seam_blockours_probe.py` under `setsid nohup` (~23 min) — `tateLESA'LimitExact`'s was a
    FAIL (`port-classformations-l33-2`; at 4M a DEFAULT-FAIL row in `-l32-1` hid a terminal `exact` through an `ours` def).
    A row *declared* only by a port-source `maxHeartbeats`/`maxRecDepth … in` marker is never ours-checked (the check and
    `port_gate_check.py` judge undeclared rows only): probe it yourself before filing `perf` — 2 of 3 such probes in
    `port-classformations-l66-1` found a plain CFT def behind the marker (also `-l65-2`, `-l68-1`).
    A *declared* uncaptured row whose superset names definitions without verdicts: the probe takes no `--assume`, so copy it and
    fill `render_template`'s `assume` argument with the verdicted names (`blockOurs` lets them unfold), then shrink the list —
    `OK` with only `nakayamaTateDualIso` allowed (14 s at 4M) cleared four verdict-less names from
    `nakayamaTateDualIso_toAddEquiv_apply`, where the stored-term allow probe failed even with every CFT def (`port-slab-17-finalize`).
    The check's Lean time is not the gate's cost: a module's wall time is its slowest slice (10 rows, 363 s, +0 s wall,
    `port-slab-12-finalize-1`); when a check is split between the Lean template and Python, pass Python's row classification
    into the template and have the gate name every row it should have judged and did not (`uncaptured unjudged`, same task).
  - An uncaptured row is often a proof shape the minimiser cannot finish, and reshaping puts it back under the
    gate: `simp … at h`/`simpa`/`change` on `congr($f (x ⊗ₜ y))` left three rows uncaptured, and an explicit
    `rw [ModuleCat.comp_apply, tensorHom_tmul, …] at h` captured them (`port-cup-l08-1`); a heartbeat `DEFAULT-FAIL`
    split in two (inline `have`s out, `[CompactSpace H]` a binder) captured both parts (`port-profinitecohomology-l09-2`);
    so did extracting a `simp only [def, …]; rfl` colimit-leg `have` into a lemma proved through an `_app` API lemma
    (`ContinuousInfResMidColimit`, `port-profinitecohomology-l24-1`).
    A declared marker over a whole long theorem re-elaborates it under `respectTransparency false`, and the checker's
    default re-check can hit a whnf heartbeat timeout: moving the marker onto the one tactic restored a minimal `needs`
    (`port-profinitecohomology-l16-1`). The dashboard then keys it on the tactic (`…::simp`), not the theorem: say why in a
    comment at the site (`TateTransitionContinuity`, slab-9 report §7 item 3).
    `fin_cases` leaves a `List`-membership `noConfusion` term that fails at `.implicit` and hides the real set:
    `match i with | 0 => … | 5 => …` exposed it (`port-cyclic-l21-1`); `by aesop_cat` on a pairing square
    unfolded two of our wrappers where `by simp` did not (`port-cyclic-l20-1`).
  - Watch for `simp only [...] at h ⊢; exact h` and a closing `rfl`/`congr 1` behind an uncaptured row: the
    stored-term probe reports them as `ARG` mismatches on `Eq.refl`/`Eq.mp`. Explicit `rw` chains through API
    lemmas (`_hom_apply_tmul`, `_coe`, `_congr_of_eq`) cleared 5 of 7 such rows (`upstream-only-allowed: OK`),
    each in under 10 tool calls (`port-profinitecup-l26-1`).
  - Next time a `captured: false` row names `CFT.*` constants in its unminimised set, run
    `dashboard/tools/seam_allow_probe.py <Module> <decl> <candidates>` (seconds): the suspects were not the seam.
    Watch for `simp [defs]` in place of a terminal `rfl`: the row stayed uncaptured, and with every `CFT.*` allowed the
    probe failed at simp's own `Eq.refl` on `QuotientAddGroup.coe_mk'`: upstream (`port-profinitecohomology-l30-1`).
  - Next time, compute annotation keys with `dashboard/generate.py`'s `scan_files` + `occurrence_key`, not a hand
    regex: tactic-level markers are keyed by the tactic name (`::rw`, `::rw::1`), which the gate's declaration-key
    lookup never matches (`port-ledger-hygiene-1`).
  - An `hb_timeout` row is **unmeasured**, not clean, even under `GATE PASS` (the JSON counts it, never names it).
    Render `seamcheck.render_template(<Module>, "")`, keep only that declaration, run it with
    `SEAMCHECK_ROWS=<file>`: `lake env lean` prints the first failing `.implicit` node in ~3 s, where a
    `sorry` bisection costs 2 min a step and `--assume` cannot decide a heartbeat row
    (`port-profinitecohomology-l10-2`, `port-cyclic-l20-1`). The same probe (`SeamCheck.run v .implicit none {}`
    on the one theorem) decides a `captured: false` row whose `err` is a heartbeat timeout: its `needs_ours` is an
    unminimised superset (it named three of our defs falsely) — read the ARG/NOT-A-PI line before spending a
    definition budget on any of them (`port-classformations-l17-3`). A 30-line driver reusing `SeamCheck.run` with
    `(units := 4000000)` and a name filter answers one row in ~40 s (`port-slab-10-fix-1`).
    Seamcheck deletes its `.rows` file when the run ends, so a nonzero `hb_timeout` count is nameless afterwards:
    copy `.lake/seamcheck/<Module>.*.rows` during the run to name the theorem (`port-slab-05-finalize`).
  - The top-level value is not compared with the declared type: after `exact (inferInstance :
    T)`, check `T` against the goal at `.implicit` yourself (`port-profinitecohomology-l02-2`). So a flag that
    falls because the proof became one term (`rfl`, `exact (Category.assoc _ _ _)`) reads OK while
    `with_implicit exact <term>` fails: run that, or `@id (lhs = rhs) (Eq.refl _)` at the checker, before calling it
    REMOVED (`port-debt-profinitecohomology-continuousinfresdimshiftses-1`, `port-slab-15-followup-1`).
  - A ledger-only contribution (only `dashboard/`/`tasks/` changed) prints `GATE PASS (no changed Lean files)` with no
    seam stage: cite the seamcheck run by hand. A `maxHeartbeats` line is a core marker, so a row stays `declared` after
    its transparency flag goes (`…-tatedeflationrestrictioncompat-1`, `…-tatecorestrictionnaturality-1`). A `blockours:
    HB-TIMEOUT` row is undecided, not clean: run `seam_allow_probe.py` with the row's recorded Mathlib constants (~70 s);
    a FAIL whose `ARG` type names one of our defs is the seam, an OK is the decision (`apexNatIso`, report-17 §4). Each `set … with`
    `let` makes every later `rw` motive check costly in the cache-less replay (1.1M → 4.5k hb spelled out, `-l47-1-1`).
  - `err: ARG <head term>` is the first failing application of the *unminimised* check, not the location of the
    `ours` constants: clear the suspected source and re-run — the head rewrite needed only Mathlib constants once
    another leg used carrier lemmas (`port-profinitecohomology-l20-1`).
  - `ours` means *declared in a `CFT/` module*, not *named `CFT.*`* (`port-slab-02-fix-3-1`):
    our defs under `namespace Rep`/`HomologicalComplex`/`TopRep` and all of `CFT/ForMathlib`
    (`QuotientTopGroup.mk`) need verdicts. A non-convention Mathlib constant
    (`ContinuousMonoidHom.toContinuousMonoidHom`) makes the seam `upstream`, which needs an
    annotation. Read `needs_ours`, never the name prefix. Write a verdict for every `ours` name in
    the *before* run's `needs` (script over `fails[].needs`), not only the ones you tagged: six missed
    cost `port-classformations-l11-1` a review round. A definition that already has a `difficult` verdict
    can still be removed from *your* row: the verdict judged another consumer's statement, and a one-line `rfl`
    API lemma in the consumer killed a `have h : … := rfl; rw [h]` ladder through it (1 build,
    `port-profinitecohomology-l15-1`). Cite the verdict only after that try.
  - When `simp only [LinearMap.codRestrict_apply]` "makes no progress" on a goal built from Mathlib's
    `Rep.invariantsFunctor.map`, read the `rw` error: the target is not type-correct at `.implicit` (the functor's
    membership proof unfolds `Representation.invariants`), so no simp/rw lemma fires without the marker. The seam is
    upstream: declare and annotate it rather than hunting lemmas (`port-classformations-l23-2`).
  - **The gate's rules move between your session and the merge.** The "`ours` by declaring module" rule turned
    `CFT/ForMathlib` defs `ours` under chunks already in flight: re-run the gate after every `git merge port/cft`
    before reporting (`port-profinitecohomology-l05-1`).
    Before writing a `difficult` verdict from a consumer's rows, seamcheck the *defining* module too: the verdict
    is global, and a consumer-only measurement missed 3 captured rows there that a 3-line `_iff` lemma cured
    (`port-cup-l22-1-1-1`). And read which tactic fails first in a no-marker scratch compile: a `simp` through
    `Int.toNat_one` inside an `eqToHom` had dragged the dite-defined `tateProfinite` into `needs`; a general-`i` API lemma
    used by `have` at the literal avoided it (`port-profinitecohomology-l32-1`).
  - `seamcheck --assume X` relaxes only the first `.implicit` check, not the minimiser: it cannot
    say whether a tag clears a row. Tag and re-measure; while a seamcheck reads the worktree's
    `.olean`s, build the tag in a scratch copy under `.lake/` (85 modules rebuilt in 130 s,
    `port-slab-02-fix-3-1`; otherwise the ours-blocked check prints `object file … error` and the module comes out
    UNMEASURED, `port-classformations-l59-1`). After a re-tag run `--cache none`: the cache returned stale `needs`
    (`WholeGroupLayers`, slab 3).
    What it can do is rule tags out: run once with `--assume <every ours constant in needs>`; a row that still
    fails is Mathlib-bound, and a tag of ours only reclassifies it (`HomologyIndIsoCoinf`: 12 of 19 FAIL with and
    without the allow-list, `port-profinitecohomology-l08-2`). Cite that what-if in the verdict instead of
    spending a tag round on a 25-minute module. Not on an uncaptured row: its recorded set is the raw trace,
    already allowed by the failed minimisation, so the count cannot move; tag, delete the marker, rebuild and
    cite the error (`port-profinitecohomology-l12-1`).
  - Only Prop-typed constants are checked. A `def` field that closes by unfolding our `def`
    (`right_inv := lemma`) and a `respectTransparency` marker on a `def` are invisible to gate
    and ledger: route the field through the `_apply` lemma; annotate a def-level marker by hand
    after a removal test (`tateNormSnakeInputHom`, slab 3; `cyclesCup`, slab 5). A captured row
    whose `L` has a constant outside `dashboard/convention.json` is `upstream` and needs an
    annotation the gate never asks for (three in slab 5): check the declared rows' `needs` too.
  - Watch for legacy annotation causes (`port-defeq-debt`, `transparency-drift`) on theorems you edit: the gate
    re-checks a changed file's declared seams whose text differs from the merge base (unchanged ones count as
    inherited) and accepts only `construction|upstream|perf`, so budget for rewriting them
    (`port-profinitecohomology-l01-6-1-1-1`).
  - Decide a def-level `respectTransparency` marker's removal with a 6-line `run_cmd` that prints `ci.type.hash`
    and `ci.value!.hash` of the def against the built olean, before and after dropping the marker: two targeted
    builds, no sweep tool; both def markers of `FlexibilityLayerCompact` were dead (`port-classformations-l11-1`).
    Measure a data `def` (an `Equiv`, a cone) whose proof fields carry or carried a marker with
    `dashboard/tools/seamprobe.lean` (§8) in a probe copy, `lake env lean .lake/probe/Probe.lean` (~4 s): a seam in a
    def's fields passes the gate unseen (`port-classformations-l24-1`).
  - A stale `.olean` reads `script_errors: object file … missing` with zero failures; a module
    list naming re-levelled modules makes `port_gate_check.py seams` refuse the whole run as
    unmeasured. Build first; measure only files that exist.
  - `hidden_needs_upstream_only` also counts rows whose `needs` all lie in
    `dashboard/convention.json`: check there before annotating `upstream` (4 of 4 were
    convention in `ContinuousInducedAcyclic`).
  - Next time, list the proof-term `ours` defs of every uncaptured row of a slab in one `run_cmd` file importing the
    affected modules (`getUsedConstants` + `getReducibilityStatus`, ~3 s; split the imports if instances collide)
    before writing any probe. Iterating `env.constants`, `value!` panics on non-definition constants: filter by
    `ConstantInfo` kind first (`port-slab-08-finalize`).
  - Watch for `seam_report.py --mathlib dashboard/convention.json`: it fails (no `summary` key). The flag wants a
    seamcheck output over Mathlib (`/tmp/seams/check_mathlib_broad.json`), not the convention list
    (`port-slab-07-finalize`).
  - A gate regex over a Lean name is `(?:[\w'.]+\.)?name(?![\w'.])`, never `name\b` (misses a
    trailing `'` and `theorem Foo.bar`; charged 6 inherited seams, `port-slab-02-finalize-1`).
    A rename `sed` needs the same end guard: `s/Foundations\.tateCohomology/…/` ate the live
    `CFT.Foundations.tateCohomologyIsoGroupCohomology` (`port-classformations-l08-2`).
    The gate's inherited-theorem test keys on the *short* name, so every declaration sharing it must stay
    unchanged: editing `Foo.map` makes the untouched `Bar.map`'s inherited seam yours. Grep the file for
    same-short-name siblings before touching one (`port-cup-l22-1-1-1`).
- **Buckets, not rates.** Mathlib's own theorems fail the strict check 30.6% of the time (642
  modules, 21 689 theorems, 2026-09-29; `GroupCohomology.LowDegree` 57%). Bucket by `L`:
  `rfl-api` (the proof is `:= rfl`); `ours` (a `CFT.*` definition in `L`: we fix it);
  `convention` (`L` inside the 3057 constants Mathlib's proofs unfold,
  `dashboard/convention.json`); `upstream` (roadmap). Widening the convention sample from 12 to
  642 modules moved 106 seams to `convention` and left `ours` at 357: state rules on `ours`.
  The gate's `rfl-api` exemption (`cmd_seams`) cuts the signature at the first `:=`, so a `:= rfl` lemma with a
  named argument (`(R := k)`) in its statement is charged as hidden `ours`: tag the definition (`port-classformations-l16-1`).
  Next time a FAIL row has only Mathlib `needs` (or is NOT-CAPTURED `DEFAULT-FAIL`), do not file it as `convention`
  yet: on a scratch copy (`lake env lean .lake/scratch/X.lean`, ~5 s) replace each terminal `rfl` / `simp only
  [eqToHom_refl, id_comp, comp_id]` / plain `rw` by `rw (transparency := .implicit) [...]`. It cleared all three
  residual FAILs of `Cup.TateAssocShiftUpB` and cut its seamcheck from ~25 min to 7 s wall (`port-cup-l17-1`).
  When `simp only [def]; rfl` on an `Iso` unfolding lemma needs a heartbeat bump, try plain `by rfl`: same cost, and
  the row lands in the `rfl-api` bucket instead of a seam on the definition's constituents
  (`port-profinitecohomology-l20-1`).
- **Tagging covers about a quarter.** Of 632 captured hidden seams (`seam_cover.py`,
  2026-09-29), 91 are Mathlib-grade, 173 have a residual of our definitions only (tags alone fix
  them: 25 definitions cover 60, 153 cover all), 194 are mixed, 174 Mathlib-only. Tag the top
  definitions first; for the rest, API lemmas or upstream.
- **Removable in the term is not removable in the source.** A `rw` pattern or `rfl` can need
  `.default` to elaborate while the stored term is clean (`TateCohomologyZeroCoind` keeps one
  `.types` marker; stripping `Induced`'s 39 broke ≈25 declarations). Decide by building.
  - A `.types` marker on a `liftCycles_i`-through-`ModuleCat` step is one to keep and annotate `upstream`: the
    element-level `rw` and a `cancel_mono` morphism-level restatement both fail without it, since the `Hom` type of
    the `ModuleCat.of k k ⟶ cycles` equation does not match at `.instances` (`port-classformations-l13-4`).
  - Next time a marker's theorem is absent from seamcheck's `fails` yet deleting the marker breaks elaboration
    (one `lake build` decides), annotate it `cause: upstream` with empty `needs` and the rebuild error quoted
    (`port-profinitecohomology-l01-6-1`).
- **Inherited debt is baselined** (§F30); partial rows understate a module (the 2026-09-29 run
  checked 3 of `DimensionShift`'s 124 theorems; 44 modules had such rows).
  "Inherited" is text identity from the declaration keyword to the next top-level command (`decl_blocks`,
  `port_gate_check.py`): an edit inside an unchanged theorem, or a lemma/docstring inserted right after it, makes its old
  hidden row yours (`port-debt-foundations-acyclicresolution-1`, `-2`, `…-deflation-1`, `…-totalcomplexassembly-1`).
  Next time, insert new lemmas after a `def` body or before the consumer's docstring, and seamcheck every theorem you
  touched; a `set_option … in` removed *above* the keyword is invisible to the test (§F42), and one removed *between* two theorems
  makes the preceding one's old row yours — check `inherited_theorem` per failing row (`port-debt-foundations-tatecorgroupiso-1`).
  When the gate bounces on seams in a module you have not touched since the last pass, diff
  `dashboard/tools/seamcheck.py` between your merge base and `port/cft` first: a checker change (private and `_eq_`
  names no longer skipped) is the likely cause; re-measure only the named rows with `scripts/seamprobe.py`
  (`port-slab-02-fix-1`).
- **Iterate fast**: the checker as a `run_cmd` on a module-prefix copy in `.lake/scratch/` takes
  ≈13 s per edit (`port-profinitecohomology-l01-4-1`); `#strict <decl>` (seamcheck's `strict` in a scratch file) ≈3 s
  (`port-debt-foundations-changecompat-1`). A flag removal can leave `simp` lemmas inert while the closing `exact` absorbs them:
  diff each row's `needs` against a pre-edit JSON, pass the lemmas as explicit terms in `Eq.trans` (`…-completeresolutiontatebridgecoind-1`). Defeq-only steps (`simp only
  [LinearMap.compr₂_apply, …]`, `rw [ModuleCat.comp_apply]`) leave a failing `id (Eq.mpr …)`.
  So does `simp only [foo_eq]` with an `rfl` lemma about our definition, or a Mathlib rfl lemma passing through it
  (`simp only [h_def, Iso.trans_hom, Iso.symm_hom]`: simp uses it as a dsimp step and the checker charges `foo`/`Iso.trans`);
  an explicit `rw [foo_eq a n]` (`rw [h_def]; repeat rw [Iso.trans_hom]`) removes the seam, and so does closing with an rfl
  `_apply` by `rw` rather than `simpa` (simp's dsimp leaves an `id` cast)
  (`dualHomChainsXEquiv`, `nestedUncurryAt`, slab 2; re-learned by three slab-6 chunks, with `@[simp]` rfl
  lemmas `_apply_coe`/`_mk_mk` too: `port-cup-l12-1`, `-l20-1`, `port-cyclic-l21-1`; and in slab 18: `port-tatenakayama-l50-1`,
  `port-finitereciprocity-l53-1`, `port-duality-l57-2`, `tateSurjInflation` in `port-slab-18-finalize`; slab 19: `port-classformations-l61-1`,
  `-l61-2`, `-l68-1`, `port-duality-l80-2`, `-l81-1` and six debt tasks; slab 20: `port-duality-l83-1`, `-l84-1`,
  `…-dualstandardcomplexgroupiso-1` (`MonoidAlgebra.lsingle_apply`)). An API lemma written to *replace* such a step must not itself be
  `rfl`-proved if a `simp` consumes it: `pull_id_apply := rfl` under `simp only` left `CFT.Cup.pull` in `needs_ours`; proved by
  `rw [pull_apply, …]` (so simp rewrites with it) it cleared both rows (`port-debt-classformations-deflationcupprojectionnegsucc-1`). Likewise `unfold f` / `simp only [f]` on a
  `dite`/`by_cases` definition: `rw [f]` or `rw [f.eq_1]` goes through the equation lemma (6 seams
  on `diagonalφ`; `tateProfiniteMap_of_nonpos`, slab 4); this overrides §17's elaboration-cost
  preference for `unfold`; so does `unfold D at h` on a plain def (use a `D_iff`/`D_eq` rfl lemma). A
  structurally recursive def at a literal (`shiftDownIter X 1`) is beyond tags: rebuild the consumers on the
  base-case isos (`port-tatenakayama-l21-1`), or end each recursive clause of the consumer with an `eqToHom` along the `_succ`
  equation and commute it with a coefficient-generalised `B = B' → …` lemma proved by `subst; rw [eqToHom_refl, eqToHom_refl,
  Category.comp_id, Category.id_comp]` (`simp` leaves a Mathlib `Eq.mpr` seam; `port-profinitecohomology-l16-1-1`). When many
  consumers `simp only [f_apply]` with an `rfl` lemma, re-prove `f_apply` by `rw [f]` at the definition: simp then rewrites
  propositionally and every consumer is cured untouched (`tateNegCupCochain`, 8 rows → 0, `port-cup-l22-1-1-1`). Four chunks of the slab-7 window re-learned the `simp only [rfl
  lemma]` rule (`port-classformations-l13-5`, `-l14-3`, `-l15-2`, `port-tatenakayama-l22-1`); it holds for `simpa` too, and to
  `rw` inside a `congrArg (fun z => …)` hypothesis `dsimp only at h` first (`port-classformations-l22-1`). Re-learned again in the slab-14 window (`port-classformations-l34-2`,
  `-l40-2`, `port-debt-cup-cochaindescent-1`); `simp … at h` retypes `h` by bare defeq too; conversely `rw` fires where `simp`
  misses on an `↑(ind A)`/`Rep.Hom.hom` carrier (`port-debt-cup-tatebase-1`, `-l42-3`). Slab 15 again (`port-profinitecohomology-l38-1`,
  `-l39-1`, `-l40-1`; a tactic-local `have e : T := rfl` is a `let` the checker compares at `.implicit`: a standalone rfl theorem + `rw`). An `rfl` API lemma does not help a
  structure-literal functor: the lemma's own stored term is rechecked, so tag the functor
  (`limitFibreSystem`); for a functor with function-type objects add an `Equiv.refl` unfolding
  point instead (`powTypeFunctorObjEquiv`).
- **Rewriting with an `rfl` lemma under a binder**: state the lemma at function level
  (`homogeneousCochainsDiscreteModelEquiv_eq_partialProd`) and `beta_reduce` after the `rw`
  (`port-profinitecohomology-l01-2-1`; the `rw`-not-`simp only [rfl lemma]` rule above applies there too).
- **A `match`-defined def of ours is not a seam until its branch lemmas are tried.** Before declaring one, add the
  per-branch `rfl` lemmas (`_zero`, `_neg_succ`) and `rw` with them; at an `Int.negSucc n` index generalise the
  statement to `∀ j, j = -(n+1) → …`, `subst`, then rewrite — no `▸` transport is needed (`port-duality-l10-1`).
- **Fold a CFT def with its equation lemma, not with `change`/`rw [show <unfolded> = … from thm]`.** Next time a source
  proof folds a definition that way, write `rw [defName] at h` / `rw [defName]`: the `ours` seam goes outright and no
  verdict file is needed (`port-profinitecohomology-l18-1`).
  - Next time a def has an `api-lemma` verdict, replace `unfold X` / `change` + `erw` by `rw [X_apply …]` with its Prop
    witnesses passed explicitly: four `ours` needs went in one edit (`port-classformations-l33-2`), three defs and two `erw`
    (`rw [<def>, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]`, `port-profinitecup-l32-1`); for a `toAb`/`forget₂`-
    valued class def add `ModuleCat.forget₂_map, AddCommGrpCat.ofHom_apply, AddMonoidHom.coe_ofClass` (`port-profinitecup-l31-1`).
    A tactic-built def with local proof `have`s still has an equation lemma: take the witnesses as free hypotheses, close by
    `rfl` (`port-classformations-l31-2`). A fact about `(f.comp S.subtype) y`: its rfl `_apply` lemma first (`-l32-2`).
    If the consumer then needs those witnesses, extract them as theorems beside the def (`normPadicCofinalEquiv`'s
    local `have`s became `smulRange_pow_directed`, …; a Prop argument is never grounds for `difficult`). Budget the
    rebuild first: UniversalNorms has 317 dependents, a full rebuild ~15 min on 96 cores (`port-classformations-l31-2`).
  - Watch for: compiling without the marker is not seam-free. `congrArg (Rep.resFunctor H.subtype).map ladder` compiled and
    seamcheck found hidden `ours` on two of four steps; state the restricted square in the `(S.map F).f` spelling and prove it
    elementwise (`port-cup-l28-1-1`). `simp only [Category.assoc]` "not type-correct under the implicit transparency level":
    reassociate in term mode (`(Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)`), then re-read `needs` — often Mathlib-only
    (`port-profinitecohomology-l32-1`). A hand-written `↑0 = 0` picks another `Zero` path (a `Zero.zero` seam): `rw` the
    `forget₂` bridge `at h ⊢` and use `congrArg Subtype.val h` (`port-profinitecup-l31-1`). Tag in one rebuild every
    nat-trans wrapper `needs_ours` lists between an engine's `α.app V` and the layer map (4 dependents: 15 s, `-l34-3`), and a
    `Prop`-valued def that only bundles `∃ … ∧ …` (`port-profinitecup-l31-1`).
  - Watch for `Functor.Final.colimitIso` in `needs`: a term-mode `colimit.pre_map` closing `colimitIso.hom ≫ …`
    unifies `colimitIso.hom = colimit.pre` only at default transparency, so every copy is a seam. State the square
    once as a general lemma over `colimitIso.hom` (`finalColimitIso_hom_comp_colimMap`, twin of the limit-side
    `initialLimitIso_hom_comp_limMap`) and grep the module for the restatements (`port-profinitecohomology-l32-1`).
  - Watch for a def whose body elaborated a carrier from `_` (`ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)`):
    the `_` is stored as Mathlib's unfolded spelling (`(sc …).homologyData.left.H`), so a `rw` with that def is a
    Mathlib-only seam. Use the def's value lemma instead (`port-cyclic-l20-1`).
  - Close `HEq ((eqToHom h).hom.toLinearMap x) x` after `rintro … rfl x` with `rw [eqToHom_refl, Rep.hom_id,
    Representation.IntertwiningMap.toLinearMap_id, LinearMap.id_apply]`: a bare `rfl` or `simp only [eqToHom_refl, …]`
    leaves a hidden upstream seam on `eqToHom`/`IntertwiningMap.id` (measured with seamcheck, `port-duality-l21-1`).
  - Next time a proof commutes an `eqToHom` square by `subst; simp`, use Mathlib's `eqToHom_naturality` (with
    `fun d => F.map ι`): it is seam-free, where the `simp` term needs `Eq.mpr`/`eqToHom` at default transparency
    (`port-profinitecup-l16-1`).
- **Budget the checker's time** (slab 2, `--jobs 4`): `ContinuousInfResDimShiftSES` ≈23 min for
  95 theorems, `HomologyRestrictionShapiroDesc` over 1500 s, `ColimitBridge` 3.5–8 min. Run it
  once per batch of tags, under `nohup`, and poll. Module load dominates small modules (3 of
  them: 190–240 s), so batch; slab 3's 49 modules / 12.5 kloc took 7 min at `--jobs 12`, slab 4's
  76 / 26.2 kloc 16.5 min, the tail three reshaped modules (`FiniteLayerResSquare` ≈15 min alone),
  slab 5's 72 / 24.1 kloc 24 min. The leave-one-out minimiser costs ~10 s per unfolded constant, so
  a 130-constant default set takes ~15 min: slow, not hung (`port-cup-l09-1`). Since 2026-10-01 the
  minimiser gallops (chunked leave-one-out in the old order) and splits modules with > 60 theorems into
  dynamically claimed slices (`port-tool-seamcheck-speed`, §F35); slab 6's 51 modules / 28.3 kloc: 50 in
  16 min at `--jobs 8`, then `MixedTargetCocone` alone 30 min at `--timeout 5400` (it hit the default 1500 s).
  The cache is keyed on a module's `depHash` and live source, so a re-run skips unchanged modules and re-measures
  edited ones (3 of 7 modules: 24 s against 468 s cold, `port-profinitecohomology-l08-1`); a worker's own `port-gate.sh`
  reuses `.seamcache` (~60 s after 400 s, `port-classformations-l08-2`), the orchestrator's gate always measures. To see
  where a long run is, copy `.lake/seamcheck/<M>.<pid>.lean` with a `START` row per declaration (`port-cup-l09-1`).
  - Give a > 2000-line module `--timeout 3600` from the start: the default 1500 s stopped after 94 theorems and left
    `partial: true` in the JSON. Rows stream to `.lake/seamcheck/<module>.<pid>.rows` and are deleted when the run
    ends — copy them while it runs (`port-classformations-l10-1`).
  - A ~2000-line module (`TateChangeOfGroup` 10–25 min a run, `FlexibilityLayerCompact` ≈20 min at `--jobs 1`; even
    1075-line `TateCohomologyZeroCoind` ≈9.5 min) or `scripts/port-gate.sh` (build + seamcheck, ≈22 min) outruns one
    600 s tool call and a killed run leaves no JSON: start it `setsid nohup … &` *before* editing, poll
    `.lake/gate.log`, and do not `lake build` its import closure meanwhile (`port-profinitecohomology-l01-6-1`,
    `-l01-6-1-1`, `port-classformations-l11-1`).
  - Even a mid-size module outruns the tool's *default* call timeout: seamcheck on the 585-line
    `MixedTargetColimitIso` took ~3 min (`timeout 590 python3 dashboard/tools/seamcheck.py --repo . --jobs 4 …`)
    and a 60 s default call died. Next time, pass an explicit tool timeout (≤ 600 s) to every foreground
    seamcheck, or detach it (`port-profinitecohomology-l25-1-1`).
  In a finalize that is only waiting on fixes, start the slab seamcheck (detached) first and do the build, gate and
  PR checks and the report while it runs: slab 2's close was one 37-min measurement long (`port-slab-02-finalize`).
  For a single-module re-measure, `seamcheck.py --upstream superset --slice-threshold 10 --slice-size 5 --jobs 6` took
  ~4 min against ~15 min with the defaults (`port-profinitecohomology-l21-1`).
  A whole-tree run (321 modules, `--jobs 10 --cache none`) takes ~50 min wall clock; `Deflation`, `AcyclicResolution`
  and `InflationRestrictionGroupChange` exceed the 1500 s default — pass `--timeout 5400` (`port-slab-02-fix-3-1`).
  Next time a fix touches a big module, time one rebuild before planning the rounds: `Cup.FunctorialTate` (3.1 kloc)
  rebuilt in 13 s, so five fix-and-probe rounds cost < 10 min, while its unsliced seamcheck took 21 min — slice the
  re-measure (`--slice-threshold`/`--slice-size` above) or probe only the named rows (`port-slab-12-finalize`).
- **Two shapes that keep auxiliary constructions seam-free** (§C24). State helper lemmas over an
  abstract operator given by an existential (`∃ B₀ : _ →L[ℝ] _, ∀ v x, B₀ v x = …`) and pass the
  characterising equation as a hypothesis instead of introducing a `def` (`CompactBoundedExponent`:
  seamcheck then sees only Mathlib constants); make a Zorn invariant a `structure … : Prop`, not a
  `def … : Prop := A ∧ B ∧ …`, so its `.isClosed`/`.surj` projections unfold nothing of ours
  (`ProfiniteSurjectionSection`).
- **An elementwise `rfl` API lemma that lives in a later module.** Next time the lemma a consumer needs
  (`tateLayerRelabelIso_hom_hom_apply`, HomologyMackeyInvariantsSideBaseAssembly) is defined downstream of the consumer,
  isolate the `fun _ => rfl` into one small declared lemma so the big consumers stay seam-free; moving the API lemma
  into the defining module (`TateRestrictionLimit`) would clear both declared seams (`port-profinitecohomology-l19-1`).
  - A ported `def … : Prop := A ∧ B` (statement fixed by `sigdiff`) destructured by `rcases`/`⟨_, _⟩` is a seam
    until the def is tagged `@[implicit_reducible]` (`port-cyclic-l21-1`).
- **A text-level gate cannot follow Lean inside string interpolation.** Three adversarial review
  rounds of `scripts/sorry_check.py` found 25 bypasses, the last five all inside `s!"{…}"` braces
  (nested literals, guillemets, comments, raw strings; `s! "…"` with a space lexes as a plain string).
  Next time a gate is a lexer, ban the construct it cannot follow instead of extending the lexer:
  CFT's 21 code-position string literals are brace-free `notation` names, so any `{` inside a string
  literal is a census failure.

## 21. Porting against an upstreamed API

The port keeps every statement of `port-source` up to a **retirement map** of definitions retired
in favour of Mathlib's; `scripts/port_gate_check.py sigdiff` applies it as a **name-for-name
textual substitution**, then compares signatures.

- **What the map can carry, and its traps.** Aliases (`fixedRep` → `Rep.quotientToInvariants`,
  `les_δ` → `groupCohomology.δ`), each row with its TechDebt reference (§C3/§C4/§C8 or a commit);
  an unjustified row is a statement change in disguise. Binder changes count
  (`map_hom_congr ?_ _ _ ?_ 2` → `groupCohomology.map_congr ?_ ?_ 2`, `{φ ψ}` implicit). A module
  declaring its own homonym (`RelativeInflation.lean`'s swapped `fixedRep N M`, the only case in
  190 modules) is skipped when both sides declare the name. A retired declaration the tree
  deleted (`cochainsMap_hom_congr`, §C8) needs a row and an exemption. A clean-rewriting row can
  still launder: `ContinuousCohomology.I` → `TopRep.coind₁Functor` changes the domain category.
  Each spelling needs its own row: the rewrite has a `(?<![\w.])` lookbehind, so `Foundations.X`
  never matches inside `CFT.Foundations.X` (three of slab 2's rows exist only for this), and
  `(continuousCohomology k G n).obj` needed a row beside the `k H n` one (slab 3); most qualified rows exist already —
  check `retirement_map.json` before adding one (`port-classformations-l31-1`). One retired name in `open NS (a b c)`
  makes every listed name unknown: fix the `open` before reading the other errors (`port-profinitecup-l27-1`); without
  `open … TopRep` a reshaped *statement* can spin instead (`continuousInf (discreteModel A) n U ξ`: 200000 heartbeats at
  `whnf`, `port-profinitecohomology-l32-1`). Binder
  names are text too: an unused hypothesis cannot become `_h`; keep it, silence the linter with a
  use (`have _ := h`) and list it for Edison. `clear h` does not silence it; `set_option
  linter.unusedVariables false in` does, but is §12's banned suppression (slabs 3–5 shipped nine).
  Before extracting a lemma into an earlier module, `git grep -n '<name>' port-source`: reusing a
  later module's name forced a deletion and an identity map row (`deflCoeffNeg_hom_coe`, slab 5).
  And right before reporting, `git grep` each API lemma you added to a landed shared module on `port/cft`: a parallel chunk
  added `mem_invLimPrimary_iff` downstream and the merge failed `already declared`; rename yours, never delete the landed
  one (rule 5) (`port-profinitecohomology-l32-1`).
  The converse too: before porting a module, `git grep -n '<decl>' CFT/` each of its names — an earlier port's
  API lemma already owned `tateZeroTransition_mk` and `restrictedCoeffNormKer_eq_…` (two drops + identity rows,
  `port-classformations-l17-1`, `-l16-4`). At `8de4fb72`, `PreservesLimit K (forget ProfiniteGrp)` is not found by instance
  search: derive it from `forget₂ ProfiniteGrp Profinite ⋙ forget Profinite` (`HasForget₂.forget_comp`, `-l20-1`).
  A row that must insert or rename an *argument* needs a whole-application key: a named argument
  to a retired alias whose Mathlib binder differs (`tateCohomologyFunctor (k := ℤ)` → `(R := ℤ)`,
  `port-cyclic-l20-1`), a generalised Foundations def (`shiftDownIter_ihom_iso A 1` → `A QZMod 1`,
  §C16, `port-cup-l16-1`), a reordered one (`restrictedShortComplex_shortExact hS H` → `(Rep.shortExact_res H.subtype).2 hS`:
  one key per argument spelling, per qualification and per line break — the map is raw text, so a line-broken port-source
  application needs its newline and indentation in the key, `port-cup-l28-1`, `port-tatenakayama-l43-1`). A `TopRep` coefficient
  iso between two `discreteModel`s: build the `Rep` iso (`Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl k A) …)`) and push
  it through `discreteModelFunctor.mapIso` — a `TopRep.ofHom ⟨ContinuousLinearMap.id …⟩` literal fails (the `⊥` topology is not
  found on the `Rep` carrier); grep `ClosedSubgroupTransport` before rebuilding a subgroup transport (`port-triviality-l42-1`). Before restating a port-source lemma missing here, `git log -S'<name>'`
  and read the retiring diff: `π_coboundary_eq_zero` had moved to `groupCohomology.π_cocyclesMk_d`,
  and the private copy was rejected (`port-cup-l20-1`). `linter.defProp` on a proof-valued `def`
  cannot be fixed by `theorem` (sigdiff compares the keyword): slab 6 shipped three per-declaration
  `set_option linter.defProp false in`, listed for Edison with the unused-binder ones.
- **What the map cannot carry.** Mathlib #41144 upstreamed cft's continuous cohomology and
  *restructured* it: `Action (TopModuleCat k) G` → the structure `TopRep k G`;
  `(continuousCohomology k G n).obj X` → `continuousCohomology n X`; `fixedRepTop A U` →
  `(relInvariantsFunctor k U).obj (discreteModel A)`. Forty-five modules (21 026 lines) were
  stated against the old API (`tasks/sources/CONTCOHOM_TOPREP.md`).
- **The ruling that worked (Edison, 2026-09-30, option b).** Follow Mathlib's API along a written
  correspondence table, preserving names, hypotheses and content; delete what duplicates
  upstream, recording each drop under the module's `dropped` in
  `tasks/sources/reshaped_modules.json` (the gate fails an unrecorded disappearance and prints
  every reshaped statement). `sigdiff` skips files with no `port-source` counterpart, so new
  `CFT/` modules must live under `CFT/ForMathlib/` or in `new_modules`. Next time a subsystem is
  upstreamed in a different shape, go straight to this: a rename map cannot express it,
  re-adding the old stack duplicates upstream, parking it strands everything downstream.
  A module is reshaped whenever it states through the old API *or* uses port-source's defeq
  `fixedRepTop A U = discreteModel (fixedRep A U)`, even with no retired name in it: add it to
  `reshaped_modules.json` (5 of slab 4's 13 were added by their chunks; insert textually, since
  re-serialising this file or `annotations.json` reorders it) and conjugate by
  `relInvariantsDiscreteModelIso`. Grep every chunk module for `(continuousCohomology k G n).obj` / `continuousInf A n U` /
  `fixedRepTop` — and `(continuousCohomology k ↥H n).obj`, which the `k H n` row misses (`ClosedSubgroupColimit`,
  `port-profinitecohomology-l31-1`): `CupProfinite` and `LayerTransportNaturality` were unlisted reshaped consumers; a map into a
  `finiteLayerSystemCont`-style object goes through the iso via `ContinuousCohomology.functor`, with a
  `_hom_comp_contLayerIso_hom` API lemma (`port-profinitecohomology-l24-1`). Split a > 500-line reshaped module into a child
  at the start: next to plain modules it ate the session (`MixedTargetColimitIso`, `port-profinitecohomology-l25-1`).
- **Spike the reshape before estimating it.** A 254-line `ContinuousCohomologyTransport` draft
  replaced 634 lines (`tasks/sources/drafts/`): its ≈300-line `MultiInd` induction had no consumer
  in `port-source`. Reshaping is mostly deletion: grep consumers first.
  Next time a reshape changes a definition's factorisation (`continuousCohomologyTransport`), land the factorisation
  lemma with it and list the port-source consumers (`git grep -lw <name> port-source -- CFT`) in the `dropped`/notes
  record, so consumer tasks rewrite instead of unfolding; run that grep before trusting a ruling-time "no consumer"
  record too — they were written in bulk and one was wrong (`port-profinitecohomology-l01-2-1`).
- **Traps met in the reshape.** `rw [← cochainsMap_comp]` fails when a hom is
  `ContinuousMonoidHom.id` ("not type-correct under the implicit transparency level"): use the
  cochain-level `ContinuousCohomology.cochainsMap_congr` (`CFT/ForMathlib`), not `eqToHom`/`HEq`.
  `res φ.symm (res φ B) ⟶ B` is not `𝟙`: the round-trip glue is needed. Where upstream wants
  `res id X ⟶ Y` and the statement passes `X ⟶ Y`, state `_id` twins of the API lemmas
  (`forget_cochainsMap_id_f_val`). Unfold `continuousInf` with `rw`, not `dsimp`/`set` (they
  rewrite `(relInvariantsFunctor k W).obj X` into `of …` and break keyed rewriting); state
  transport squares as one `ContinuousCohomology.map (contHom φ.symm) …`, not through
  `continuousCohomologyTransport_hom`, whose `map (ContinuousMonoidHom.id P) e.hom` defeats
  `rw [← map_comp]` (`port-profinitecohomology-l02-1-{1,2}`). On this pin `simp only [← groupHomology.map_comp]` fuses
  *every* chain, so a following k-fold fusion `refine` is "stuck Group ?m": aim it with `conv_lhs`/`conv_rhs`
  (`port-profinitecohomology-l24-1`). Merging `functor.map` factors whose group is spelled two defeq ways (`G ⧸
  V.subgroupOf H` vs `G ⧸ ↑(unop (restrictionIndexFunctor H).obj (op V))`): state the merge `have` in the first factor's
  spelling, instantiate the closing naturality lemma as `have key`, `rw [← merge] at key; exact key` — rewriting the goal
  fails ("motive is not type correct"). Under `open Rep`, `resFunctor` is `Rep.resFunctor`: write `TopRep.resFunctor
  (X := …)`. Name a fixedRepTop-era identity coefficient as a tagged `Iso.refl` def so the transport is one
  `ContinuousCohomology.map` (`port-profinitecohomology-l25-1-1`); where a landed component gained such a factor
  (`layerTransportNatTrans … ≫ hSideCoeffIso.hom`) cancel it with `hSideCoeffIso_hom_comp_contLayerIso_hom`, not `show`
  (`port-profinitecohomology-l25-1`).
  Next time a reshaped module needs a natural iso Mathlib has only object-level (`ContinuousCohomology.zeroIso`),
  prove naturality in `CFT/ForMathlib`: `cancel_epi (π X 0)`, `simp only [functor_map, map, π,
  homologyπ_naturality_assoc]`, then elementwise with `KernelFork.mapOfIsLimit_ι` and `cyclesMap_i` (~20 lines);
  `rw [π_map]` fails (`res (ContinuousMonoidHom.id G) X` vs `X` at `.implicit`; `port-profinitecohomology-l08-1`).
  Next time you port a consumer of a reshaped module, compare its import list with port-source's: the landed
  `ContinuousCohomologyTransport` imports only `Inflation`, so `discreteModel`/`Rep` need an explicit
  `import CFT.ProfiniteCohomology.TopologicalModels` (`port-profinitecohomology-l02-1-2`).
  Next time a reshaped iso's port-source body used `fixedRepTop A U = discreteModel (fixedRep A U)`, grep for a landed
  twin first (`finiteLayerContApexIso` in `ResSylow` is `CupColimitCont.contLayerIso`): the statement survives, the body
  moves. Watch for sigdiff's cut at the first `:=`/`by`: a statement whose first line holds `haveI … :=` is compared
  only up to there, so the reviewer reads the rest (`contLayerIso_hom`, `port-profinitecohomology-l23-1`). Its window is
  also 40 lines (`sig_items`): rewrapping lines inside a longer statement shifts the cut and fails rule 5 with no token
  changed — keep port-source's tokens in the first 40 lines (`tateLayerCor_naturality_atoms_negOne_elem`, `-l25-1`).
- **`TopRep` idioms (slab 3, `port-profinitecohomology-l04-1*`).** Try the straight translation
  first (a 409-line module compiled in one pass): `ρ` is a `MonoidHom` into `V →L[k] V`, so
  `map_mul`/`map_one` with root `mul_apply_eq_comp`/`one_apply_eq_self` replace the
  `Action.ρ_one`/`End.mul_def` ladders. After `ext`, rewrite `ContIntertwiningMap.
  toContinuousLinearMap_apply` and `TopRep.comp_apply` before the object's `_apply` lemma. A
  `TopRep`'s carrier universe is free while `ContinuousCohomology.functor`'s is not ("failed to
  solve universe constraint"): use `ContinuousCohomology.map` + `map_congr`, or pin the universe
  port-source had (`Rep.{0}`); never generalise `functor`. Name `CFT/ForMathlib` lemmas away
  from root names: `ContinuousCohomology.map_add` made `map_add` ambiguous wherever the namespace
  is open (now `map_coeff_add`). Slab 4: limits in `TopRep` via `Adjunction.has_limits_of_equivalence
  toActionTopModFunc`, preservation via `preservesLimit(s)…_of_reflects_of_preserves _
  toActionTopModFunc`, kernels via `TopModuleCat.isLimitKer`; pin `(F : Rep.{w} k H ⥤ TopRep.{w} k H)`
  in `have`s. At concrete coefficients `map_congr`/`cochainsMap_comp` time out: state the square over
  variables (`map_comp_map_congr`) and pass the group homs explicitly. Write
  `(ContinuousCohomology.functor k _ n).map e.hom`, not `map (ContinuousMonoidHom.id _) e.hom`.
- **Port-source proofs carry pre-rc3 names.** Watch for `ContinuousLinearMap.mul_apply`/`one_apply` → root
  `mul_apply_eq_comp`/`one_apply_eq_self` and `Set.mem_setOf_eq` → `Set.mem_ofPred_eq` (deprecated at
  `v4.35.0-rc3`; `port-profinitecohomology-l04-1-1`), `dif_pos h`/`dif_neg h` in `rw` → `dite_eq_left h`/`dite_eq_right h`
  (`port-classformations-l42-2`). One retired name in an `open Ns (a b c)` line makes *every* name in it "Unknown
  identifier": fix that line first (`port-classformations-l34-1`, `port-profinitecohomology-l35-1`); spell a retired name
  with the map's exact text (`Rep.quotientToInvariants A U`, not `A.quotientToInvariants U`; sigdiff compares text, `-l35-2`).
- **`ext` on a `ContinuousMonoidHom` into a subgroup** descends to `Subtype.ext`, not to a pointwise goal; for a
  pointwise lemma write `ContinuousMonoidHom.ext fun x => …` explicitly (`port-profinitecohomology-l10-2`).
  Through a finite continuous layer, reuse `rw [← isZero_forget₂_iff]; exact _.of_iso (layerContAgreementIso A U n)`
  (`PrimeToOrderVanishing`) instead of re-deriving a `hrw : … := rfl` bridge; on a subgroup `↥W` supply
  `CompactSpace ↥W` by hand (`port-classformations-l08-1`).
  `map_congr`'s coefficient side at an element is `have h := DFunLike.congr_fun (congrArg TopRep.Hom.hom hcoeff) x;
  exact h`: inline `congrArg (fun f => f.hom x) hcoeff` gives a bogus motive (kernel error). Leave its group-hom
  equation as `?_` in `map_congr ?_ h n` and close it by `ext` afterwards: inline `by ext; rfl` runs with coefficient
  metavariables open and mis-unifies `h` (`Type mismatch`/whnf timeout; `port-profinitecohomology-l02-1-2`, `-l06-1`).
- **Pin a stray universe per declaration, not in the section.** When `checkUnivs` reports a `def` elaborating
  at `max u_1 u_2`, write `omit A in variable (A : Rep.{u} ℤ G) in` above that `def`; re-typing the section
  variable to `Rep.{u}` broke every later declaration that needs `Rep.{0}` (`port-profinitecohomology-l06-2`). When the
  `max` comes from the *body*, pin it there (`@ModuleCat.ofHom.{u} …`): the statement text stays sigdiff-identical and the
  downstream defs' identical warnings vanish with it (`port-profinitecohomology-l30-1`).
- **An existing file's spec is the merge base** (§F30). Disclose `omit [inst] in` lines (forced
  by the zero-warning rule) in the PR report: `sigdiff` cannot see them.
  Two consequences on a file already on `port/cft`: `private lemma X` → `lemma X` is a changed signature (rule 5
  FAIL; so is deleting a port-source `private` helper, `port-profinitecup-l34-1`, `-l35-1`), so expose a private
  lemma through a public restatement, which is a new declaration (`port-classformations-l09-1-1`); and a private helper an earlier session added cannot be deleted once it goes
  dead: keep it, with a comment saying so (`port-cup-l09-1-1`).
- **Budget a warning pass per ported module.** Port-source files on the same pin still warn (`haveI` on a Prop
  goal, `show` that changes the goal, deprecated `coe_finset_sum`/`restrict_coe_apply`, unused section
  variables), and a longer name (`Rep.quotientToInvariants`) pushes ~20 lines over 100 chars (§12;
  `port-classformations-l08-2`).
- **Moving an API lemma between modules: keep its declaration text byte-identical.** The rule-5 sigdiff excuses a
  removal only when the normalised signature reappears verbatim elsewhere (`verbatim_home`); reproduce the source
  module's binders with a local `section`/`variable` block rather than inlining `{U} [U.Normal]` or renaming `K`→`H`,
  or the copy fails as "signature removed" (`port-slab-09-followup-1`). Keep a `_root_.Ns.` name token too
  (`port-debt-foundations-shapiro-1-1`; the namespace-prefix case was taught to `declares_public` in `69ca7c865`).
- **Replacing `attribute [local instance] Fintype.ofFinite` (rule 1) — PORT TRACK ONLY.**
  *(On the reshape/upstream-prep branch `debt/g20-build-certifiable` the policy is REVERSED: prefer the
  blanket `attribute [local instance] Fintype.ofFinite` — the port gate's rule-1 ban is not run there,
  and the attribute form is upstream-idiomatic and reviewer-requested; see §C26. The named-instance idiom
  below remains the rule for the live port track, which still runs `scripts/port_gate_check.py`.)*
  Prefer a `[Fintype G]`
  `variable` binder when statements mention the instance; else one named
  `private noncomputable local instance instFintypeOfFinite<Module> (α) [Finite α] : Fintype α :=
  Fintype.ofFinite α` (`instanceReducible`, so statements stay defeq-interchangeable). The name
  must be module-specific: two modules each declaring `CFT.Foundations.instFintypeOfFiniteLocal`
  broke the build after a merge ("environment already contains"; `port-profinitecohomology-l02-5`, again
  `port-profinitecup-l46-1`); `private` suffices, and before
  importing two landed modules grep them for a public one (`port-profinitecohomology-l15-1` privatised two;
  `Foundations.Tate`, `ProfiniteCohomology.{Deflation, TateShapiroNegDeltaRHS, TateNormSnakeMorphism}` still
  declare it publicly). Per-module instances differ syntactically: state an elementwise `rfl` API lemma
  in the *defining* module — in a consumer it picked other local instances, `simp` made no progress and
  `rw` timed out at whnf (`port-classformations-l16-4`); hoisting a `have` out of a `respectTransparency false` proof
  can switch `Fintype ↥K` from `Foundations.instFintypeSubgroup` to the lemma's `Fintype.ofFinite`, and `simp`'s
  `Iso.hom_inv_id_assoc` stops matching: `rw [← Iso.inv_comp_eq, Iso.eq_comp_inv, Category.assoc]; exact <lemma>` works
  (`port-profinitecohomology-l25-1`). First try plain deletion (dead in 2 of 3 files, later 2 of 2,
  `port-classformations-l28-2`, `port-profinitecohomology-l26-1`; earlier `port-profinitecohomology-l02-2`; prove it dead by `sigcheck.lean` hashes with and
  without a named replacement, ~8 s per file, `port-classformations-l11-2`), then re-test the file's scoped flags (all five
  of `FiniteLayerCompact`'s were its artefacts) and delete the now-redundant in-proof `letI :
  Fintype _ := Fintype.ofFinite _` lines (`haveILetI` flags them). The gate rejects every line starting
  `attribute [local instance]`, `… in` included. Rejected:
  ≈150 per-declaration `attribute [local instance] … in` lines, `local notation` (`sigdiff`
  compares text), a blanket section-local `fintypeOfFinite` (the ban renamed). Mathlib's `TateCohomology.δ` and
  `tateCohomology` need `Fintype` where the retired aliases took `[Finite]`: the named instance goes above *all*
  sections (`port-classformations-l12-1`); a def that used `[Finite X]` only in its body silently loses the binder
  when rebuilt from a generic `[Fintype]` def: name it and pin the instance (`-l13-2-1`); when the def's *type* already uses a
  global instance (`instFintypeQuotToSubgroup`, `#check` with `pp.explicit`), `[Finite (G ⧸ U)]` cannot be pinned and goes
  unused: budget an `omit` cascade (4 rounds, `port-classformations-l29-2`).
  Before privatising a named local instance in a new file, run `python3 scripts/port_gate_check.py sigdiff
  port-source <files>` first: if port-source itself declares that instance, adding `private` is a statement
  change (rule 5 FAIL, the mirror of `private lemma X` → `lemma X` above) — keep port-source's own instances
  public and privatise only the one you introduce (`port-profinitecohomology-l21-1`).
- **Mathlib's Tate functor has no `map` equation.** Watch for `rw [tateCohomologyFunctor, Functor.comp_map, …]` on a
  goal indexed by `(tateCohomologyFunctor i).obj _`: it fails ("Failed to rewrite using equation theorems") and no
  Mathlib lemma states `(tateCohomologyFunctor n).map f = homologyMap (tateComplex.map f) n`; the terminal `exact` is
  an honest upstream seam — annotate it (`port-classformations-l12-4`; candidate for Part IV M18).
- **Port-source inlined a lemma "because applying it diverges in whnf".** Retry the direct application first: the
  divergence was often the hand-built `fixedRep`, gone with the Mathlib retirement (`port-profinitecup-l25-1`).
  Next time a `Fintype` instance on a dependent subtype comes from the named local instance, unfold the definition
  with its equation lemma *before* `set x := … with hx`: `rw [← hx]` after unfolding fails ("motive is not type
  correct", the instance's `Finite` proof mentions the abstracted term), and `simp only [def, ← hx]` compiles but
  leaves the def in the seam's load-bearing set (`port-profinitecohomology-l08-1`).
  Watch for `[Finite H]` vs `[Fintype H]` when extracting a lemma over `tateNegIsoHomology`: GeneralDegreePresentation's
  naturality lemmas use a module-local `Fintype.ofFinite`, so they do not match under a `[Fintype H]` binder; rewrite
  with `CFT.ProfiniteCohomology.tateNegIsoHomology_naturality`, stated with `[Fintype G]`
  (`port-classformations-l19-1`).
  When extracting a `suffices` block into a lemma, add no `[Fintype …]` binder for an instance the statement already
  gets from imported definitions: the binder clashes ("synthesized type class instance is not definitionally equal");
  rely on the module's local instance (`port-profinitecohomology-l21-1`).
  Scope it narrowly, though: a module-wide named instance built from `[Finite H]` shadows an existing
  `fintypeQuotient`-style instance in the other statements; when only one declaration needs it, put the named local
  instance in a one-declaration `section` (`port-classformations-l07-2`).
- **Other `attribute [local instance]` lines the ban hits (slab 5).** File-level `Submodule.module`: build first; only
  `LinearMap.codRestrict`/`∘ₗ` def bodies over a submodule subtype break, and `letI := (p).module` in each fixes it
  (`port-profinitecup-l08-1`). A named local `Fintype` instance built from `[Finite G]` carries that binder into every
  lemma mentioning `G`: `omit [Finite G] in` where the proof does not use it, 7 of 27 in `CochainDescent` (`port-cup-l08-1`).
- **Touching a landed module can charge you for its file-level `attribute [local instance]` (rule 1).** Watch for it
  before the full gate: `scripts/port_gate_check.py global-options <file>` lists the lines rule 1 will reject, so decide
  (replace as above, or report a baseline gap per §F30) at the start of the chunk (`port-profinitecohomology-l16-1-1`).
- **Level on expanded aggregators.** The generator took `import CFT.<Part>` as present, so
  `NakayamaMap` (closure: 227 absent modules, real level 46) was scheduled at level 1.
- **Aggregator-only modules.** Next time, `git show port-source:<path>` first: a file with no declarations is a copy +
  full build + gate task, and the lakefile's `CFT.+` glob builds it without touching `CFT.lean` (`port-cup-l19-1`).
- **Grep for the landed helper before keeping a re-derivation.** Three slab-17 chunks re-derived "invariants of a
  f.g. free `Rep ℤ` are f.g./free" (~30 lines each): `finite_quotientToInvariants`/`free_quotientToInvariants`
  (`FiniteLayerHomTN`). Likewise `layer_pairing_squares` (`ProfiniteCup.Compat`), `isEmbedding_sigmaMap_one`
  (`DeflationTermCompact`), Mathlib's `isIso_ι_of_isInitial` for a hand-built cocone over an initial index (40 → 10 lines).
- **Cost of a routine chunk.** Next time, budget ~15 tool calls for a short chunk whose imports are all landed:
  copy from `port-source`, `sed` the map's existing rows (`fixedRep`, `tateδ`, `tateCohomologyFunctor`), `_` for
  unused `fun` binders in def bodies, then `bash scripts/port-gate.sh` (~30 s when the build is warm;
  `port-classformations-l30-2`).

## 22. Filling a licensed sorry

What the four fills of 2026-09-30/10-01 (§C24) taught; each was a one-session proof.

- **Re-survey Mathlib before accepting a "MAJOR GAP".** `PontryaginSeparation` carried that memo
  for six weeks; Mathlib had meanwhile gained the spectral theorem for compact self-adjoint
  operators (`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`) and the abelian
  Peter–Weyl argument became routine. A fill's step 1 is a name-level grep of the pinned Mathlib.
- **Prototype in `.lake/scratch/*.lean` (git-ignored) with `import Mathlib` and `lake env lean`** (~5 s per check),
  then trim the imports when the proof moves into the module (`sorry-pontryagin-separation`).
- **Check the task's proof sketch before formalising it.** The sketch in
  `sorry-profinite-surjection-section` ("a minimal closed subgroup surjecting onto `H` is mapped
  injectively") is false (`ℤ_p → ℤ/p`); Serre's argument is Zorn on pairs (`S ≤ ker f`, a closed
  `S`-saturated transversal `T`), refined by `S ⊓ U` for open `U`.
- **Check the target of a refuting comparison before accepting "the identity is false".** The memo on
  `CorLayerCoeffTransport` refuted a map into coinvariants `C_{U'}` while both real chains end in invariants
  `C^{U'}`; with the right common coefficient the identity is a plain coset regrouping
  (`sorry-cor-layer-coeff-transport`).
- **Compact abelian groups: compact operators, not Fubini.** For Peter–Weyl-type statements
  (characters separating a closed subgroup; bounded exponent ⇒ trivial identity component) build a
  correlation operator `B` into `M →ᵇ ℝ`: `B† ∘ B` is self-adjoint and compact
  (`BoundedContinuousFunction.arzela_ascoli`), eigenvectors with nonzero eigenvalue are nearly fixed
  by small translations (`Continuous.compMeasurePreservingLp` gives strong continuity), and no
  product-σ-algebra argument is needed — the groups are not second countable. Prove `L²` facts
  through inner products, never pointwise kernels.
- **Profinite sections: a closed transversal, not covering theory.** Finite kernel: an open subgroup
  `U` with `U ∩ ker = 1`, coset representatives of `U ⊔ ker`, the closed set `T = {e | (r e)⁻¹ e ∈ U}`,
  then `Continuous.homeoOfEquivCompactToT2` (simps lemma `Continuous.toEquiv_homeoOfEquivCompactToT2`)
  makes `T → G` a homeomorphism. General surjection: encode "section of `M/S → N`" as a closed
  `S`-saturated set meeting each fibre in one coset, never as a quotient space; closedness of `S` is
  then never needed.
- **Trap: `scripts/port_gate_check.py` `sig_items` reads any line that *starts* with
  `lemma`/`def`/`theorem` as a declaration, docstrings included.** Two fills rewrapped a module
  docstring whose line began `lemma. -/` and rule 5 reported a phantom "signature removed". Keep
  such lines verbatim until `tasks/port-gate-sigitems-docstring.yaml` lands.
- **A fill unmasks the linters.** A `sorry` silences `unusedSectionVars`/unused-instance warnings on its theorem and its
  consumers; budget an `omit … in` round after the proof lands (`port-debt-profinitecup-rescupcompat-fill-1`).

# Part III — Log

Append-only. Newest last. Each entry: what we set out to do, what happened, what it cost, and what
the next person should take from it.

## A. Port and baseline (2026-08, earlier sessions)

`CFT.Foundations` + its dependency closure (155 modules, ~11% of the source tree) extracted
verbatim from the main development at `4306230c0` and confirmed green on `v4.31.0`. **Why it
mattered:** without a verbatim green baseline, breakage introduced by the bump could not be
distinguished from breakage that was already there. Linter warnings then cleared 1159 → 2.

### A2. Hand-made removals kept outside this repo (recorded 2026-09-28)

Before the port, Edison removed 18 `set_option`s by hand in the original repo (`Induced.lean`
17 → 0, `ChangeOfGroup.lean` 3 → 2). They survive only in `stash@{0}` of `/home/edison/cft`. The
ported baseline (`4306230c0`) does not contain them, and a `/tmp` patch cited at the time is gone.
Before re-deriving a removal in those two files, compare against the stash. Much of it has since
been redone here (§C16, §C18), so check what is left before applying anything.

## B. The toolchain bump (2026-08-16/17)

Lean `v4.31.0` → `v4.34.0-rc1`; Mathlib tag → master `e0c7e5b5` (1406 commits). Errors 127 → 0;
~80 modules taken from failing to green.

**What worked**

- **The transparency-flag sweep, iterated 16 times.** A module only becomes visible to the
  compiler once its dependencies build, so each round exposed modules never seen before. The sweep
  is not done until a full build stops surfacing new failures.
- **Deleting instead of porting.** `Inflation.lean` (101 errors, 808 lines) was blocked on names
  that Mathlib PR #41144 had removed — but that PR had *upstreamed the whole machinery*
  (`Ipull` → `ContRepresentation.coind₁Res`, `pull` → `ContinuousCohomology.resolutionMap`, the
  deferred chain-map property → `resolutionMap_comp_d`, `invRes` → `TopRep.invariantsResMap`).
  The file became a ~250-line adapter supplying only the coefficient morphisms. **Check whether
  the upstream refactor solved your problem before porting to it.**

**What went wrong**

- **Well-meaning removal of load-bearing scaffolding.** Reviewers told "this repo exists to remove
  `set_option`s" deleted the flag from three modules mid-bump; ~10 suppressed errors returned
  instantly. Bump scaffolding is load-bearing **until the tree is green**, then unwound
  deliberately.
- **Narrowing a flag by hand, mid-bump.** Same failure in the other direction: a file-level flag on
  `Induced.lean` was narrowed to one declaration and previously-suppressed errors reappeared.
- **A misdiagnosis that cost a day.** `Inflation.lean` was recorded twice as "blocked, needs a
  design decision". It needed *deletion*. Re-read the upstream diff before concluding a port is
  required.

### B2. Routine bump: `e0c7e5b5` → `bb682550`, `v4.34.0-rc1` → `rc2` (2026-08-25)

218 Mathlib commits, 9 dependency packages moved. `lake update mathlib` + `lake exe cache get` +
`lake build CFT`: **0 errors, 0 new warnings, 4 minutes of build**, no source change at all. Only 7
of the 218 commits touched `RepresentationTheory`/`Algebra/Homology`, and none renamed anything we
use. This is what Part I §9 predicts: from a green tree, a one-week bump is a non-event — the
127-error bump of §B was the price of a 1406-commit gap, not of bumping.

### B3. Routine bump: `2ff8073df3` → `8de4fb7272`, `v4.34.0-rc2` → `v4.35.0-rc3` (2026-09-26)

Edison asked for it once Mathlib #44219 (his `attribute [instance 1100] hV2`, §C17) had merged.
269 Mathlib commits, one Lean release candidate. `lake update mathlib` (which fetched the cache),
then `lake build`.

- **One error.** `ULift.ext` is now core's generated `ext` lemma with implicit `{x y}`, so
  `ULift.ext _ _ ?_` became `ULift.ext ?_` (2 sites in `CohomologyUniverseTransfer`).
- **The staging file went.** `CFT/ForMathlib/RepresentationTheory/Rep/Basic.lean` and its 22
  import lines were deleted; Mathlib's `Rep/Basic.lean` now carries the priority. The Part II §16
  rule "every root touching `Rep` imports the staging file" is retired with it.
- **Nine deprecations.** `AddMonoidHom.coe_coe` / `MonoidHom.coe_coe` → `…coe_ofClass` and
  `SetLike.le_def` → `IsConcreteLE.le_iff`; the replacements have identical statements.
- **Kept.** The continuous-inflation twins (#41539, #41545 still open), the other `ForMathlib`
  files (their PRs were never opened; the build found no duplicate), and the local
  `implicit_reducible` tags on `CategoryTheory.ihom` and `Rep.ihom` (still untagged upstream).
- **Verification.** Cold build green in a clone (2934 jobs), with warnings identical to the
  pre-bump build by file and message (71). The clone's sources, manifest and toolchain were then
  applied to this tree byte for byte. 69 of those 71 warnings were a regression carried in from the
  previous bump, found and fixed the same day (§F16).
- **Upstream seams worth a sweep.** #44191 makes `asIso` and `asIso'` `implicit_reducible`, and
  Mathlib now also tags `Rep.resMap` and `Rep.trivialFunctor`. The sweeps for debt this frees
  (flags, `erw`, `change`, under the §C18 standard) are a separate campaign.

### B4. Backfill: the 2026-08-30 and 2026-09-14 bumps

Two bumps went unlogged at the time. They are recorded here, out of order.
- **`bb682550` → `2ca39e6298` (2026-08-30)**, for Mathlib #43227 (`isTrivial_def` un-simped,
  §C9). It was done on the open PR's branch, at Edison's request. `--no-build` showed the oleans
  came from the shared cache. The only fallout was two `simp` calls in `Tate.lean`, which now
  pass `Representation.isTrivial_apply`.
- **`2ca39e6298` → `2ff8073df352` (2026-09-14)**, for Mathlib #42894 (`HInfRes`). It was done in
  the build clone on a branch cut from `origin/main`, then fetched across.
  - The first "green" build had replayed every target from cache, which proves nothing. The cold
    build recompiled 161 modules.
  - 219 errors in 77 targets had one cause: the staged #43221 file was deleted, and
    `ChangeOfGroup.lean` imported it directly, not only through the aggregate.
  - `Finsupp.mapDomain_apply` is now the general unfolding; the injective form is
    `mapDomain_apply_of_injective` (`@[simp]`).
  - `DoubleCoset.out_eq'` made `{H K}` implicit. It had 5 sites in 2 files, found one file per
    rebuild until the repo was grepped.
  - `HInfRes` does not subsume `infResComplexHigher`. Its X₃ is plain `Hⁿ(H, A)`, not the
    `G/H`-invariants, so only its `zero` proof got cheaper. `map_eq_zero` does subsume
    `map_one_succ_eq_zero`.
  - The 69 header-linter warnings arrived with this bump (§F16).

**Take-aways** (Part I §7.12, Part II §18): grep every direct importer of a retired staging
file, and grep the repo and the whole API family per rename before rebuilding.

### B5. Stable bump: `8de4fb7272` → `56a005855e`, `v4.35.0-rc3` → `v4.35.0` (2026-10-13)

Edison asked to pin the stable release over the release candidate once Mathlib tagged `v4.35.0`
(tag commit `56a005855e`, toolchain `leanprover/lean4:v4.35.0`). `lakefile.toml` `rev` was pinned
to the tag commit (not `master`), the manifest and toolchain followed, `lake build` recompiled.
37 modules touched; **strict-debt-neutral** (set_option/erw/change/maxHeartbeats/respectTransparency
all net 0 across the diff — §G4-merged `set_options` 764 / `erw` 235 unchanged). Four families of
fallout, A–C/F/G, all mechanical:

- **A. Seam dissolution — `implicit_reducible` goes native (−5 carriers).** v4.35.0 ships
  `HomologicalComplex.shortComplexFunctor'` as `@[simps, implicit_reducible]` and
  `HomologicalComplex.op`/`.unop`/`.opFunctor`/`.unopFunctor` as `@[implicit_reducible, simps]`.
  The five CFT-local `attribute [local implicit_reducible] … in` seams on those carriers are now
  redundant and were dropped — `ShapiroGlue`'s six-carrier line collapsed to the two still-local
  ones (`ChainComplex.linearYonedaObj`, `linearYoneda`), and the `shortComplexFunctor'` seam in
  `ShortComplex/HomologicalComplex` was deleted. **This retires the §G4 `shortComplexFunctor'`
  seam** — the honest reduction the §G track installed by hand, upstream now ships. Verified at the
  pinned rev: all five carry `@[implicit_reducible]` (`HomologicalComplex.lean:36`,
  `Opposite.lean:73/89/111/155`). Seams are a fix mechanism, not counted debt, so the drop moves no
  dashboard number — but it is a genuine honest-reduction win, folded into the bump.
- **A-tail. Redundant closers after seam dissolution.** A now-reducible `sc'` makes some `rw` steps
  auto-close through their implicit trailing `rfl`, so an explicit `rfl` / `; rfl` after them now
  errors "No goals to be solved". Deleted in `TateProfiniteSeamZeroDeltaBridgeCompat:176` and
  `FiniteLayerCupNegOne:600`. And `ShortComplex.cyclesMap_i` now leaves `(shiftedSc'Iso A m).hom.τ₂`
  trailing — an `eqToHom` between the definitionally-equal objects `shiftedInhomogeneousChains_X`,
  hence the identity; absorbed via `rw [Category.assoc, show … = 𝟙 _ from rfl, Category.comp_id]` in
  `DeflationTateNegBridge`.
- **C. `Rep.norm` is now `End A`.** `def norm : End A` (`Rep/Basic.lean`); the composable morphism
  is `(norm A).asHom : A ⟶ A` and its underlying map `(norm A).asHom.hom`. Every site that fed
  `.norm` to `≫` / `.map` / `.hom` gained `.asHom`: `CompatDeflLayerBothProfiniteNegOne:168`,
  `NaturalityGroupIso:142/157`, `TateDeltaZeroConcrete:772/784/786` (one line rewrapped to the
  100-char limit).
- **F. Public-import demotion (Mathlib #43918 / #44512).** Private imports no longer re-export
  transitively, so a lemma reached only through a private edge disappears. Fix is a direct import:
  `ShapiroGlue` gained `public import Mathlib.Algebra.Homology.HomologicalComplexAbelian`.
- **G. `IsAddTorsionFree` → `HasUniqueDiv`.** (Migrated across the rc window and carried through.)
  `nsmul_right_injective` is a `HasUniqueDiv` field; `Module.isTorsionFree_int_iff_hasUniqueDiv`
  bridges the predicates; `.hasUniqueDiv` is the transport method.

**Verification.** Full build green (5279 jobs, 0 errors); census `total 0 sorries, 0 axioms`;
debt-neutral by diff (the only debt-token movement is `implicit_reducible` −5 carriers, and the +2
line count is the explanatory comment, not new seams — mechanical gate per the "verify before
claiming" rule: green build **and** upstream attribute confirmed). Branch
`chore/bump-mathlib-v4.35.0`, **held for review**.

**Take-away:** a point-release can quietly absorb your honest seams — grep the bump diff for
dropped `implicit_reducible` carriers and confirm each is native upstream before claiming the
reduction; and a newly-reducible carrier leaves redundant `rfl` closers that only the rebuild finds.

### B6. Master-HEAD bump and its deprecation cleanup: `56a005855e` → `b5d0cc06b3` (2026-10-14/15)

Edison's "bump to master HEAD" call repinned the reshape track off the stable `v4.35.0` tag onto
Mathlib **master** `b5d0cc06b3` (toolchain unchanged, still the `v4.35.0` line) — reversing §B5's
deliberate stable pin now that the track tracks upstream master. The bump (**PR #48**, merged to
main) was kept surgical: four hard API-drift fixes landed (one redundant `rfl` closer, two
`noncomputable` markers now that `groupHomology` is noncomputable, one `rw`-reorder where
`Set.mem_ofPred_eq` unfolds the `setOf` LHS first), and **seven non-blocking deprecation warnings
were deferred** to this follow-up.

**The cleanup (this PR, `polish/master-bump-deprecations`).** All seven deferred deprecations cleared
in one upstream-polish PR, **strict-debt-neutral** (no `set_option`/`erw` moved — 9 lines across 6
modules):

- `Sylow.isPGroup'` → `Sylow.isPGroup` (4 sites: `Sylow:514/571`, `Step1:136`, `HomVanish:217`) —
  plain `@[deprecated] alias`, drop-in rename.
- `import Mathlib.Topology.Separation.Profinite` → `Separation.Regular` (2 sites:
  `ExtensionClassification:15`, `ProfiniteSurjectionSection:9`).
- `nhds_basis_clopen` → `nhds_basis_isClopen` (`ExtensionClassification:1655`) — **not** a drop-in;
  plus the doc mention at `ProfiniteQuotientSection:179`.

**Two traps worth keeping:**

- **A `deprecated_module` shim ⇒ the import swap is a guaranteed drop-in.** When a deprecated
  import's entire body is `public import <replacement>` under a `deprecated_module` marker (here
  `Separation.Profinite` is now exactly `public import Separation.Regular` + the marker), swapping to
  `<replacement>` gives the *identical* transitive closure — no need to chase which theorems moved.
  Read the deprecated file first; if it is a pure re-export shim, the rename is safe without a
  symbol-by-symbol audit.
- **`+typeChanged` on a `@[deprecated]` alias ⇒ fix the consumer, not just the name.**
  `nhds_basis_clopen` is tagged `@[deprecated nhds_basis_isClopen +typeChanged]`: the new `HasBasis`
  predicate flips the conjuncts `x ∈ s ∧ IsClopen s` → `IsClopen s ∧ x ∈ s`, so the consuming
  `obtain ⟨V, ⟨h1V, hVclopen⟩, hVsub⟩` had to flip to `⟨V, ⟨hVclopen, h1V⟩, hVsub⟩`. The
  `+typeChanged` flag in the attribute is the signal to check every destructuring of the result, not
  a blind rename. (The `[ZeroDimensionalSpace]` typeclass is unchanged — the deprecated lemma is just
  a `simp_rw [and_comm]` wrapper over the new one — so no instance work.)

**Verification.** Full build green (5281 jobs, 0 errors); census `total 0 sorries, 0 axioms`; zero
deprecation warnings in the build log and none in any of the 6 edited modules; strict-debt-neutral by
diff. Branch `polish/master-bump-deprecations`, **held for review**.

## C. Cleanup campaigns

### C1. Warning cleanup (2026-08-17) — 791 → 2

486 `haveI`/`letI`, 152 deprecation renames, 67 unused simp args, 56 long lines, plus small
categories. Recipes in Part II §12. Two findings worth keeping: deprecation renames are **not
always statement-preserving**, and 6 of 7 file-level `maxHeartbeats` were simply obsolete after
the `MonoidAlgebra` migration.

### C2. File-level → scoped `set_option` conversion (2026-08-17)

All **94** file-level options (92 planned + 2 the scanner had missed) became per-declaration
`set_option … in`, compiler-driven, bottom-up by level.

| | |
|---|---|
| flags deleted outright (no declaration needed them) | **5 modules** — `DiagonalHomEquivComp`, `RestrictedFree`, `CompleteStandardTermHomTensorDuality`, `ShapiroStdChangeOfGroup`, `NormKernelChangeOfGroup` |
| compiler-confirmed scoped sites | ~370 new (596 scoped total) |
| strict-opt-in trap line removed | `TateCorHomComplexRelabel` |
| unused simp args exposed and dropped | 80 |
| hard cases needing drift-source analysis | 11 files, all resolved |
| verification | cold build, 0 errors, 2 sorry warnings |

**Take-away:** scoping *is* the mass test-removal experiment — stale flags evaporate as a
by-product, and what remains is precise enough to test one declaration at a time.

### C3. Deleting thin aliases over Mathlib — round 1 (2026-08-17, PR #5)

`CFT/Foundations/CochainComplex.lean`:

| deleted | was | users |
|---|---|---:|
| `cochainComplex A` | `abbrev` over `groupCohomology.inhomogeneousCochains A` | **0** |
| `cohomology A n` | `abbrev` over `groupCohomology A n` | 154 sites / 10 files |
| `cohomology_def` | `cohomology A n = (cochainComplex A).homology n := rfl` | 0 |

`cohomology_def` went too: Mathlib *defines* `groupCohomology A n` as
`(inhomogeneousCochains A).homology n`, so it restated a definitional unfolding. **Kept**
`finite_groupCohomology` — genuine content Mathlib lacks. 17 files, +235/−200; cold build clean.

**Method (reusable):** census with comments stripped → rename in code only, from a frozen copy →
hand-judge the docstrings → expect line-length fallout → check imports last (none were needed
here: any file that could elaborate the alias already reached Mathlib transitively).

### C4. Deleting thin aliases — round 2: the sweep (2026-08-18)

Retired **22 declarations across 9 modules** (21 aliases + `card_modEq_card_fixedPoints`),
repointing every user at the Mathlib spelling, and deleted
`CFT/Foundations/LowDegree.lean` outright (it contained nothing but four aliases). ~1,000 call
sites; 40 files; cold build clean.

| alias | → Mathlib | sites |
|---|---|---:|
| `fixedRep` | `Rep.quotientToInvariants` | 433 |
| `tateδ` | `TateCohomology.δ` | 109 code + 102 doc |
| `les_δ` | `groupCohomology.δ` | 235 |
| `infTransEquiv` | `QuotientGroup.quotientQuotientEquivQuotient` | 99 |
| `tateCohomology`, `tateCohomologyFunctor` | shadowed Mathlib names — **deletion alone repointed every bare use** | 7 qualified sites only |
| `H0Iso`,`H1Iso`,`H2Iso`,`H1IsoOfIsTrivial` | `groupCohomology.*` | module deleted |
| `les_exact_at_X₁₂₃`, `les_δ_naturality` | `groupCohomology.mapShortComplex*_exact`, `δ_naturality` | 9 |
| `infResH1{,_exact,_mono}` | `groupCohomology.H1InfRes*` | file-local |
| `homology`, `homologyZeroIso` | `groupHomology`, `groupHomology.H0Iso` | 5 |
| `ModelGroup`, `modelMulEquiv`, `modelCarrierEquiv` | `Shrink.{0}`, `Shrink.mulEquiv`, `Shrink.linearEquiv` | 44 |
| `tate_exact₁`, `tate_exact₃`, `tateδ_naturality` | `TateCohomology.*` | 20 |

**Three findings that changed the plan:**

1. **Several "aliases" are `Finite`→`Fintype` adapters, not duplicates.** Mathlib's Tate API binds
   `[Fintype G]`; these bind `[Finite G]` and pin `Fintype.ofFinite`. That is real content.
   `tateCohomologyIsoGroupCohomology`, `tateCohomologyIsoGroupHomology` and `tateNegIsoHomology`
   (43 users) were all rescued from the queue by verification.
2. **A name that *shadows* an identical Mathlib name is the cheapest possible case** — delete the
   declaration and every bare use re-resolves upward, with no call-site edit. But it changes
   instance selection: `card_smul_tateCohomology` then needed
   `attribute [local instance 10000] Fintype.ofFinite` in a narrow `section`, and the failure
   surfaced only as a `whnf` heartbeat timeout, never as a name error.
3. **Dot-notation is sugar, so prefer the qualified name.** `fixedRep A U` unfolds to
   `A.quotientToInvariants U`, which looks like it needs a 433-site parse-and-rewrite; it is
   really the plain token `Rep.quotientToInvariants` and stays a safe rename.

**Method addition to §7:** *delete the declaration first, then rename the call sites.* Renaming
first also renames the declaration's own name, briefly producing a self-referential
`abbrev Rep.quotientToInvariants … := A.quotientToInvariants U`.

### C5. Extracting resolution lemmas out of a contractibility proof (2026-08-18)

`contractible_of_homotopyEquiv` (`ChainComplexConnectHomotopy.lean`) glues a resolution `L` and a
coresolution `K` along a seam and shows the result is null-homotopic. It arrived with four
`sorry`s, four in-proof `have`s, a 127-line commented-out draft, and a blanket `import Mathlib`.

**What was extracted.** The four `have`s mentioned no `ConnectData` — they were facts about
`HomotopyEquiv … (single …)` alone — so they moved to a new module
`CFT/Foundations/HomotopyEquivSingle.lean`. A Mathlib search first confirmed none of them exists
upstream, and changed the design twice:

* `HomologicalComplex.single_obj_d` is a **`rfl`** lemma: *every* differential of a single complex
  is zero. So in the `inv`-then-`hom` round trip both `dNext`/`prevD` correction terms vanish
  **unconditionally** — the fact needs no shape or degree reasoning and generalises from two
  ℕ-indexed degree-`0` lemmas to **one lemma, any `ComplexShape`, any degree**.
* `e.hom.f n = 0` away from the concentration degree is the better primitive than the composite
  (Mathlib states the analogue as `ProjectiveResolution.π_f_succ`); the composite then follows by
  `zero_comp`.

**What extraction revealed.** The two round trips are *not* symmetric, and the module now says so:
`inv ≫ hom` is the identity on the nose because that homotopy lives on the **single** complex,
whereas `hom ≫ inv` is only an identity up to one correction term because its homotopy lives on
`K`, whose differentials survive. Buried in four similarly-shaped `have`s, that asymmetry was
invisible.

**What did NOT fall away.** The `attribute [local implicit_reducible] HomologicalComplex.single in`
on the theorem is genuinely load-bearing — removing it breaks both seam cases. Extraction improves
structure; it does not automatically retire transparency scaffolding, and it is worth *testing*
rather than assuming either way.

Techniques harvested in Part II §13; the sharpest is `simp [-Int.natCast_add, …]`, which replaced
a `rw`-chain + `simp only` + `exact` with a single `simp`.

### C6. The scoped-flag sweep: "remove every `set_option` that is not load-bearing" (2026-08-25)

**Goal.** After the scoping conversion (§C2) every flag sits on one declaration, so each is a
separate question: *does this proof still compile without it, and not much slower?* Answer all
590 (91 files) mechanically, keep only what the compiler insists on.

**What happened.** A first sweep (v1) accepted 101 removals in 26 minutes and the downstream build
broke: one `rw` failure two files away and seven linter warnings. Both came from running the
compiler differently from the build — §F10. The second sweep (v2), with the lakefile options
applied and a per-declaration signature hash appended to every compile (Part II §14), accepted
**97** and the full build was green first time (`REAL_EXIT=0`, 108 modules rebuilt, no new
warnings). v1 and v2 agreed on 91 removals; v1 had 10 that were wrong (linter suppressions whose
linter was switched off, and the drift source), v2 found 6 that v1 could not (proofs that need
`maxSynthPendingDepth = 3`).

**What came out** (of 590): 65 of 509 `respectTransparency false` (13%); 16 of 18
`linter.unusedFintypeInType` (dead suppressions); 5 of 7 `synthInstance.maxHeartbeats`; 3 of 10
`linter.unusedSectionVars`; 2 of 25 `maxHeartbeats`; 2 of 9 `maxRecDepth`; both
`maxSynthPendingDepth` (the lakefile already sets it); 1 of 6 `defeqAttrib.useBackward`. Per file
the yield was bimodal: `InflationRestrictionGroupChange` gave up 24 of 50 and `Induced` 16 of 26,
while `Tate` gave 5 of 45 and `AcyclicResolution` 1 of 36.

**What stayed, and why** (493): 468 error without the flag; 22 would surface a real linter
warning; **3 compiled but changed a statement** (`cokernelπ_shiftUpMap_assoc` and two other
`@[reassoc]` lemmas) — one of these was exactly the source of v1's downstream break; **0** were
rejected on timing.

**Cost.** v2: 414 compiles, ~37 min on 8 workers; 16 files needed the sequential pass. The
`.olean`s had to be rebuilt from `HEAD` in between because v1's partial build had left them
inconsistent with the sources.

**Take-aways.** The transparency flag is genuinely load-bearing 87% of the time — this was the
cheap 13%, and the remaining 444 will not fall to any mechanical pass; they need the upstream
seams of Part I §4. The sweep is resumable and cheap to re-run after such a fix, which is its
real value: `python3 dashboard/tools/sweep_set_options.py run`.

### C7. Post-bump re-sweep: did the Mathlib bump free any flag? (2026-08-29)

**Question.** Every one of the 495 surviving scoped flags was judged (§C6) against the *pre-bump*
Mathlib. After the `v4.34.0-rc2` / `bb682550` bump (§B2), re-run the same sweep unchanged on
`main` at `25b8393` — plain line deletion only, the same three gates (build options, signature
hashes, timing) — and see whether any flag has become dead.

**Answer: none.** 89 files, 495 flags, 338 compiles, ~38 min on 8 workers, 16 files in the
sequential pass: **0 accepted**. 470 error without the flag — for `respectTransparency` (435):
272 `rw` pattern misses, 82 unsolved goals, 27 failed instance synthesis, 22 `simp` no
progress, and only 5 at a terminal `rfl`/defeq check — 22 new-warning, 3 statement drift, 0 timing.
The 3 drift cases are the §C6 three, all `@[reassoc]`: without the flag `reassoc` cannot
re-associate the generated statement, so `cokernelπ_shiftUpMap_assoc` comes out as
`(π ≫ shiftUpMap f) ≫ h = …` instead of `π ≫ (shiftUpMap f ≫ h) = …` (checked with `pp.all`),
and `DimensionShiftFunctor.lean:49` rewrites with the associated form. Of the 22 new-warning, 17
are linter suppressions (removing the flag re-exposes the warning; the cure is the statement edit
of the Part I conventions, not a flag removal) and **5 are `respectTransparency` flags whose only
fallout is "this simp argument is unused"**: `diagonalSuccIsoFree_hom_single`,
`tateComplexCoindHomIso_naturality`, `barResolution_π_f_zero_single`,
`diagonalSuccIsoFree_inv_single_gen`, `barChangeOfGroupChainMap_lifts_id`.

**The five near-misses are not removable either.** Deleting the flag *and* the 7/8/16 orphaned
simp lemmas compiles clean — no error, no new warning, no drift, no slowdown (0.046 s → 0.029 s
and similar). But in every one the `simp only` is followed by a `change` or a term-mode
`exact … .trans …` ("final defeq absorbed"): without the flag `simp` rewrites less and the terminal
defeq step silently absorbs the gap at default transparency. Removing the flag would hide the
defeq reliance the flag documents, so it stays.

**Take-aways.** A routine Mathlib bump does not move flag verdicts; re-run the sweep after
*upstream seam* fixes (Part I §4), not after bumps. "Compiles without it" is necessary, not
sufficient — when the fallout is orphaned simp arguments, look at what closes the goal afterwards.
Operational: run in a fresh `SWEEP_DIR` (per-file results are reused otherwise), and detach the
driver (`setsid nohup … &`) — a tool-level timeout killed it once at the 10-minute mark and left
orphaned `lean` workers whose output nobody read.

### C8. Retiring the `*_hom_congr` re-proofs of Mathlib's `map_congr` (2026-08-29)

**What.** Mathlib PR #42894 prompted a look at `ChangeOfGroup.lean`, which turned up a family of
verbatim re-proofs of lemmas Mathlib already has: `map_hom_congr` (`ChangeOfGroup`),
`groupHomology_map_hom_congr` (`HomologyGroupIso`), `mapHomology_hom_congr` and
`chainsMap_hom_congr` (`Deflation`), `cochainsMap_hom_congr` (`ContinuousCochain`) — all the
statement `f₁ = f₂ → φ.hom.toLinearMap = ψ.hom.toLinearMap → map f₁ φ n = map f₂ ψ n`, which is
`groupCohomology.map_congr` / `groupHomology.map_congr` / `chainsMap_congr` / `cochainsMap_congr`
with `{φ ψ}` implicit. The docstrings said the local versions "sidestep the transport that
`groupCohomology.congr` produces" — true of `congr`, not of `map_congr`. Also deleted:
`isIso_groupCohomology_map_of_mulEquiv` (30 lines, zero users; its docstring claimed
`ChangeCompat` consumed it — it did not; it is an 8-line corollary of `groupCohomology.mapIso`).
Net: 8 files, −180/+57 lines, 34 call sites repointed by a one-pass script, build green, the 8
files re-elaborated under the build options with 0 warnings. Counts unchanged (495 / 170 / 2).

**The one trap.** Mathlib's `map_congr` binds `{φ ψ}` *before* `hfg`. At the two sites that passed
`φ`/`ψ` explicitly (`inflationMap_refl`, `cochainInflationMap_refl`), the mechanical rewrite
`map_congr hf (φ := fixedIncl _) (ψ := 𝟙 _)` hit a 200000-heartbeat `isDefEq` timeout: named
arguments are elaborated at their binder position, so `fixedIncl _ : B ⟶ B` was unified against
`res ?f B ⟶ B` with `?f` still unassigned and the unifier unfolded `Rep.res`. The old local lemma
took `hf` first, which is why it never showed. Fix: name `f`/`g` as well (`(f := …) (g := …)`);
then `?f` is known before `φ` is elaborated and the site is instant. Sites where the coefficient
equality was a hypothesis with a known type (`hunder`) were fine — its type pins `φ`/`ψ`.

**Lesson for alias retirement (§7).** When the Mathlib target has *more implicit* binders than the
local alias, check the binder order before repointing call sites that pass those arguments
positionally: an argument that used to be elaborated after the equality may now be elaborated
before it.

### C9. Why `infTransCoeffIso` was slow (2026-08-29)

**Question.** Edison removed the `synthInstance.maxHeartbeats 800000` on `infTransCoeffIso`
(`ChangeOfGroup.lean`) by rewriting its equivariance proof, but the declaration still took
~31 M raw heartbeats. Find out why.

**Measured** (`dashboard/tools/hbprof.py`, units of 1000 heartbeats):

| proof | total | where |
|---|---:|---|
| original (`simp [infTransCoeffLinearEquiv, Rep.quotientToInvariants, he, …]`, needs the override) | **56 737** | that `simp` 53 335, of which `Representation.IsTrivial` instance search 22 123 |
| rewritten (`simp only […]; rw […_apply_coe]; simp [quotientQuotientEquivQuotient]`) | **31 630** | final `simp` 18 687, `rw` 6 082, `simp only` 3 400, dead `have he` 262; statement 690 |
| `induction_on g fun _ => LinearMap.ext fun _ => Subtype.ext rfl` | **2 220** | statement 684, `Rep.mkIso` elaboration 2 192, the proof itself ≈ 200 |

In the rewritten proof the top defeq problems were `?ρ` (7 861, two assignments),
`(ofQuotient ?ρ ?S) ↑?g` (4 447), `(subrepresentation ?ρ ?W ?h)` (1 154), and `whnf` ran 9 000 times
on `(A.quotientToInvariants H).quotientToInvariants …` — the abbrev-nesting pattern of Part II §15.
The remaining 2.2 k of the definitional proof is the statement plus unifying `Rep.mkIso`'s
`of ρ ≅ of σ` with `Rep.res e.symm.toMonoidHom (…) ≅ A.quotientToInvariants F`; the proof is
noise. The full file compiles with the definitional proof in 53 s (sweep baseline for `HEAD`: 65 s).

**Root cause, in one sentence.** Both sides of the equivariance equation are definitionally
`A.ρ a` on the underlying vector once `g = ↑a`, and every tactic-based proof paid to *rediscover*
that through reducible-transparency unification of lemma patterns against terms whose heads are
buried under `abbrev`s (`quotientToInvariants` twice, `Rep.of`, `toInvariants`) — a cost that
neither `maxHeartbeats` nor `synthInstance.maxHeartbeats` changes, only hides.

**Fix** (not applied here — the file was open in Edison's editor):
```lean
Rep.mkIso <| Representation.Equiv.mk (infTransCoeffLinearEquiv A H F h) fun g =>
  QuotientGroup.induction_on g fun _ => LinearMap.ext fun _ => Subtype.ext rfl
```
Verified against the working tree with the lakefile options: 0 errors, 0 new warnings,
`infTransCoeffIso_hom_hom_apply_coe` and `inf_trans` unchanged.

**Follow-up: is it defeq abuse?** (Part II §15, method.) The tactic `rfl` needs default
transparency: it fails at reducible, instances and implicit. Leave-one-out over
`implicit_reducible` attributes pins the definitional content to 19 definitions: `Quotient.mk`,
`Con.lift`, `Con.liftOn`, `Quotient.liftOn'`, `Representation.ofQuotient`,
`Representation.subrepresentation`, `LinearMap.restrict/codRestrict/domRestrict`,
`Submodule.subtype`, `MonoidHom.mk'`, `QuotientGroup.mk'/lift/map`, `MonoidHom.toMulEquiv`,
`MulEquiv.symm/toMonoidHom`, `QuotientGroup.quotientQuotientEquivQuotient`, and our
`infTransCoeffLinearEquiv`. All but `quotientQuotientEquivQuotient` are guarded by a Mathlib
`rfl`/`simps` lemma. With `he : e.symm ↑a = ↑↑a` factored out as a lemma (233 hb via
`(MulEquiv.symm_apply_eq _).2 (quotientQuotientEquivQuotientAux_mk_mk H F h a).symm`, or
`simp only [quotientQuotientEquivQuotient, MonoidHom.toMulEquiv_symm_apply, map_mk, mk'_apply]`),
the rest closes by `with_implicit rfl` once only the 16 guarded definitions are
`implicit_reducible` (2 844 hb; fails without them). Verdict, confirmed by a three-lens
adversarial review (Mathlib conventions, robustness, this repo's policy): **not abuse** — it is the
proof Mathlib writes for this stack — with two actions: name `he` (the one Mathlib-unguarded delta,
worth upstreaming as `QuotientGroup.quotientQuotientEquivQuotient_symm_mk` next to the `RingCon`
twin), and leave a one-line comment citing the precedent so the `rfl` is not mistaken for luck.
Recommended final shape:
```lean
/-- `e.symm ↑a = ↑↑a` for `e = quotientQuotientEquivQuotient`; the one step below that unfolds a
Mathlib `def` by name (no lemma exists for the group version, unlike `RingCon`'s `_symm_mk`). -/
lemma quotientQuotientEquivQuotient_symm_mk (a : G) :
    (QuotientGroup.quotientQuotientEquivQuotient H F h).symm (a : G ⧸ F)
      = ((a : G ⧸ H) : (G ⧸ H) ⧸ quotOfQuot H F) :=
  (MulEquiv.symm_apply_eq _).2 (QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk H F h a).symm

-- equivariance is definitional on representatives (cf. `Representation.quotientToInvariants_lift`)
Rep.mkIso <| Representation.Equiv.mk (infTransCoeffLinearEquiv A H F h) fun g =>
  QuotientGroup.induction_on g fun a => LinearMap.ext fun x => Subtype.ext <|
    (congrArg (fun q => ((((A.quotientToInvariants H).quotientToInvariants (quotOfQuot H F)).ρ q) x).1.1)
      (quotientQuotientEquivQuotient_symm_mk H F h a)).trans rfl
```
(2 547 hb; the bare `Subtype.ext rfl` at 2 220 hb is equally acceptable if the comment is kept.)

**Landed (2026-08-30).** Edison opened Mathlib #43221 with exactly the two lemmas (plus the
removal of the two `respectTransparency` flags on the definitions), staged here as
`CFT/ForMathlib/GroupTheory/QuotientGroup/Basic.lean` (Part III §D). With them
`infTransEquiv_comp_mk'_mk'` and `inf_trans`'s quotient-map identity are `ext x; simp` (361 / 453
hb), and `infTransCoeffIso` is the definitional proof above (2 546 hb). `Deflation.lean` still
unfolds the equivalence by name at ~100 sites (`simp […, QuotientGroup.quotientQuotientEquivQuotient, …]`);
those are the next consumers of the staged lemmas.

**Style round (2026-08-30).** Edison's preferred shape, `… Subtype.ext <| by simp [infTransCoeffLinearEquiv]`,
measures **47 940 hb** — worse than either earlier proof: unfolding the `LinearEquiv` exposes
`ofQuotient` with a metavariable representation, and a single `Representation.IsTrivial` instance
search then costs 16 092 on its own. The cost is in `simp`'s *matching*, not in the rewrites, so
the remedy is to do the same named steps without `simp`'s unifier:

| proof of the `Subtype.ext` goal | hb |
|---|---:|
| `simp [infTransCoeffLinearEquiv]` | 47 940 |
| `simp only [comp_apply, MonoidHom.comp_apply, toMonoidHom_eq_coe, coe_coe, …_symm_mk]; rfl` | 4 325 |
| `dsimp only [same list]; rfl` | 3 735 |
| `show A.ρ a x.1.1 = A.ρ a x.1.1 from rfl` | 2 609 |
| `rw [same list]; rfl` | 8 048 |
| bare `rfl` / `congrArg … .trans rfl` | 2 220 / 2 546 |

`dsimp only` is the sweet spot when you want every step named: it rewrites with the same lemmas
`simp` would use but never unifies a lemma against a subterm it does not syntactically own; the
closing `rfl` is the certified definitional content of §15. `show … from rfl` is the fastest
self-describing form. Rule of thumb from this round: on a goal whose terms are built from
`Rep.of`-abbrevs, reach for `dsimp only [named lemmas]` before `simp`, and never `simp [<your own def>]`.

**Correction (2026-08-30, from a three-lens review with traces).** The *mechanism* attributed above
to "abbrev-hidden heads" is wrong in two places, and knowing the right one matters upstream:

1. *Why plain `simp` fails here*: not nesting. Our `@[simps]` lemma `infTransCoeffLinearEquiv_apply_coe`
   is never retrieved (`simp.unify` trace: never even tried; `rw` with it succeeds). simp's
   discrimination tree indexes implicit *type* arguments, and the `LinearEquiv`'s declared domain
   `invariants ((A.quotientToInvariants H).ρ.comp …)` carries `(Rep.of _).ρ` projection nodes that
   simp's own `dsimp` pass reduces in the goal but not in the stored key. **Key drift.** Fix is local:
   state the carrier at the `Representation` level, `invariants ((A.ρ.quotientToInvariants H).comp …)`;
   then plain `simp` closes the two-layer goal (41 855 hb; 17 949 with `-isTrivial_def`). Same trap
   for `resInfCoeffLinearEquiv` and any `@[simps]` on a map whose type mentions `(X.quotientToInvariants S).ρ`.
2. *Where the heartbeats go*: `Representation.isTrivial_def` is an unconditional `@[simp]` lemma with
   the universal LHS `⇑?ρ ?g` and an `[IsTrivial ρ]` instance argument, so every `ρ g` subterm costs a
   failed `IsTrivial` instance search — made worse by `Rep.instIsTrivialOfOfIsTrivial`, whose key
   (`Rep.of` being an abbrev) is the universal `IsTrivial _` and reduces to `IsTrivial ρ → IsTrivial ρ`.
   `simp [infTransCoeffLinearEquiv, -Representation.isTrivial_def]`: 37 760 → **13 932** hb (−63 %),
   zero `IsTrivial` searches. Both are Mathlib-side, reducibility-independent, and worth an upstream
   report (or a `simp` attribute change on `isTrivial_def`).

Head-symbol matching *through* the abbrevs works (`ofQuotient_coe_apply`, `subrepresentation_apply`
fire in the rewrite trace); making `quotientToInvariants`, `ofQuotient` or `subrepresentation`
`implicit_reducible` measured **no effect** on the simp proofs (37 837 vs 37 760), and the 2×
definitional gain seen in a shadow experiment came solely from sealing the `Rep.of` wrapper — the
exact layer whose transparency Mathlib (and Edison's own #41054: "seal the `map`, keep the object an
`abbrev` for carrier transparency") protects, at the price of `(t : A)` coercions and the free
one-layer simp API. **Verdict: do not propose `implicit_reducible` for `quotientToInvariants`.**
What *is* upstreamable (all simpNF-clean as a set; the quotient lemma alone is rejected because
`ofQuotient_coe_apply` already dsimps its LHS): `toInvariants_apply_coe` (the only `@[defeq]`,
dsimp-usable form — `subrepresentation_apply` is `@[backward_defeq]` only), `quotientToInvariants_mk_apply_coe`,
and `quotientToInvariants_lift_apply` (genuinely new: plain simp makes no progress on it).

**"But doesn't sealing it as a `def` help?" — measured, no.** `Representation.quotientToInvariants` as
a plain `noncomputable def` + one rfl simp lemma, `Rep` wrapper kept an abbrev, key drift fixed
(so this is the fair comparison): plain `simp` 41 855 → 37 817 (−10 %), `simp [-isTrivial_def]`
17 949 → 16 406, while `dsimp only …; rfl` 3 735 → 4 478 and bare `rfl` 2 220 → 2 944 (+25–30 %,
the `rfl` now has to delta-unfold what was reducible). Residual profile of the sealed `simp`:
`isDefEq` 19.6 k — `MonoidHom.comp ?ψ` 4.6 k, the *new* lemma's own `↑((quotientToInvariants' ?ρ ?S) ↑?g)`
4.4 k (assigning `?ρ` still pays `checkTypes` through `↥(invariants …)`), our simps lemma 4 k — and
`whnf` of `A.quotientToInvariants'` still 5.3 k, because the `Rep.of` wrapper (which must stay an
abbrev for carrier transparency) is what gets unfolded per candidate lemma, not the Representation-
level def. "Unfolding too much" is the visible symptom, not the cost: the cost is lemma *matching*
over representation-valued metavariables plus `isTrivial_def`. A `def` is defensible as API hygiene
(construction + simps lemmas is Mathlib's norm for non-trivial objects), but it would be a migration
with a real blast radius for a performance gain that does not exist.

**Where the 4.3k-per-match really goes (the `(ofQuotient ?ρ ?S) ↑?g ?x =?= …` node).** Assigning
`?ρ` costs 186 and the instance 188; the rest is Lean comparing the *carrier type*
`↥(invariants (…))` of the two sides over and over inside the fields of `MonoidHom.instFunLike`
and `instMulZeroOneClassOfSemiring` (1.6k + 1.6k + 0.4k). Printed explicitly, the nested carrier
`↥(invariants ((A.ρ.quotientToInvariants H).comp (quotOfQuot H F).subtype))` is a **42 000-character**
term (every `Rep`/`Representation` instance spelled out, doubled by nesting); the goal side spells it
through the `Rep.of` wrapper and the lemma side through the Representation-level type of `?ρ`, so
the two are only defeq, not `Expr`-equal, and each field comparison re-walks them. Diffing the two
explicit spellings (`pp.explicit` on the goal vs `#check` of `toInvariants (A.ρ.quotientToInvariants H) _`)
shows **265 differences, all of one kind**: the goal carries the `Rep` structure's own instance
fields `@hV1 k (G ⧸ H) … (A.quotientToInvariants H)` / `hV2`, the lemma side the canonical
`@Submodule.addCommGroup k ↑A.V … (invariants …)` / `Submodule.module`. They are `with_reducible rfl`
(checked), so this is not a diamond — it is the price of instances bundled in `Rep`'s fields meeting
instances synthesised on the `Submodule` carrier, paid per field of every instance structure a lemma
match touches. This is why nothing at the lemma level helps: a Rep-spelled
`@[simp high]` lemma measured the same (37 968), because simp's dsimp pass normalises *terms* to the
Representation spelling but never the *types of local variables*.

**The remedy that works: do the computation at the `Representation` level, lift once.** The same
`simp [infTransCoeffLinearEquiv]` on the equivariance stated purely at the Representation level
(no `Rep.of` in sight) costs ~1k for the tactic — the 13.8k total of that theorem is *statement
elaboration* (`CoeT` 7.1k + `CoeFun` 5.0k coercion searches; stating it with `.1` instead of
coercions brings the whole theorem to 6.5k). The `Rep` iso then closes by
`Subtype.ext (infTransCoeffLinearEquiv_equivariant A H F h a x)` at **3.0k** (one bridging defeq),
versus 43–48k for `simp` on the `Rep`-level goal and 2.2k for bare `rfl`. Rule: `Rep`-level goals
are for `rfl`/`dsimp only`; anything that needs `simp` should be a Representation-level lemma.
(Measured with `trace.profiler` + `useHeartbeats`, root node; `#count_heartbeats` is not used —
Edison found it unstable.)

**`isTrivial_def`, file-wide (2026-08-30).** Whole-file `trace.profiler` roots for
`ChangeOfGroup.lean` (94 declarations): `attribute [-simp] Representation.isTrivial_def` takes the
file from 136 974 to 111 298 units (−19 %; wall 56.4 s → 52.9 s, typeclass inference 2.75 s → 1.99 s,
0 errors — nothing in the file needs it as a simp lemma); removing only the two universal
`Rep`-level `IsTrivial` instances (`instIsTrivialOfOfIsTrivial`, the `((Rep.of ρ).ρ.comp f)` one)
gives 119 778 (−13 %). **All of the gain is one declaration**: `infTransCoeffIso` 43 022 → 17 334 /
25 826; the other 93 are unchanged to the unit — because only that proof runs `simp` on a
`Rep`-level goal. Under the recommended `rfl`/`dsimp only` proof the file gains nothing from the
upstream fix. (Landed as Mathlib #43227, `b16b3be6f7`; CFT_clean bumped to `2ca39e6298` the same day — the only fallout was two `simp` calls in `Tate.lean` that closed `A.ρ g 1 = 1` for the trivial module through the simp lemma and now pass `isTrivial_apply` explicitly.) Mathlib-side the principled change is to delete the two identity instances (they
have universal keys because `Rep.IsTrivial` is an abbrev, so every failed `IsTrivial ρ'` search
unifies `(Rep.of ?ρ).ρ =?= ρ'` on a 42k-character `ρ'`); demoting `isTrivial_def` from `@[simp]`
gains more but has an unknown blast radius (Mathlib itself already writes `simp [-isTrivial_def]`
once, `RepresentationTheory/Basic.lean:348`). Next-largest item in the file, untouched by all of
this: `infCoinvCoeffIso` at 39 909, which carried the file's remaining `respectTransparency` flag.

**`infCoinvCoeffIso` and the `change`s (2026-08-30).** The coinvariants twin had the same anatomy
(a `change` restating the goal, then `rw [show … = _ from rfl]` and `simp only [<definitions>]`),
30 086 units after Edison dropped its flag. Replacing every `change` in the section by `dsimp only`
with the coercion lemmas (`LinearMap.comp_apply`, `MonoidHom.comp_apply`, `MulEquiv.toMonoidHom_eq_coe`,
`MonoidHom.coe_coe`, `LinearEquiv.coe_coe`, `Subgroup.coe_subtype`) and closing the iso by `rfl`
gives **3 355** (9×), with the other five declarations of the section within ±15 % and the helper
`quotientToCoinvariants_mk_apply` proved from `ofQuotient_coe_apply` + `toCoinvariants_mk` (817)
instead of unfolding `Rep.quotientToCoinvariants`/`Rep.ofQuotient` by name. Two dead ends worth
recording: (a) `rw [quotientQuotientEquivQuotient_apply_mk]` into the goal costs 10 k on its own
(the motive abstracts the `MulEquiv` inside a 40 k-character type) — let `rfl` absorb it; (b)
respelling the section's carriers at the `Representation` level to make the `simps` lemmas
retrievable made *elaboration* worse (`infCoinvForward` 5.8 k → 11.1 k, the `LinearEquiv` 5.6 k →
15.1 k, the iso 48 k and unsolved): the iso statement is `Rep`-level by necessity, and mixing
spellings costs more than it saves. The `Rep`-level rule stands: `dsimp only [named]; rfl`, never
`change`, never `simp [<def>]`.

**`conj_mul` (2026-08-30, diagnosis; B1–B2 applied the same day — in place it measures 8 123 = 411 + async 7 712, and the whole file now elaborates in ~6 s instead of ~50 s).** The original proof cost
**1 206 501** units (a `theorem`, so the cost is in the `[Elab.async]` node; `maxHeartbeats
1600000` was hiding it) and needed two `erw`s and a `change`. Root cause, from the goal states:
`simp only [conjCoeff, MulEquiv.toMonoidHom_eq_coe, res_obj_ρ, …]` unfolds `conjCoeff` into
`LinearMap.intertwiningMap_of_isIntertwiningMap (data…) (proof)` and then rewrites inside the
*data* arguments while the proof argument `conjCoeff._proof_1` keeps its original type — the goal
is well-typed only up to defeq, `rw` (which re-typechecks its motive) fails with an application
type mismatch, and `erw` is the only thing left; its default-transparency unification over the
2 700-character term is the 1.2 M. Two erw-free proofs, no `set_option`, no `change`: (i) the
original route with the `eqToHom`s eliminated *before* anything is unfolded and `conjCoeff`
reached only through a `rfl` API lemma `conjCoeff_hom_apply` — 19 135; (iv) fold both sides
with `← map_comp`/`← map_inclusion_eqToHom` and finish with `groupCohomology.map_congr
(conjHom_comp H σ τ)`, which removes `congr 1`, `res_transport` (the `▸` from
`groupCohomology.congr`) and the first `eqToHom` altogether — **7 161** (170×). `conj_one` is
already 1 404 and can stay. Upstream-shaped pieces that compile against Mathlib alone:
`Rep.res_eqToHom_hom_apply` (an `eqToHom` between two restrictions of the same representation is
the identity on vectors — Mathlib has no `eqToHom`-on-carrier lemma for `Rep`, `ModuleCat` or
`ConcreteCategory`) and `groupCohomology.map_inclusion_eqToHom` (the map along the inclusion of
two equal subgroups is `eqToHom`), both used in four files here.

### C10. Recounting erw per rewrite, and proving 221 of them innocent (2026-08-31)

Edison's observation: `erw [l1, l2]` is two rewrites, and `erw [l1]; rw [l2]` might work.
Both halves were made mechanical.

- **The recount.** The scanner now parses every erw bracket list (multi-line, nested
  brackets, `at` clauses, comment/string masking) and emits one item per lemma: 169 tactic
  calls held **352 rewrites** (lemmas-per-call histogram 1×78, 2×41, 3×22, 4×17, 5×8, 6×3).
  History is recomputed under the same rule, so the trend column stays comparable
  (pre-bump baseline: 367 rewrites).
- **The sweep** (`sweep_erw.py`, Part II §10): compile-verified demotion of each lemma to
  `rw`. Result: **221 of 352 demotable** (204 in proofs; 17 inside defs, gated), **131
  genuinely need erw**; 78 of 169 calls lose erw entirely. Zero timeouts, zero
  combined-verification failures, ~40 min on 6 workers. Applying the proof-side demotions
  would take the class from 352 to 148.
- **The false-negative lesson.** The first run reported 167. An adversarial review (19
  confirmed findings) caught that collapsing a multi-line call onto one line added a
  `longLine` linter warning, and the warning-equality check then vetoed the trial — 34
  multi-lemma calls failed for *formatting*, not mathematics. The fixed renderer wraps to
  the budget; the re-run recovered +54 rewrites with no per-file regressions. Rule: when a
  verdict compares compiler output, the edit under test must be style-neutral, or the
  check vetoes the wrong thing.
- **Soft debt.** `change` sites (719 in 84 files at the time of writing) join the tracker
  as a *soft* class — the same defeq-restating pathology, recommended fix, excluded from
  the strict total. No campaign has targeted them yet; the flat trend column is the point.

### C11. Golfing the 3×3 δ-anticommutativity, and what it wants from Mathlib (2026-08-31)

`les_δ_δ_anticomm` (LongExactSequence.lean) was a 258-line staircase carrying the file's
only `respectTransparency` flag and its only `change`. Three-lens investigation first
(hbprof-style profile, flag-removal compile, transparency probes), findings compile-verified
by adversarial agents; then the rewrite.

- **Root cause, made precise.** The statement composes `δ` across `(𝒮.map π₁).X₃ ≡ 𝒮.X₃.X₁`,
  which holds **only at default transparency**. Verified rule: term-mode operations
  (`exact` / `refine` / `have` / `congrArg`) cross that seam unaided; keyed matching
  (`rw`, `simp`, instance synthesis) never does. The flag existed to let four keyed steps
  match across the seam.
- **The fix is a spelling, not a flag.** Literal-`mk` columns (`𝒮.colₖ := ShortComplex.mk
  𝒮.f.τₖ 𝒮.g.τₖ _`, staged in ForMathlib) are *reducibly* the grid objects — but only as
  `abbrev`; a plain `def` loses `with_reducible rfl`. `𝒮.map πₖ = 𝒮.colₖ` stays plain `rfl`,
  so a private aux theorem states the columns in `colₖ`-spelling and the public statement
  (unchanged, four callers in AcyclicResolution) is the aux applied — the transport is
  definitional, no `show`, no linter suppression.
- **The golf.** Four hand-built δ-witness blocks became four calls of a new
  `δ_apply_of_comp_eq` (δ-representative from a *chosen* lift, cocycle-ness included — the
  choice must be shared between the two paths, which is why `exists_δ_cochain_repr` could
  not be used); the 60-line sign chase is its own lemma with the six witness equations as
  hypotheses; helpers replaced by Mathlib (`Function.Surjective.comp_left`,
  `ConcreteCategory.congr_hom`, `map_sub`/`map_add`) or staged for it. Debt: −1
  `respectTransparency`, −1 `change`, **no new flags** — the golfed aux fits the default
  heartbeat budget with a wide margin (~18,600 units, <10% of 200000, by
  `trace.profiler` + `useHeartbeats` on the final text, 2026-08-31). A
  `maxHeartbeats 400000` briefly shipped with a "measured >200000" comment; that
  measurement was of a *mid-golf iteration*, not the final proof, and the adversarial
  review caught it (the flag was removed on the branch). **Lesson: re-measure on the
  final text before writing a `-- measured` comment; a stale measurement is worse than
  none, because the convention tells everyone not to test-remove it.**
  Doc bugs fixed on the way: the docstring credited a nonexistent `hrow₂` and misattributed
  the common lift; a comment referenced a ghost variable `e`.
- **Staged for Mathlib** (`CFT/ForMathlib/`, PRs to be opened; restructured 2026-08-31 onto
  Mathlib's own two-tier ladder after a 4-survey audit of the pinned tree):
  * `Algebra/Exact/Basic`: dependent `Function.MulExact.piMap` (primary; choice-free proof
    via the `@[simp]` `Set.range_piMap`) + `comp_left := .piMap fun _ ↦ h`, both
    `@[to_additive]` — mirroring the `Injective/Surjective/Bijective.{piMap, comp_left}`
    symmetry one level below.
  * `Algebra/Homology/ConcreteCategory` (new): `ShortExact.exists_δ_apply_of_g_eq` +
    `exists_δ_apply` — the witness-*producing* forms of `ShortExact.δ_apply`, at the
    general concrete-category `HomologicalComplex` layer where all the δ machinery lives.
    Proof is ~4 lines with **no pointwise choice** (lift via `exact_iff_of_hasForget` on
    the `eval`-mapped short complex; cocycle-ness baked into `cyclesMk` via the existing
    `d_eq_zero_of_f_eq_d_apply`). Pays twice: `GroupHomology` has the same wrapper shape.
  * `RepresentationTheory/…/GroupCohomology/LongExactSequence`: thin wrappers in the shape
    of Mathlib's own `δ_apply` — `exists_δ_apply_of_comp_eq` (now a **two-component** existential;
    cocycle-ness dropped from the statement, recoverable by name) and `exists_δ_apply`;
    plus `d_eq_zero_of_comp_eq_d` (the named extraction of the anonymous obligation inside
    Mathlib's `cocyclesMkOfCompEqD` — in the PR, `cocyclesMkOfCompEqD` gets redefined
    through it), `iCocycles_cocyclesMkOfCompEqD` (its missing projection lemma; NOT
    `@[simp]` — verified inert, its LHS is not in simp-normal form, and Mathlib's parent
    `iCocycles_mk` is unmarked too),
    and the applied forms `cochainsMap_id_f_apply` / `cochainsMap_id_comm_apply`.
    **Zero new flags**: the first draft of `d_eq_zero_of_comp_eq_d` mirrored the scoped
    `backward.defeqAttrib.useBackward` that Mathlib carries on `cocyclesMkOfCompEqD`;
    Edison removed it and proved the same statement flag-free with `simp only` + a
    `conv_lhs … rw!` that retargets the complex spelling. Mirroring an upstream flag is
    **not** a reason to add one here (2026-08-31).
  * `Algebra/Homology/ShortComplex/Basic`: `ShortComplex.transpose` — reflection of a
    `3 × 3` diagram across its diagonal — with `transpose_transpose` (`rfl`), `map_πₖ`,
    and the `ShortExact.rowₖ` / `ShortExact.colₖ` accessors. Mathlib has **no** API for
    `ShortComplex (ShortComplex C)` at all (`grep` finds zero occurrences), so this is
    the whole scaffolding a nine-lemma / `3 × 3` development needs. Supersedes the
    earlier `col₁/col₂/col₃` abbrevs: `𝒮.transpose.Xₖ` is the same literal-`mk` term
    (`with_reducible rfl`), but one construction now yields the rows, the columns, and
    the two-hypothesis packaging — so the six exactness hypotheses of the 3×3 statement
    collapse to `𝒮.ShortExact` + `𝒮.transpose.ShortExact`, with the row/column duality
    manifest. Idea taken from a Tate-cohomology development of the same theorem
    (2026-08-31).
  * `RepresentationTheory/…/GroupCohomology/Basic`: `d_comp_d_apply`, `cocyclesMk_add`,
    `π_cocyclesMk_d` — element-level cocycle plumbing, still staged. The restructure left
    it in place but the earlier review pass changed two signatures: `d_comp_d_apply`'s
    `(A : Rep k G) (n : ℕ)` became implicit (inferable from the cochain), and
    `cocyclesMk_add` was flipped to the `Submodule.Quotient.mk_add` orientation
    (`cocyclesMk (a + b) = cocyclesMk a + cocyclesMk b`), so its use in the 3×3 proof now
    rewrites right-to-left. `d_comp_d_apply` lost its only δ-ladder consumer in the
    restructure (it fed the deleted `h9` step) but is still used by the 3×3 sign chase.
  The old 7-`have` `δ_apply_of_comp_eq` proof (hExact/hgy/hgdY/h9/hx0…) is gone — the
  wrapper is now three lines, and the lemma is renamed `exists_δ_apply_of_comp_eq` (an
  `∃`-conclusion takes the `exists_` prefix, and it parallels the tier-1
  `exists_δ_apply_of_g_eq` it wraps). The reason the old proof was long: the
  h9+hx0 block duplicated `d_eq_zero_of_f_eq_d_apply` (already executed inside our own
  conclusion's `cocyclesMkOfCompEqD`), and hExact duplicated the degreewise exactness
  Mathlib packages as `map_cochainsFunctor_eval_shortExact`. Proposed upstream while
  there: restate `δ_apply`'s `hy` as `X.g.hom ∘ y = z` (it is cochainsMap-form while `hx`
  is ∘-form — the asymmetry `hgy` existed to shim). Left to PR review: the differential
  spellings (`inhomogeneousCochains.d A n` vs `(inhomogeneousCochains A).d n (n+1)`),
  `π_cocyclesMk_d`'s `_eq_zero` suffix, and the `exists_δ_apply_of_g_eq` name.
- **Two traps for next time.** (1) `(inhomogeneousCochains A).d (n+1) (n+2)` and
  `inhomogeneousCochains.d A (n+1)` are NOT defeq for open `n` (`CochainComplex.of.d`'s
  `if` needs `Nat.decEq n.succ.succ n.succ.succ` to reduce, which it does not on free
  variables) — bridge with `inhomogeneousCochains.d_def`, never rely on `exact`.
  (2) Existentials produced by `Function.Exact.comp_left` / `Surjective.comp_left` carry
  beta-redex types (`(fun x ↦ f ∘ x) a = w`); re-`have` them at the clean type immediately
  (defeq), or every later `rw`/`simp` fails to key on them.
- **Wrapper-glue traps** (from the 2026-08-31 restructure; the general-layer statements
  live in `(forget₂ C Ab)` language and the groupCohomology wrapper crosses back):
  (3) `simp`/`simpa` CANNOT rewrite `(X.map (cochainsFunctor k G)).X₂` to
  `inhomogeneousCochains X.X₂` inside `.d`-applications — the complex sits in a dependent
  position, so `ShortComplex.map_X₂` never fires and the hypothesis comes back
  "unsimplified". Do not fight it with bigger simp sets: the spellings are **defeq at
  default transparency**, so a plain term-mode ascription (`have h' : ⟨clean type⟩ := h`)
  crosses in one step — the same way Mathlib's own `δ_apply` passes `hz`/`hy` straight
  into the general lemma. Keep hypotheses in *complex-level* `d`-form when crossing
  (converting to standalone `d` first re-opens trap (1)).
  (4) `set_option` + doc-comment ordering: the flag line must come BEFORE the `/-- … -/`
  docstring. `flag in` → docstring → theorem is the order that WORKS; docstring →
  `flag in` → theorem fails with `unexpected token 'set_option'; expected 'lemma'`,
  because a docstring demands the declaration immediately. Same parser trap as
  §C-scoping #9, still easy to hit.
  (5) **`simpa` vs `simpa using h` across the ModuleCat seam.** `simpa using h` normalises
  the hypothesis *as well as* the goal, and the extra normalisation can strand the two at
  different `Eq` **type indices** — here `@Eq ↑((X.map (cochainsFunctor k G)).X₁.X (j+1))`
  against `@Eq ((Fin (j+1) → G) → ↑X.X₁)` — while both sides *print identically*, so the
  error reads as a type mismatch between two visibly equal statements. Bare `simpa`
  normalises only the goal and closes by `assumption`, which never introduces the
  divergence. When a `simpa using h` fails on what looks like the same statement, check
  the implicit index with `set_option pp.explicit true` before touching the proof.
- **Second golf pass — split, don't chase** (2026-09-18, on Edison's request to "reduce the
  amount of haves and split lemmas further"). The aux `les_δ_δ_anticomm_aux` went from
  55 lines / 12 `have`s / 8 `obtain`s to **30 lines / 0 `have`s / 4 `obtain`s**, and after the
  review pass the whole file has **zero `have`s** (from 16). Five extractions: three staged for
  Mathlib — `groupCohomology_induction_on_cocyclesMk` (induct on classes presented as
  `π (cocyclesMk f hf)`), `exists_δ_δ_apply` (two consecutive connecting maps on a chosen lift,
  returning the whole staircase; used once per path, so it halves the aux by itself), and the
  coboundary pair `π_cocyclesMk_eq_zero_of_eq_d` / `π_add_eq_zero_of_add_eq_d` — plus two
  private ones in Foundations, `comp_eq_neg_of_comp_eq_sub` (the sign) and
  `d_eq_comp_of_comp_eq_sub`, which were the sign chase's last two `have`s. Design note on
  `exists_δ_δ_apply`: the second short exact sequence is spelled `ShortComplex.mk f g _` with
  `g : Y₂ ⟶ X.X₁`, so `δ hX ≫ δ hY` typechecks on the nose; the transpose columns unify with it
  by unfolding the `abbrev`, the row `𝒮.X₁` by structure eta.
  The 3-lens adversarial review (15 confirmed, 1 refuted) corrected two of my own claims:
  the three `(?_ : …)` ascriptions on `comp_left`, which I had documented as load-bearing
  against the beta-redex trap, are **not** once the goal is opened by a `calc` whose first term
  fixes the shape — so trap (2)'s remedy is "state the first `calc` term", not "ascribe"; and
  the additive coboundary lemma is properly a `subst` corollary of the general
  `π_cocyclesMk_eq_zero_of_eq_d`, which removes all three of its `have`s. Lesson: when a proof
  is "a million `have`s and one `exact`", the `have`s are usually reusable lemmas in disguise —
  name the *moves* (present a class, walk a staircase, consume a sign chase), not the facts.

### C12. Continuous inflation rebuilt on Mathlib's inflation PR (2026-09-23)

Set out to remove the `HEq` transport from `ProfiniteCohomology/Inflation.lean` after a look at
rmhi/ctsToDiscrete (Richard Hill's inflation for continuous cohomology), on Edison's request to
learn from its *setup*, not its proofs. Verdict on the reference: better setup (the finite layer
is the invariants of the topological module itself, with the subspace topology, so the inclusion
is `Subtype.val`; inflation is natural in the coefficients; any normal subgroup works), worse
execution as a repo file (a restriction machinery that Mathlib's `ContinuousCohomology.map` has
since replaced; a `respectTransparency` flag in the naturality proof). Then, on Edison's prompt,
found that the reference *is* Mathlib #41545 (rmhi, open, no reviews, blocked on #41539 — Edison
co-author — which renames `ContinuousCohomology.map` to `resMap` and has waited since July for a
decision on `TopRep` itself). Edison's call: stage #41545's names, so the bump that brings it in
deletes our files without touching downstream.

- **What changed.** The layer is `(relInvariantsFunctor k S).obj X` for any `X : TopRep` and any
  normal `S`; `continuousInf X n S` is one `ContinuousCohomology.map` of `QuotientTopGroup.mk S`
  and `inflιapp S X` — #41545's `inflApp` spelled through `map` (they agree by #41539's
  `ResMap_eq`), and the twin of `groupCohomology.infNatTrans`. Open subgroups and `discreteModel A`
  enter only in `FiniteLayerCocone.lean`. The functor and cocone laws are `map_comp` then
  `map_congr` with `ext; rfl` arguments. Deleted: `heq_of_res_eq`, the two `_heq` lemmas, the local
  `map_congr`, `quotQuotMap` and its lemmas, `quotHom`, `coeffInf`, `coeffInfl_res_comp_coeffInf`,
  `fixedRepTop` and its instance, `discreteQuotient`, ~40 lines of `letI`/`haveI`
  discrete-topology boilerplate (`discreteModel` keeps three lines: Mathlib's discrete instances
  cover the rest, but there is no discrete `ContinuousSMul` instance), and a stale
  "measured >200000" comment that had swallowed the docstring of `continuousInflationMap_comp`.
  Debt: −1 `maxHeartbeats` (`finiteLayerSystemCont`); root `[Elab.command]` node under
  `trace.profiler.useHeartbeats`, final text: `finiteLayerSystemCont` ≈500 units,
  `finiteLayerCocone` ≈10,000 units (old text: 281,605 and 41,282, over and under the 200000
  default; run-to-run drift is below one percent). No new flags.
- **Staged in `CFT/ForMathlib`.** From #41545, verbatim (Richard Hill's header kept):
  `Topology/Algebra/Group/Quotient.lean` (`QuotientTopGroup.mk`, `coe_mk`) and
  `RepresentationTheory/Homological/ContCohomology/Inflation.lean` up to its `ContinuousCohomology`
  section (`ContRepresentation.relInvariants`, `relInvariantsRho`, `relInvariantsInfl`, the two
  `relInvariantsIntertwining`s, `TopRep.relInvariantsFunctor`, `inflιapp`, `inflι`) — the rest
  needs #41539's `resNatTrans`/`HₜFunct`. One `simp` argument the PR lists is unused on our pin and
  is dropped with a comment. Ours, a candidate for #41539 or a follow-up:
  `ContinuousCohomology.map_congr` (`ContCohomology/Functoriality.lean`; becomes `resMap_congr`
  at the #41539 bump, when `map`/`map_id`/`map_comp` become `resMap`/…). Not upstream at all:
  the layer-to-layer maps `coeffInfl`, `continuousInflationMap` and their laws, and
  `QuotientTopGroup.map` (`Topology/Algebra/Group/Quotient.lean`, next to #41545's `mk`): the
  continuous twin of `QuotientGroup.map`, which replaced a bespoke `quotQuotHom` on Edison's
  "shouldn't it just be called `QuotientTopGroup.map`?".
  A first version staged continuous twins of Mathlib's *discrete* names
  (`ContRepresentation.quotientToInvariants` & co.); retired the same day for #41545's.
- **Two traps met, both in §8.** (1) `inflιapp N π` is typed over `res (QuotientGroup.mk' N)`
  while `map (QuotientTopGroup.mk N)` elaborates `res ↑(QuotientTopGroup.mk N)`: defeq, so the
  cocone law was first the term `(map_comp …).symm.trans (map_congr …)`, where
  `rw [← map_comp]` fails. On Edison's "do they have to be `def`s?": `def` vs `abbrev` was not
  the lever (`rw [π_map]` failed through both, and after `unfold`); retyping `inflιapp` as the
  `abbrev coeffInf` over the coercion `map` elaborates is. Now `continuousInf` and
  `continuousInflationMap` are `abbrev`s like Mathlib's own `map`, the laws are
  `rw [← map_comp]`/`map_id` proofs, and `rw [π_map]`/`simp only [π_map]` go through
  `continuousInf` (final text: functor ≈500 units, cocone ≈10,000; inlining the laws into the
  functor fields instead exhausted the whole budget at `map_id`, so the names stay). (2) The
  `OpenNormalSubgroup → Subgroup` coercion inside a `Functor` structure instance was *postponed*,
  leaving a metavariable in the fields' expected types; `map_id` then unified
  `QuotientTopGroup.map _ _ _ ?h₁ =?= QuotientTopGroup.map _ _ _ ?h₂` by unfolding through
  `QuotientGroup.lift` and `MulAction.orbitRel` instead of by proof irrelevance — not finished
  after 900 s at `maxHeartbeats 0`. Ascribing `(U.unop : Subgroup G)` in the `obj` field (the
  one load-bearing site, by measurement) brought it to ≈500 units. The old text's 281,605
  units were a *different* mechanism — its fields took `OpenNormalSubgroup` directly, no
  coercion — so the old flag is gone because the `fixedRepTop`/`HEq` machinery is, not because
  of this fix. (3) The `TopRep.{u}` pin, see §8.
- **Review.** Mathlib-quality lens with adversarial verification on the first version (7
  confirmed: a `defsWithUnderscore` lint, the dangling §C12 pointer, an unused `quotQuotHom_mk`,
  four proofs brought to the discrete twins' shape); the `map_congr` proof fix
  (`subst; congr; ext; simp`) survives into this version. Then three lenses on the final text
  (Agent tool, each self-verifying by compilation): correctness (no blockers; two blueprint
  tags moved, one import note, binder order and authorship in the staged `Quotient.lean`),
  conventions (the two factual corrections above, `noncomputable` dropped from `coeffInfl` and
  `discreteModel`, unused import/opens, blueprint-tag placement, the universe-pin comment) and
  simplification (the three laws as terms, `coeffInfl` as an anonymous constructor,
  `leOfHom f.unop` for the functor's `map`, the cocone naturality as a term, `discreteModel`'s
  instance block cut from six to three lines; `map_congr` kept in the discrete twin's shape and
  no `map_mk` added, being unused). Pre-existing, not fixed: `FiniteLayerCocone.lean` and
  `ContinuousCochain.lean` cite `Colimit.lean`, `ColimitBridge.lean`, `HomologyCochainColimit.
  lean`, `ColimitReflect.lean`, `RestrictionColimit.lean` and `isColimit_finiteLayerCocone`,
  none of which exist in the repo.

### C13. Why `invSESbChangeτ₂_id_hom` needed `maxHeartbeats` (2026-09-24; resolved in §C14)

Asked for an in-depth reason on branch `edison/maxHeartbeat2`. Measured in the build clone at the
branch head and, for the pre-bump comparison, read-only in `/home/edison/cft` (v4.31.0, Mathlib
`fabf563a`). Five fix strategies were run in parallel and each verified by an independent
adversarial agent.

- **What the flag buys.** Minimal budgets, bisected with `set_option maxHeartbeats N` (the only
  operational measure — `trace.profiler` raw totals are not on this scale):

  | proof | minimal budget |
  |---|---:|
  | current proof, pre-bump | 190,000–195,000 |
  | current proof, now | 215,000–220,000 |
  | same proof, universes pinned `.{u, u}` | 7,500–10,000 |
  | proposed one-liner | ~1,300 |

  The proof is byte-identical across the bump; it passed the default by ~3% before and the bump
  added ~12%. The flag grants over 7× the need. The flag was added in 5c02833 ("finish bumping").
- **Mechanism.** Two layers (§8). The trigger: `have hmid` and `have e` equate morphisms at objects
  spelled `Rep.res (MonoidHom.id G₁) (shiftUp A)`, `shiftUp (Rep.res id A)` and `shiftUp A`, and
  abbrev layers make every such defeq unfold `shiftUp` to the colimit cocone. The multiplier: the
  spare universe on `shiftUp`/`shiftUpChange`/`shiftUpChange_id` leaves `max u ?v =?= u` postponed,
  so no result is cached — 270,143 postponed level constraints for `hmid`'s statement alone; the
  colimit construction unfolded 16,548 times against 474 in the fixed proof. Evidence it is the
  multiplier: pinning the universes follows the same unification path node for node, each node
  50–120× cheaper. The pinned variant costs the same before and after the bump (10.38M vs 10.17M
  raw), so the bump's 12% is uncached re-solving, correlated with Mathlib splitting
  `resFunctor.map` into a separate `resMap` (not bisected).
- **Corrections.** The site comment ("heavy `whnf` on the dimension-shift invariants transport") and
  the dashboard annotation (cokernel `whnf` under reduced transparency, a MonoidAlgebra symptom, fix
  by a coefficient simp lemma) were both wrong: it is `isDefEq`, the declaration carries no
  transparency flag, and no new lemma is needed.
- **Proposed fix — not applied.** Delete the flag and its comment and replace the body with
  ```lean
    LinearMap.ext fun x => Subtype.ext (congrArg (fun f => f.hom x.1) (shiftUpChange_id A))
  ```
  (term mode, `:=` instead of `:= by`). It argues on vectors from `shiftUpChange_id`'s own
  statement, so no mixed-object equation is formed. Verified five times independently: flag-free at
  the default budget, minimal budget 1,250–1,300, statement identical as an elaborated expression,
  whole file compiles in a scratch copy with both consumers (`invSESbChangeτ₁_id_hom` and the use
  near line 1503), axioms standard. Minimal-diff alternative: keep the old proof and write
  `shiftUpChange.{u, u}` / `shiftUpChange_id.{u, u}` in the two `have`s (7,500–10,000). If adopted,
  reword the docstring's last sentences, which describe the old route.
- **Wider lead, unmeasured.** By a text scan on 2026-09-24, 7 of the 18 remaining `maxHeartbeats`
  flags sit on declarations whose bodies mention `shiftUp`/`shiftUpChange` (ChangeCompat ×3,
  CorestrictionResolution ×2, Shapiro, this one), plus one `synthInstance.maxHeartbeats` and 30
  `respectTransparency` flags (InflationRestriction 11, InflationRestrictionGroupChange 10,
  ChangeCompat 4, CorestrictionResolution 2, DimensionShift 2, DimensionShiftFunctor 1). If the
  spare universe is the multiplier there too, giving `shiftUp` a single universe in
  `DimensionShift.lean`, or pinning `.{u, u, u}`, could move several at once.
- **Resolved (2026-09-25, §C14).** The flag and its comment are gone, and the one-liner above is
  now the proof. At 8448898, after `DimensionShift` got a single universe, the flag was already
  surplus: the old proof needed 9,800 units.

### C14. `InflationRestrictionGroupChange.lean` rebuilt functor-first (2026-09-25)

This follows §C13 and the dimension-shift comparison with kbuzzard/ClassFieldTheory. We took the
*setup* of its `Cohomology/Functors/UpDown.lean` (functors defined as cokernels of natural
transformations, `@[simps, implicit_reducible]` on the defining structures, δ squares from
`δ_naturality`), not its proofs. The file makes the inflation-kernel recursion engine (the
`FunctorialKerInflation` section of `InflationRestriction.lean`) functorial in the *ambient
group* along `q : G₂ →* G₁`, `H₂ ≤ H₁.comap q`.

Edison's binding decisions:
- API compatibility is soft: every piece of mathematical content survives, and every change is documented old → new → why (table below).
- `@[implicit_reducible]`/`@[simps]` are allowed on the new functor definitions.
- No new `set_option` of any kind.

It was built on top of the single-universe `DimensionShift` (the §C13 root cause, fixed first). A
planning run, then two competing designs, then a judge:

- **Chosen: keep the names, add the functors.**
  - Each object-level map is now `abbrev old … A := (oldNatTrans …).app A`, defeq to its old body, and its naturality lemma is the `naturality` field. Exceptions, where the old `def` stays and the natural transformation has `app := old`: `indChange` (to keep its carrier universe general, fixed in review), `invSESbChangeτ₁`, `invSESbChangeτ₃`, `invSESbChange`.
  - Each identity/composition law keeps its old pointwise statement.
  - The end product `kerInflationRecShortComplexFunctorChange` is a morphism of short complexes of functors. Its three legs are the kernel natural transformations, and its two squares are `ext A` of the pointwise squares. The old `kerInflationRecShortComplexChange` is its evaluation at `A`.
  - Generic layers:
    - `cokerFunctor α`/`cokerFunctorChange` in the leaf module `DimensionShiftFunctor.lean`. `shiftUpFunctor` is `rfl` to `cokerFunctor shiftUpι`, and `shiftUpMap_id`/`_comp` are its `map_id`/`map_comp`.
    - `kerFunctor α`/`kerFunctorChange` in IRGC. The engine's kernel functors are `rfl` to `kerFunctor` of their natural transformations, at 1.9–5.9k each, so they were not redefined.
    - `groupCohomologyChangeNatTrans` in IRGC, with components `groupCohomology.map f (θ.app X) n`. Mathlib has `resNatTrans`/`infNatTrans` but no change-of-group natural transformation along a coefficient map.
  - The two δ squares are `map_comm_δ` (ChangeCompat) fed with the fields of short-complex change morphisms, which are components of natural transformations.
- **Rejected: move the old names onto the natural transformations (pure functor).**
  - About 45 declarations would have changed shape, and unported consumers would need `.app`/`congr_app` rewrites.
  - Its natural-transformation-level recursion squares cost 48–104M raw each. The end product alone needed a budget in (75000, 90000], so it would have needed a new flag.
  - It also edited `DimensionShift.lean`, which has ~25 dependents.
- **Rejected: route through Mathlib's `Limits.coker`/`Limits.ker` via `natTransArrow`.** The hand-built `@[simps, implicit_reducible]` functors in kbuzzard's `up` shape are `rfl` to the engine's spellings, and that is what makes the `abbrev` components free.

Result:
- IRGC:
  - `set_option` 26 → 0: 25 `backward.isDefEq.respectTransparency false` and the `maxHeartbeats 1600000` of §C13.
  - `erw` 4 → 0.
  - `change`/`show` 6 + 2 → 3 `change`. These are the equivariance `change`s inside the coefficient maps.
  - 2,219 → 1,766 lines; 80 → 122 declarations.
- DSF: `set_option` 2 → 0; 71 → 155 lines.
- No new flag anywhere. The engine, `DimensionShift.lean` and `Induced.lean` are untouched.
- `@[simps, implicit_reducible]` only on the two generic functors `cokerFunctor` and `kerFunctor`. No `@[simps]` on any natural transformation or on `invSESbFunctor` (none of the generated lemmas was used; removed in review).

Measured with `trace.profiler` + `trace.profiler.useHeartbeats` (threshold 20,000 raw) on the final
text, reading every root `[Elab.command]`/`[Elab.async]` node. Nested command roots (a `lemma`
and the `theorem` it expands to, `omit … in`) are counted once, and elaboration (command + async proof),
kernel (`addDeclCore`) and linters are kept apart (old side = the 8448898 file compiled against
the old DSF). An earlier version of this table summed only roots
≥ 1M and counted each `lemma` twice (529.9M → 438.5M); the figures below replace it.

| IRGC (raw heartbeats) | before (8448898) | after |
|---|---:|---:|
| elaboration | 517.6M | 428.6M (−17%) |
| kernel | 26.1M | 68.2M (+162%) |
| linters | 28.1M | 27.5M |
| all roots | 571.8M | 524.3M (−8.3%) |
| largest single root | 81.0M (`kerInflationShiftFunctorChange`, the def) | 16.9M (`kerInfShiftKerPcatChangeNatTrans`) |
| `kerInflationShiftFunctorChange_change_id` | 73.5M | 6.7M |

- The kernel increase sits in the new natural-transformation definitions and the end product
  (`kerInflationRecShortComplexFunctorChange` 11.3M, `kerInflationShiftFunctorChange_comp_ι` 5.6M,
  `kerInfShiftKerCompChangeNatTrans` 4.4M, `kerInflationShiftChangeNatTrans` 3.7M); the largest old
  kernel root was 1.8M.
- Unprofiled wall-clock is flat to slightly worse: IRGC alone, 3 alternating runs, old 14.9 s /
  new 15.6 s wall (30.8 s / 32.7 s user CPU); a second batch of 6 runs gave the same picture.
- DSF: `shiftUpMap_id` / `shiftUpMap_comp` 1.04M / 1.50M (flagged) → 0.61M / 1.32M elaboration;
  the file as a whole 3.8M → 13.7M (the generic cokernel layer is new).
- Engine (`InflationRestriction.lean`, source unchanged, recompiled against the new DSF), same
  accounting at threshold 100,000: all roots 1,125.4M before, 1,123.7M after (noise).

Verification (final text, after review round 2):
- Cold build (`rm -rf .lake/build && lake build CFT`, 03:23–03:27 UTC): 2912 jobs, EXIT 0, no
  errors; the same 73 warnings as the 8448898 baseline, line for line (69 header-linter, 2 `<;>`,
  2 deliberate `sorry`); none from IRGC or DSF.
- Signature hashes (`dashboard/tools/sigcheck.lean`), 8448898 vs final: types changed only for the
  6 hand-stated `_assoc` lemmas; values changed only for the 8 re-based definitions; the engine's
  250 hashes and DSF's old 5 are identical. Two auto-generated `congr_simp` helpers are no longer
  in the olean.
- Elaborated comparison with the old universe parameters held rigid (old file compiled under a
  renamed namespace): all 91 old types (80 + 11 `_assoc`) keep their universe parameters and are
  definitionally equal to the new ones (85 syntactically equal; the 6 others are the hand-stated
  `_assoc`), and all 20 old `def` values are definitionally equal. An earlier check that
  instantiated all universes with one `u` had hidden that `indChange` and four lemmas had lost
  their carrier universe; that is fixed (`indChange` is the old `def` again, and
  `indChangeNatTrans` has `app := indChange`).
- The consumer patterns of the unported files compile against the new file (probes run with the
  consumers' own flags).

What to take from it:
- The three rules in Part I §1.17 and Part II §8 ("`@[reassoc]` without the flag" and "state change-of-group laws pointwise").
- §C13's diagnosis was right. With the spare universe gone, the heartbeat flag was already surplus, and the transparency flags were all avoidable by term chains and generic ι/π-lemmas.
- Re-basing a `def` on a natural-transformation component can silently narrow its universes (§1.17 exception). The pp.all signature hashes did flag `indChange`; the mistake was reading that drift as harmless, and a defeq check that collapsed universes seemed to confirm it.

**Porting notes for the unported development** (`/home/edison/cft`). Of the 80 names, 32 are used there, and all keep name and statement. Three kinds of edit:
- `rw [kerInflationShiftFunctorChange]` → `rw [kerInflationShiftFunctorChange_eq]`, at `ContinuousInfResShiftLayerLeft.lean:417` and `ContinuousInfResRecSES.lean:516`. Rewriting with the `abbrev` now exposes `(…NatTrans …).app A`.
- Optional de-duplication: the local `kerInfShiftKerPcatFunctorChange_naturality` (`ContinuousInfResRecSES.lean:269`) and `kerInflationShiftFunctorChange_naturality` (`:505`) are now upstream with identical statements and no flag. Keeping them is not ambiguous for their callers, which live in `namespace CFT.ProfiniteCohomology` (current namespace wins over `open CFT.Foundations`); `:505` then needs the `_eq` edit above at `:516`. Ported flag-free, their `rw [Category.assoc, …]` chains fail at the seam, so the flag-free port is to delete them.
- Nothing to do at `ContinuousInfResRecSES.lean:284`: `rw [kerInfShiftKerPcatFunctorChange_comp_ι_assoc q H₂ H₁ h M m]` still works, because the hand-stated `_assoc` keeps the explicit arguments.
- Likewise nothing to do at `ContinuousInfResRecSESGeneric.lean:193–207`: the `ShortComplex.hom_ext` + `exact …_change_id` pattern still typechecks, because the legs are `rfl`.

**Follow-ups.**
- `kerFunctor`/`kerFunctorChange`, `cokerFunctor`/`cokerFunctorChange` and `groupCohomologyChangeNatTrans` are ForMathlib candidates (search the open PRs first, Part I §1.14).
- Replace `qSubgroupRestrict` by `(q.subgroupComap H₁).comp (Subgroup.inclusion h)`.
- The flag on `cokernelπ_shiftUpMap` (`DimensionShift.lean`) would go if the generic cokernel layer moved into `DimensionShift.lean`. That invalidates its ~25 dependents, so it is Edison's call.
- Natural-transformation-level identity/composition laws were omitted on purpose (Part II §8).

**Old → new → why**, all 80 declarations. [C] marks the 32 names used by the unported development. `proof`: identical (modulo comments/whitespace), cosmetic, edited, re-based (body is a NatTrans component, defeq to the old one) or rewritten. The 26 flags (and the 4 `erw`) sat on exactly the 26 rows whose `how` says "flagged" or names `maxHeartbeats`.

| old | new | how | why | proof |
|---|---|---|---|---|
| `quotMap` [C] | `quotMap` | kept verbatim | Unchanged. | identical |
| `invariants_le_resInvariants` | `invariants_le_resInvariants` | kept; proof unchanged (only comment lines removed) | Unchanged. | identical |
| `quotInvariantsChange` [C] | `quotInvariantsChange := (quotInvariantsChangeNatTrans q H₂ H₁ h).app A` | same statement and universe generality; `def` → `abbrev` of the component of the new `quotInvariantsChangeNatTrans`, whose `app` is the old `Rep.ofHom` body verbatim | Functor first: the map is now the component of a natural transformation, so its coefficient naturality is the `naturality` field. The `abbrev` keeps name and type; the body is defeq to the old one. The NatTrans feeds `groupCohomologyChangeNatTrans` and the whiskered legs. | re-based |
| `quotInvariantsChange_hom_apply` | `quotInvariantsChange_hom_apply` | kept verbatim (`@[simp]`, `rfl`) | Unchanged. | identical |
| `quotMap_comp_mk'` [C] | `quotMap_comp_mk'` | kept verbatim | Unchanged. | identical |
| `inf_change_of_group` [C] | `inf_change_of_group` (+ NatTrans form `infNatTrans_change`) | kept verbatim; new `infNatTrans_change` (`infNatTrans ≫ resNatTrans = infSourceChangeNatTrans ≫ Res q ◁ infNatTrans`, Mathlib's legs) is `ext A; exact (inf_change_of_group …).symm` | Unchanged. The NatTrans form is new because `kerInflationChangeNatTrans` is the kernel base change of that square. | identical |
| `kerInflationFunctorChange` [C] | `kerInflationFunctorChange := (kerInflationChangeNatTrans q H₂ H₁ h n).app A` | same statement; `abbrev` of the component of `kerInflationChangeNatTrans := kerFunctorChange (infNatTrans H₁ n) (infNatTrans H₂ n) (Res q) infSourceChangeNatTrans (resNatTrans k q n) infNatTrans_change`; defeq to the old `kernel.map` | Functor first: the map is now the component of a natural transformation, so its coefficient naturality is the `naturality` field. The `abbrev` keeps name and type; the body is defeq to the old one. The leg is the generic kernel base change of Mathlib's `infNatTrans`/`resNatTrans`. | re-based |
| `kerInflationFunctorChange_comp_ι` [C] | `kerInflationFunctorChange_comp_ι` (+ hand-stated `_assoc`) | same statement; flagged `simp [kerInflationFunctorChange, kernel.map]` → `kerFunctorChange_app_ι _ _ _ _ _ _ A`; `@[reassoc]` → hand-stated `_assoc` (defeq to the old generated one) | The generic ι-lemma `kerFunctorChange_app_ι` is proved once on generic objects, where no seam arises. `_assoc` is by hand because flag-free `@[reassoc]` generates a left-associated statement here (TechDebt §8). | rewritten |
| `kerInflationFunctorChange_change_id` [C] | `kerInflationFunctorChange_change_id` | kept verbatim | Unchanged (pointwise identity law). | identical |
| `kerInflationFunctorChange_change_comp` [C] | `kerInflationFunctorChange_change_comp` | same statement; old `have hmap` (`rw [← map_comp]`) + `cancel_mono` + flagged `rw` chain → one term chain: `cancel_mono kernel.ι`, `_comp_ι` ×3, `Category.assoc`, `groupCohomology.map_comp`/`map_congr` | The flag let `rw`/`simp` match across an object spelled two ways (functor object vs kernel/cokernel), which are defeq only by unfolding semireducible definitions; term-mode `Eq.trans`/`congrArg` checks that defeq at default transparency, so no flag. | rewritten |
| `kerInflationFunctorChange_naturality` [C] | `kerInflationFunctorChange_naturality` = `(kerInflationChangeNatTrans q H₂ H₁ h n).naturality ψ` | same statement (`@[reassoc]` kept, `_assoc` identical); flagged 18-line `cancel_mono` + `rw`/`simp` proof → the NatTrans `naturality` field | Naturality is carried by the natural transformation (proved once in `kerFunctorChange`). | rewritten |
| `indChange` [C] | `indChange` (unchanged def) + new `indChangeNatTrans` with `app A := indChange q A` | kept verbatim: same body, same two universe parameters; packaged as the component of the new `indChangeNatTrans` on `Rep.{u}` (where `indFunctor` lives) | Unchanged. Kept as a plain universe-general `def` (not an `abbrev` of the NatTrans component, which would pin the carrier universe to `u`: review fix). The NatTrans is new because `shiftUpChangeNatTrans` is the cokernel base change along it. | identical |
| `indChange_hom_apply` | `indChange_hom_apply` | kept verbatim (`@[simp]`, `rfl`), universe-general | Unchanged. | identical |
| `shiftUpHom_indChange` [C] | `shiftUpHom_indChange` | kept verbatim; it is now also the unit-compatibility argument `hθ` of `cokerFunctorChange` | Unchanged. | identical |
| `shiftUpChange` [C] | `shiftUpChange := (shiftUpChangeNatTrans q).app A` | same statement; `abbrev` of the component of `shiftUpChangeNatTrans := cokerFunctorChange (Res q) shiftUpι shiftUpι (indChangeNatTrans q) (shiftUpHom_indChange q)`; defeq to the old `PreservesCokernel.iso ≫ cokernel.map` | Functor first: the map is now the component of a natural transformation, so its coefficient naturality is the `naturality` field. The `abbrev` keeps name and type; the body is defeq to the old one. The change of `shiftUp` is the generic cokernel base change (DSF). | re-based |
| `cokernelπ_shiftUpChange` [C] | `cokernelπ_shiftUpChange` (+ hand-stated `_assoc`) | same statement; flagged `rw [shiftUpChange]; erw [PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc]` → one term `map_cokernelπ_cokerFunctorChange_app …`; `@[reassoc]` → hand-stated `_assoc` | The generic π-lemma (DSF) is proved once by `simp` on generic objects, so neither the flag nor the `erw` is needed. `_assoc` by hand as for row 8. | rewritten |
| `indChange_id` | `indChange_id` | kept verbatim, universe-general | Unchanged. | identical |
| `indChange_comp` | `indChange_comp` | kept verbatim, universe-general | Unchanged. | identical |
| `shiftUpChange_id` | `shiftUpChange_id` | same statement; the `Epi` instance now comes from the DSF lemma `epi_map_cokernel_π` instead of `(Res 𝟙).map_epi _`; the `cancel_epi` + `rw [cokernelπ_shiftUpChange, indChange_id]` core is unchanged | Uses the generic lemma added in DSF; no debt was involved. | edited |
| `shiftUpChange_comp` | `shiftUpChange_comp` | same statement; old `cancel_epi` + `rw` + a `change` (to see `Res (q₂∘q₁)` as `Res q₁ ∘ Res q₂`) + flagged `rw` chain → `cancel_epi` + term chain (π-lemma ×3, `indChange_comp`, `Functor.map_comp`) | The flag let `rw`/`simp` match across an object spelled two ways (functor object vs kernel/cokernel), which are defeq only by unfolding semireducible definitions; term-mode `Eq.trans`/`congrArg` checks that defeq at default transparency, so no flag. The `change` is not needed either: unification sees the defeq objects. | rewritten |
| `indChange_naturality` | `indChange_naturality` (now also the `naturality` field of `indChangeNatTrans`) | kept verbatim, universe-general; moved before `indChangeNatTrans`, which uses it | Unchanged. | identical |
| `shiftUpChange_naturality` [C] | `shiftUpChange_naturality` = `(shiftUpChangeNatTrans q).naturality φ` | same statement; flagged 59-line `cancel_epi` + calc → the NatTrans `naturality` field | Naturality is carried by the natural transformation (proved once, generically, in `cokerFunctorChange`). | rewritten |
| `kerInflationShiftFunctorChange` [C] | `kerInflationShiftFunctorChange := (kerInflationShiftChangeNatTrans q H₂ H₁ h m).app A` | same statement; `abbrev` of the component of `shiftUpFunctor ◁ kerInflationChangeNatTrans (m+1) ≫ shiftUpChangeNatTrans ▷ kerInflationFunctor H₂ (m+1)`; defeq to the old two-step composite; new `rfl` lemma `kerInflationShiftFunctorChange_eq` | Functor first: the map is now the component of a natural transformation, so its coefficient naturality is the `naturality` field. The `abbrev` keeps name and type; the body is defeq to the old one. `_eq` replaces `rw [kerInflationShiftFunctorChange]`, which now exposes `.app A`. | re-based |
| `kerInflationShiftFunctorChange_change_id` [C] | `kerInflationShiftFunctorChange_change_id` | same statement; old `rw [kerInflationShiftFunctorChange, …_change_id, shiftUpChange_id]` (72.6M raw) → `cancel_mono kernel.ι` + `kerInflationShiftFunctorChange_comp_ι` + `map_congr` with `invSESbChangeτ₂_id_hom` + `map_id` (6.1M) | Going through the ι-lemma avoids unfolding the composite at `Res (𝟙)`, which is what cost 72.6M. No flag was involved. | rewritten |
| `kerInflationShiftFunctorChange_change_comp` [C] | `kerInflationShiftFunctorChange_change_comp` | same statement; flagged `simp only [kerInflationShiftFunctorChange]` + `rw` chain (via the `kerInflationFunctorChange`/`shiftUpChange` laws and naturality) → `cancel_mono` + `_comp_ι` ×3 + `map_comp` + `map_congr` with `invSESbChangeτ₂_comp_hom` | The flag let `rw`/`simp` match across an object spelled two ways (functor object vs kernel/cokernel), which are defeq only by unfolding semireducible definitions; term-mode `Eq.trans`/`congrArg` checks that defeq at default transparency, so no flag. The proof no longer unfolds the `abbrev`. | rewritten |
| `invSESbChangeτ₂` | `invSESbChangeτ₂ := (invSESbChangeτ₂NatTrans q H₂ H₁ h).app A` | same statement; `abbrev` of the component of `shiftUpFunctor ◁ quotInvariantsChangeNatTrans ≫ shiftUpChangeNatTrans ▷ (·)^{H₂}`; defeq to the old composite | Functor first: the map is now the component of a natural transformation, so its coefficient naturality is the `naturality` field. The `abbrev` keeps name and type; the body is defeq to the old one. | re-based |
| `invSESbChangeτ₂_eq` | `invSESbChangeτ₂_eq` | kept verbatim (`rfl`) | Unchanged. | identical |
| `quotInvariantsChange_naturality` [C] | `quotInvariantsChange_naturality` = `(quotInvariantsChangeNatTrans q H₂ H₁ h).naturality ψ` | same statement; the old proof (`Rep.hom_ext; ext x; rfl`) is now the NatTrans `naturality` field, and the lemma projects it | Naturality is carried by the natural transformation. No flag was involved. | rewritten |
| `shiftUpInvariantsShortComplex_g` | `shiftUpInvariantsShortComplex_g` | kept verbatim (`rfl`) | Unchanged. | identical |
| `invSESbChangeτ₁Arrow` | `invSESbChangeτ₁Arrow` | same statement and legs; flagged tactic square (`rw` chain ending in `rfl` across `shiftUp A = cokernel …`) → term from `Functor.map_comp`, `cokernelπ_shiftUpChange` and `quotInvariantsChangeNatTrans.naturality_assoc` | The flag let `rw`/`simp` match across an object spelled two ways (functor object vs kernel/cokernel), which are defeq only by unfolding semireducible definitions; term-mode `Eq.trans`/`congrArg` checks that defeq at default transparency, so no flag. | rewritten |
| `invSESb_f` | `invSESb_f` | kept verbatim (`rfl`); the misplaced `invSESbChangeτ₁` docstring that sat on it moved to `invSESbChangeτ₁` | Unchanged. | identical |
| `invSESbChangeτ₁ImageMap` | `invSESbChangeτ₁ImageMap` | kept verbatim | Unchanged. | identical |
| `invSESbChangeτ₁ImageMap_ι` | `invSESbChangeτ₁ImageMap_ι` | kept verbatim | Unchanged. | identical |
| `invSESbChangeτ₁` | `invSESbChangeτ₁` (component of new `invSESbChangeτ₁NatTrans`) | kept verbatim (gains its docstring); `invSESbChangeτ₁NatTrans` has `app := invSESbChangeτ₁` and a new morphism-level naturality proof | Unchanged. The NatTrans is new: it feeds the LEFT-leg and middle-leg kernel base changes and SES (a). | identical |
| `invSESbChangeτ₁_comp_f` | `invSESbChangeτ₁_comp_f` (+ NatTrans form `invSESbChange_comm₁₂_natTrans`) | same statement (`@[reassoc]` kept, `_assoc` identical); flagged `change` + `rw` → term chain (`invSESbChangeτ₁ImageMap_ι`, `PreservesImage.inv_comp_image_ι_map`); blueprint tag moved from above the old `set_option` to between docstring and declaration | The flag let `rw`/`simp` match across an object spelled two ways (functor object vs kernel/cokernel), which are defeq only by unfolding semireducible definitions; term-mode `Eq.trans`/`congrArg` checks that defeq at default transparency, so no flag. | rewritten |
| `qSubgroupRestrict` [C] | `qSubgroupRestrict` | kept verbatim | Unchanged. | identical |
| `qSubgroupRestrict_coe` | `qSubgroupRestrict_coe` | kept verbatim | Unchanged. | identical |
| `conjH1ChangeCoeff` [C] | `conjH1ChangeCoeff` | kept verbatim | Unchanged. | identical |
| `conjH1Change` [C] | `conjH1Change` | kept verbatim | Unchanged. | identical |
| `conjEndo_conjH1Change` | `conjEndo_conjH1Change` | same statement (`@[reassoc]` kept, `_assoc` identical); comments dropped, `simp []` → `simp`, trailing comma in a `simp only` list removed | Cosmetic only. | cosmetic |
| `invSESbChangeτ₃` [C] | `invSESbChangeτ₃` (component of new `invSESbChangeτ₃NatTrans`) | kept verbatim (only comment lines removed); `invSESbChangeτ₃NatTrans` has `app := invSESbChangeτ₃` and a new naturality proof via `map_id_comp'`/`map_comp_id` | Unchanged. The NatTrans is new: it is the third leg of `invSESbChangeNatTrans` and feeds `kerInfShiftLeftEpiNatTrans_change`. | identical |
| `shiftUpChangeResH0Coeff` | `shiftUpChangeResH0Coeff` | kept verbatim | Unchanged. | identical |
| `invSESbChangeH0` | `invSESbChangeH0` | kept verbatim | Unchanged. | identical |
| `invSESbChangeτ₂_comp_resH0NatIso_inv` | `invSESbChangeτ₂_comp_resH0NatIso_inv` (+ hand-stated `_assoc`) | same statement; the vector-level `hfib` is kept; the flagged `simp only [resH0NatIso, …]` + `rw` tail after it → two `rfl` identifications of `resH0NatIso.inv.app` with `H0Iso.inv`, then `Iso.comp_inv_eq`/`Iso.eq_inv_comp` + `cancel_mono` + `map_H0Iso_hom_f` as a term chain; `@[reassoc]` → hand-stated `_assoc` | The flag let `rw`/`simp` match across an object spelled two ways (functor object vs kernel/cokernel), which are defeq only by unfolding semireducible definitions; term-mode `Eq.trans`/`congrArg` checks that defeq at default transparency, so no flag. `_assoc` by hand as for row 8. | edited |
| `invSESbChangeH0_comp_δ` | `invSESbChangeH0_comp_δ` | same statement; same `map_comm_δ` call, but its two square obligations (a `Rep.hom_ext` proof and a flagged `forget₂`/`rw` proof) → the `comm₁₂`/`comm₂₃` fields of `(Res H₂.subtype).mapShortComplex.map ((shiftUpSCChangeNatTrans q).app A)` | The two squares are already fields of the short-complex change morphism `shiftUpSCChangeNatTrans`, so nothing is re-proved and no flag is needed. | edited |
| `invSESbChangeτ₂_comp_g` | `invSESbChangeτ₂_comp_g` | same statement (`@[reassoc]` kept, `_assoc` identical); first part unchanged; the final paste (`set` M₂/D₂/M₁/D₁/F₂ + two `have`s + term) → the same term with `_` in place of the `set` names | Simplification only; no debt was involved. | edited |
| `invSESbChange` [C] | `invSESbChange` (component of new `invSESbChangeNatTrans`) | kept verbatim; packaged as `invSESbChangeNatTrans : invSESbFunctor H₁ ⋙ (Res q̄).mapShortComplex ⟶ Res q ⋙ invSESbFunctor H₂` (new functor `invSESbFunctor`) | Unchanged. The NatTrans assembles the three leg NatTrans into one change of SES (b). | identical |
| `invSESbChange_τ₁` | `invSESbChange_τ₁` | kept verbatim (`rfl`) | Unchanged. | identical |
| `invSESbChange_τ₂` | `invSESbChange_τ₂` | kept verbatim (`rfl`) | Unchanged. | identical |
| `invSESbChange_τ₃` | `invSESbChange_τ₃` | kept verbatim (`rfl`) | Unchanged. | identical |
| `invSESbChangeτ₂_id_hom` | `invSESbChangeτ₂_id_hom` | same statement; 15-line proof under `maxHeartbeats 1600000` → one term `LinearMap.ext fun x => Subtype.ext (congrArg (fun f => f.hom x.1) (shiftUpChange_id A))` | §C13: a vector-level argument from `shiftUpChange_id` that never equates objects spelled differently. The budget flag was already surplus at 8448898 (9.8k). | rewritten |
| `invSESbChangeτ₁_id_hom` | `invSESbChangeτ₁_id_hom` | kept; proof unchanged (only comment lines removed) | Unchanged. | identical |
| `invSESbChangeτ₂_comp_hom` | `invSESbChangeτ₂_comp_hom` | kept; proof unchanged (only comment lines removed) | Unchanged. | identical |
| `invSESbChangeτ₁_comp_hom` | `invSESbChangeτ₁_comp_hom` | kept; proof unchanged (only comment lines removed) | Unchanged. | identical |
| `invSESbChangeτ₂_naturality` | `invSESbChangeτ₂_naturality` = `(invSESbChangeτ₂NatTrans q H₂ H₁ h).naturality φ` | same statement; flagged `rw` chain → the NatTrans `naturality` field | Naturality is carried by the natural transformation (a composite of whiskered NatTrans). | rewritten |
| `invSESbChangeτ₁_naturality` [C] | `invSESbChangeτ₁_naturality` = `congrArg (·.hom.toLinearMap) ((invSESbChangeτ₁NatTrans q H₂ H₁ h).naturality φ)` | same (linear-map) statement; flagged 34-line proof → one-line corollary of the NatTrans `naturality` field (the morphism-level statement) | The morphism-level naturality is proved once in `invSESbChangeτ₁NatTrans`; the old linear-map form follows by `congrArg`. | rewritten |
| `map_comp_id` | `map_comp_id` | kept verbatim, moved to the generic `CohomologyChange` section | Unchanged; moved because `groupCohomologyChangeNatTrans` uses it. | identical |
| `map_id_comp'` | `map_id_comp'` | kept verbatim, moved to the generic `CohomologyChange` section | Unchanged; moved because `groupCohomologyChangeNatTrans` uses it. | identical |
| `kerInfShiftPcat_change_square` | `kerInfShiftPcat_change_square` (+ NatTrans form `kerInfShiftPcatNatTrans_change`) | same statement; old term (`map_comp_id`/`map_id_comp'` + `comm₁₂`) → `(NatTrans.congr_app (kerInfShiftPcatNatTrans_change …) A).symm`; the NatTrans square is `groupCohomologyChangeNatTrans_comm` applied to `invSESbChange_comm₁₂_natTrans` | The NatTrans square is what `kerInfShiftKerPcatChangeNatTrans` is the kernel base change of; the pointwise square is its component. No flag was involved. | rewritten |
| `kerInfShiftKerPcatFunctorChange` [C] | `kerInfShiftKerPcatFunctorChange := (kerInfShiftKerPcatChangeNatTrans q H₂ H₁ h m).app A` | same statement; `abbrev` of the component of `kerFunctorChange` of `kerInfShiftPcatNatTrans_change`; defeq to the old `kernel.map` | Functor first: the map is now the component of a natural transformation, so its coefficient naturality is the `naturality` field. The `abbrev` keeps name and type; the body is defeq to the old one. | re-based |
| `kerInfShiftKerPcatFunctorChange_comp_ι` [C] | `kerInfShiftKerPcatFunctorChange_comp_ι` (+ hand-stated `_assoc`) | same statement; flagged `rw [kerInfShiftKerPcatFunctorChange]; exact kernel.lift_ι _ _ _` → `kerFunctorChange_app_ι`; `@[reassoc]` → hand-stated `_assoc` with the explicit arguments `q H₂ H₁ h A m`, so `ContinuousInfResRecSES.lean:284` still works | As row 8. | rewritten |
| `kerInfShiftLeftEpi_change_square` [C] | `kerInfShiftLeftEpi_change_square` (+ NatTrans form `kerInfShiftLeftEpiNatTrans_change`) | same statement; `cancel_mono` and the final `map_comm_δ` step unchanged; the flagged `rw` chain between them → a term chain (`Category.assoc`, `kerInfShiftLeftEpi_comp_ι` ×2, `kerInfShiftKerPcatFunctorChange_comp_ι`) | The flag let `rw`/`simp` match across an object spelled two ways (functor object vs kernel/cokernel), which are defeq only by unfolding semireducible definitions; term-mode `Eq.trans`/`congrArg` checks that defeq at default transparency, so no flag. | edited |
| `kerInfShiftKerPcatFunctorChange_change_id` [C] | `kerInfShiftKerPcatFunctorChange_change_id` | same statement; old 21-line `hmap`/`hid` + term calc → `cancel_mono` + `_comp_ι` + `map_congr` with `invSESbChangeτ₁_id_hom` + `map_id` | Same shape as the other identity laws via the ι-lemma; shorter. No flag was involved. | rewritten |
| `kerInfShiftKerPcatFunctorChange_change_comp` [C] | `kerInfShiftKerPcatFunctorChange_change_comp` | same statement; flagged `hmap` + term calc → `cancel_mono` + `_comp_ι` ×3 + `map_comp` + `map_congr` with `invSESbChangeτ₁_comp_hom` | The flag let `rw`/`simp` match across an object spelled two ways (functor object vs kernel/cokernel), which are defeq only by unfolding semireducible definitions; term-mode `Eq.trans`/`congrArg` checks that defeq at default transparency, so no flag. | rewritten |
| `inf_shiftUp_change_square_paste` | `inf_shiftUp_change_square_paste` | kept verbatim (private) | Unchanged. | identical |
| `inf_shiftUp_change_square` | `inf_shiftUp_change_square` | kept; proof unchanged (only comment lines removed) | Unchanged. | identical |
| `kerInfShiftKerComp_change_square` | `kerInfShiftKerComp_change_square` (+ NatTrans form `kerInfShiftCompNatTrans_change`) | kept; proof unchanged (only comment lines removed); the new `kerInfShiftCompNatTrans_change` is `ext A` of it | Unchanged. The NatTrans form is new because `kerInfShiftKerCompChangeNatTrans` is the kernel base change of it. | identical |
| `kerInfShiftKerCompFunctorChange` | `kerInfShiftKerCompFunctorChange := (kerInfShiftKerCompChangeNatTrans q H₂ H₁ h m).app A` | same statement; `abbrev` of the component of `kerFunctorChange` of `kerInfShiftCompNatTrans_change`; defeq to the old `kernel.map` | Functor first: the map is now the component of a natural transformation, so its coefficient naturality is the `naturality` field. The `abbrev` keeps name and type; the body is defeq to the old one. | re-based |
| `kerInfShiftKerCompFunctorChange_comp_ι` | `kerInfShiftKerCompFunctorChange_comp_ι` | same statement (`@[reassoc]` kept, `_assoc` identical); `rw [kerInfShiftKerCompFunctorChange]; exact kernel.lift_ι _ _ _` → `kerFunctorChange_app_ι` | The generic ι-lemma replaces unfolding the `abbrev`. No flag was involved. | rewritten |
| `kerInfShiftKerCompMono_change_square` | `kerInfShiftKerCompMono_change_square` | same statement; flagged 45-line proof with 3 `erw` → two `have`s (`kernel.lift_ι` and the two ι-lemmas) and `cancel_mono`, all term mode | The `erw`s bridged the `HasKernel` instance on the composite kernel `Pcat ≫ Q` for `rw`; the term-mode `Eq.trans`/`congrArg` chain unifies it at default transparency, so neither `erw` nor the flag is needed. | rewritten |
| `invSESαδ_change_square` | `invSESαδ_change_square` (+ hand-stated `_assoc`) | same statement; `refine map_comm_δ …` with two flagged square obligations (52 lines) → one `map_comm_δ` term fed with the fields of the new SES-(a) change morphism `invSESaChange` (component of `invSESaChangeNatTrans`); `@[reassoc]` → hand-stated `_assoc` | The two squares are proved once as fields of `invSESaChange`, from the NatTrans naturalities; `_assoc` by hand as for row 8. | rewritten |
| `kerInflationShiftIso_change_square` | `kerInflationShiftIso_change_square` | kept; proof unchanged (only comment lines removed) | Unchanged. | identical |
| `kerInflationRecMiddleIso_inv_app` | `kerInflationRecMiddleIso_inv_app` (+ sibling `kerInflationRecMiddleIso_hom_app`) | same statement; flagged `simp [kerInflationRecMiddleIso, kerInflationShiftNatIso, NatIso.ofComponents_inv_app]` → `Category.id_comp _` | The component is definitionally `𝟙 ≫ (kerInflationShiftIso A H m).inv`, so one term suffices and no unfolding by `simp` is needed. | rewritten |
| `kerInflationRecMiddleIso_change_square` | `kerInflationRecMiddleIso_change_square` | same statement; flagged `rw` chain (via `kerInflationRecMiddleIso_inv_app` and `kerInflationShiftIso_change_square`) → iso-algebra term (`Iso.comp_inv_eq`, `Iso.inv_hom_id_assoc`) from the `.hom` square `kerInflationRecMiddleIso_hom_change_square` | The flag let `rw`/`simp` match across an object spelled two ways (functor object vs kernel/cokernel), which are defeq only by unfolding semireducible definitions; term-mode `Eq.trans`/`congrArg` checks that defeq at default transparency, so no flag. The dependency between the `.inv` and `.hom` squares is reversed (row 76). | rewritten |
| `kerInflationRecMono_change_square` [C] | `kerInflationRecMono_change_square` (NatTrans form: `(kerInflationRecShortComplexFunctorChange q H₂ H₁ h m).comm₁₂`) | same statement; flagged `simp only` + `rw` → term chain from the Mono square and the middle-iso square | The flag let `rw`/`simp` match across an object spelled two ways (functor object vs kernel/cokernel), which are defeq only by unfolding semireducible definitions; term-mode `Eq.trans`/`congrArg` checks that defeq at default transparency, so no flag. | rewritten |
| `kerInflationRecMiddleIso_hom_change_square` | `kerInflationRecMiddleIso_hom_change_square` | same statement; flagged `cancel_mono` + `rw` derivation from the `.inv` square → term chain from `kerInflationRecMiddleIso_hom_app` and `kerInflationShiftIso_change_square` | The flag let `rw`/`simp` match across an object spelled two ways (functor object vs kernel/cokernel), which are defeq only by unfolding semireducible definitions; term-mode `Eq.trans`/`congrArg` checks that defeq at default transparency, so no flag. | rewritten |
| `kerInflationShiftFunctorChange_comp_ι` | `kerInflationShiftFunctorChange_comp_ι` (+ hand-stated `_assoc`) | same statement; flagged `hdef` + `rw` + `congr 1` → term chain (`kerInflationFunctor_map_comp_ι`, `kerInflationFunctorChange_comp_ι`, `map_comp_id`); `@[reassoc]` → hand-stated `_assoc` | The flag let `rw`/`simp` match across an object spelled two ways (functor object vs kernel/cokernel), which are defeq only by unfolding semireducible definitions; term-mode `Eq.trans`/`congrArg` checks that defeq at default transparency, so no flag. `_assoc` by hand as for row 8. | rewritten |
| `kerInfShiftKerCompπ_change_square` | `kerInfShiftKerCompπ_change_square` | same statement; flagged 36-line proof → two `have`s (`kernel.lift_ι`, the ι-lemmas, the Pcat square) and `cancel_mono`, all term mode | The flag let `rw`/`simp` match across an object spelled two ways (functor object vs kernel/cokernel), which are defeq only by unfolding semireducible definitions; term-mode `Eq.trans`/`congrArg` checks that defeq at default transparency, so no flag. | rewritten |
| `kerInflationRecπ_change_square` [C] | `kerInflationRecπ_change_square` (NatTrans form: `(kerInflationRecShortComplexFunctorChange q H₂ H₁ h m).comm₂₃`) | same statement; flagged `simp only` + `rw` → term chain from the middle-iso `.hom` square and the π square | The flag let `rw`/`simp` match across an object spelled two ways (functor object vs kernel/cokernel), which are defeq only by unfolding semireducible definitions; term-mode `Eq.trans`/`congrArg` checks that defeq at default transparency, so no flag. | rewritten |
| `kerInflationRecShortComplexChange` [C] | `kerInflationRecShortComplexChange := ((evaluation _ _).obj A).mapShortComplex.map (kerInflationRecShortComplexFunctorChange q H₂ H₁ h m)` | same name and type; old structure literal (three legs + two squares) → evaluation at `A` of the new end product; legs `rfl` (new `@[simp]` lemmas `_τ₁/_τ₂/_τ₃`) | It is the evaluation of the end product, a morphism of short complexes of functors whose legs are the three kernel NatTrans. | re-based |

Proofs: 38 identical, 1 cosmetic, 5 edited, 8 re-based, 28 rewritten.

### C15. Groundwork for §C14: Mathlib duplicates removed, the spare universe fixed, 11 flags freed (2026-09-25)

Follow-up to the §C13 investigation and the dimension-shift comparison with kbuzzard/ClassFieldTheory,
on Edison's go ("remove all mathlib duplications … make it implicit_reducible … now go!"). Policy for
renames (Edison, same day): API compatibility with `/home/edison/cft` is soft — fine as long as every
piece of mathematical content survives and every change is documented old → new → why. The tables
below are that documentation.

**1. Mathlib duplicates removed.** Mathlib #41072 (in both our pins) gave `Rep.resFunctor` its
`PreservesLimits`/`PreservesColimits` instances and the iff `Rep.shortExact_res`; ours predated it and
had become shadowing duplicates.

| removed (file) | replacement | why |
|---|---|---|
| instance `preservesFiniteLimits_resFunctor` (DimensionShift) | Mathlib `Rep.instPreservesLimitsResFunctor` (finite limits via `PreservesLimits.preservesFiniteLimits`) | duplicate; Mathlib's is more general (Ring/Monoid, all universes, all small limits); ours shadowed it in instance search |
| instance `preservesFiniteColimits_resFunctor` (DimensionShift) | Mathlib `Rep.instPreservesColimitsResFunctor` | same |
| lemma `resFunctor_map_shortExact f hS` (DimensionShift) | `(Rep.shortExact_res f).2 hS` | same statement; Mathlib's is an iff |
| lemma `shortExact_map_resFunctor hX H` (ChangeCompat) | `(Rep.shortExact_res H.subtype).2 hX` | Mathlib's lemma specialised to `H.subtype` (13 uses rewritten) |
| lemma `restrictedShortComplex_shortExact hS H` (TateChangeOfGroup) | `(Rep.shortExact_res H.subtype).2 hS` | same (18 uses rewritten); the abbrev `restrictedShortComplex` is ours, not a duplicate, and stays |
| local `have`/`haveI` instances from `indResAdjunction`/`resCoindAdjunction` (DimensionShift `tateShiftUpStepIso`, ChangeCompat, CorestrictionResolution) | none | dead: synthesis already picked the global duplicates, now Mathlib's |
| local coinduction instances from `resCoindAdjunction`/`coindResAdjunction` (Shapiro ×2, CompleteResolutionTateBridgeCoind) | Mathlib's adjunction-derived `IsLeftAdjoint`/`IsRightAdjoint` instances | redundant local instances (not Mathlib duplicates as such) |
| three `PreservesEpimorphisms (resFunctor …)` haves (InflationRestrictionGroupChange) | Mathlib instances | same |

Statement text changed where the proof argument of a `δ` was one of the removed lemmas (e.g. `cor_δ`,
`res_comm_δ`, `conj_comm_δ`): the `δ` is the same by proof irrelevance (`ShortExact` is a `Prop`).

**2. The spare universe, fixed at the root.** DimensionShift.lean sections Up, Down and ShortExact
(`shiftUpHom`, `shiftUp`, `shiftUpIter`, `normHom`, `shiftDown`, `shiftDownIter`, the short complexes,
`shiftUpMap`, …) now read `{k : Type*} {G : Type u} (A : Rep.{u} k G)` instead of `{k G : Type*}
(A : Rep k G)`. Before: `shiftUp.{u_1,u_2,u_3} : Rep.{max u_2 u_3} k G → …`, a spare carrier universe
inherited from `ind A = Map(G, A)`; every use at `A : Rep.{u}` left `max u ?v =?= u` postponed, which
switches off the defeq cache (§8, §C13). After: `shiftUp.{u, u_k}` with the carrier in `G`'s universe.
Consequence: 196 universe pins deleted — `shiftUp.{u, u}` 134 (InflationRestriction 95,
InflationRestrictionGroupChange 39), `shiftUpInvariantsShortComplex.{u, u}` 42,
`shiftUpShortComplex.{u, u}` 14, `shiftUpShortComplex_res_shortExact.{u, u}` 3, `shiftDownIter.{u, u, u}` 3.
What changed mathematically: nothing that anything used — the shifts now require the module's carrier
to live in the group's universe (every call site already did; that is what the pins enforced).
`k` stays universe-independent (copying kbuzzard's `{R G : Type u}` literally would have broken every
`{k G : Type*}` consumer).

**3. Flags freed by the universe fix.** The repo sweep tool (restricted copy, separate worktree, 11
files, 102 flags), plus single-flag re-tests where the tool's phase A misattributes an error to every
flag on the same declaration, plus heartbeat bisection:

  | flag (line at 8448898) | declaration | minimal budget now |
  |---|---|---:|
  | ChangeCompat:706 `maxHeartbeats 300000` | `conj_shiftUpIter_δ_naturality` | 18,000 |
  | ChangeCompat:1152 `maxHeartbeats 300000` | `corRes_shiftUp_δ_naturality` | 3,000 |
  | ChangeCompat:1287 `maxHeartbeats 300000` | `resCor_shiftUp_δ_naturality` | 2,000 |
  | CorestrictionResolution:1041 `maxHeartbeats 600000` | `standardNorm_δ_fp_naturality` | 23,000 |
  | CorestrictionResolution:1199 `maxHeartbeats 400000` | `standardNormCohomologyMap_comm_δ` | 5,000 |
  | Shapiro:1325 `maxHeartbeats 400000` | `sh_zero` | 77,000 |
  | Shapiro:1132 `synthInstance.maxHeartbeats 400000` | `tateCor_tateSh_eq_succ_of` | passes at 500 (default 20,000) |
  | Shapiro:820, 1077, 1574 `respectTransparency` | `shCounit_δ`, `corTateSh_comp_tateδ`, `corSh_comm_δ` | — |
  | TateResCorBridge:961 `respectTransparency` | `tateResCor_comp_tateδ` | — |

  Removed together with the site comments that only justified them (two claimed timeouts at 200000
  and 400000 that no longer hold). Still over the default, kept: InflationRestriction:984
  `transgression` (needs 292,000), Shapiro:1131 `tateCor_tateSh_eq_succ_of` (233,000),
  Shapiro:1183 `tateCor_tateSh_eq_pred_aux` (215,000). The other 91 flags in scope are
  load-bearing. **Tool defect found on the way:** the sweep's phase A attributes an error to every
  removed flag that covers the same declaration, so a heartbeat flag sharing a declaration with a
  load-bearing transparency flag is rejected without ever being tried alone. Four of the eleven
  (ChangeCompat:706, CorestrictionResolution:1199, Shapiro:1325 and Shapiro:1132) were found only by
  re-testing each rejection singly with the tool's own criteria (no errors, no new warnings, no
  signature-hash change, no slowdown). Re-test rejections singly until the tool is fixed.

**4. The group-change file** is §C14.

**5. Verification.** Final cold build of everything in §C14–§C15 (`rm -rf .lake/build && lake build CFT`): 2912 jobs, 0 errors, 73 warnings — identical to the baseline (69 header-linter, 2 `<;>`, 2 deliberate `sorry`). Each step was also built on its own before the next. Signature hashes: the only drift is the documented list in §C14 (six hand-stated `_assoc` lemmas, eight re-based definitions); the engine's 250 hashes are unchanged. Dashboard after pruning the 39 resolved annotations: 490 → 451 `set_option`, 352 → 347 `erw`, 711 → 709 `change` (soft).

### C16. Dimension shifting over any ring: the ℤ-dual route removed, 18 flags freed by `implicit_reducible` (2026-09-25)

The trigger was Edison reading `DimensionShift.lean` and calling out its defEq abuse:
- "we do not need ZDual at all, everything should work over a general CommRing";
- "this is why group cohomology is not set up as a ℤ-module: the AddCommGroup/ℤ-module instance diamond";
- "most general assumptions".

All work happened in an experiment clone, `/home/edison/.cache/cft-dual`, on branch `exp/dual-tags`. It started from `31c9bba`, a byte copy of the delivered tree (§C14–§C15), and ran through 8 commits to `b43cfa8`, which was then ported into Edison's working tree uncommitted, on his go ("do b and c"). Edison's tree was not touched. Each step ran as a workflow: competing prototypes, a judge, one integrator, then 3–4 independent verifiers (build and axioms, consumer replay at `k = ℤ`, content audit, defeq audit).

Files: `DimensionShift`, `Induced`, `DualStandardComplex`, `StandardResolution`, `IhomShortExact` (all under `CFT/Foundations/`).

**Mechanism: what the flags were.** Since `backward.isDefEq.respectTransparency` became the default, implicit arguments, instance arguments and the types of metavariable assignments are checked at `.implicit` transparency. That level unfolds `@[reducible]`, `@[instance_reducible]` and `@[implicit_reducible]`, but not a plain `def`. The flag set to `false` raises those checks to `.default`.

So each flag marks a plain `def` that sits between two spellings of one object. In this file:
- `x σ` with `x : ind A`;
- `shiftDown A` vs `kernel (normHom A)`;
- the k-linear dual, in four spellings: `ZDual M`, `(kLinearDualFunctor k G).obj (op M)`, `(internalHom.flip.obj V).obj (op M)` and `(Rep.ihom M).obj V`.

`id (α := …)`, `show T from e`, `change` and `erw` are the visible forms of the same seams. The fix is to make the seam visible at implicit transparency by tagging the definition. Method and trade-offs: Part II §8.

**Step by step**

| commit | step | what it did |
|---|---|---|
| `3296a63` | tags | Global `@[implicit_reducible]` on `ind`, `indFunctor` (Induced), `Rep.kLinearDualFunctor` (DualStandardComplex), `shiftUp`, `shiftDown`. Local on Mathlib's `CategoryTheory.ihom`, `MonoidalClosed.internalHom`, `Rep.ihom` (an imported definition can only be tagged `local`). Found by stripping every flag, compiling once, grouping errors by declaration, and testing candidate tags leave-one-out (≈35 s per compile, variants in parallel). All 17 `respectTransparency` flags of the file went; the `maxRecDepth` stayed. Two proofs needed small fixes. One proof had worked by accident: `shiftDownBaseIhomIso_kernelι_compat` broke until `shiftDown` was tagged too. |
| `d8389aa` | dual clause over any `k` and any `V` | Two prototypes, then a judge picked A and grafted B's `preShortComplex (X : ShortComplex) V`. Exactness comes from `IhomShortExact.ihomShortComplex_shortExact`, because both shift sequences are `k`-split (retraction `LinearMap.proj 1` for `shiftUp`, section `Pi.single 1` for `shiftDown`). `ihomIndLeftIso` (Induced) is used directly. The whole ZDual / `ihomIndIso` route was deleted, 1,427 lines, including the `maxRecDepth 4000` on `ihomIndIso_shiftUpHom_compat`. The local `MonoidalClosed.internalHom` tag turned out unnecessary. Per-file compile went from ≈35 s to ≈10 s. |
| `895e6b1` | ℤ content restored over any `CommRing` | The dual isomorphisms `D k[G] ≅ k[G]`, `D k ≅ k`, `D ε = N`, `D N = ε`, `D I_G ≅ J_G`, `D J_G ≅ I_G` and the `M ⊗ D I_G`, `M ⊗ D J_G` tensor-hom isos are back under `dual*` names (tables below). Freeness of `I_G` and `J_G` now comes from explicit bases instead of the PID route (Part II §16). The tensor identifications, `indTrivialIso`, `curry_hom_apply` and `pre_app_hom_apply` are at general `k`. Removed: all four `attribute [-instance] AddCommGroup.toIntModule` sections and `attribute [local instance 100000] Rep.hV2`. New global tags on `augmentationIdeal` and `normQuotient`. |
| `38d360b` | finishing pass | Assumptions weakened to what compiles: `I_G` chain `[Ring k] [Monoid G]`, `J_G` chain `[Ring k] [Group G] [Finite G]`, finite-free isos over `[Module.Projective] [Module.Finite]`, `QZMod` over `[Monoid G]`, independent universes where Mathlib allows. The last 5 `change`s and the `rfl` bridges went. `dualUnitIso` was rebuilt with `Rep.mkIso`, so its `rfl` lemma unfolds only our own definition. The unused PID import went. `@[simp]` was dropped from two lemmas that are not in simp normal form. |
| `4e60901` | upstream universes | `IhomShortExact` (whole file), `StandardResolution` (new section `IhomInto`, plus `preApp_apply` and `invariantsEquivRepHom_naturality`) and the `Rep` section of `DualStandardComplex` moved from `{k G : Type u}` to `{k : Type u} {G : Type v}`. `Induced` lost 5 unused `[Finite G]`. |
| `92663b0` | `[Ring k]` for `ind`/shift | The `ind` chain, `IsInduced`, `shiftUp`, `shiftDown` and their short complexes are now `[Ring k]`, done by splitting sections rather than by per-declaration overrides. `isZero_groupHomology_quotientToInvariants_res_ind` now needs only `[Finite (K ⧸ N)]`. |
| `81885ec` | docstrings only | Stale module docs ("faithful definitions only"). `pSMul_of_surjective`'s backwards hypothesis. `indTensorFirstIso`'s misplaced stability docstring. The false "`[Finite G]` carried for faithfulness" comments. Stale `CFT/Cup/Tate.lean` pointers. Statements and names are unchanged. |
| `b43cfa8` | docstring wording | No local filesystem paths in docstrings (the unported consumers are named as files of the original development); `normHom_hom_single`'s consumer list corrected; the `CFT/Cyclic/Periodicity.lean` pointer kept. Comments only. |

**Result** (`31c9bba` → `b43cfa8`). The counts come from `dashboard/generate.py`'s scanner. `erw` is counted per rewrite, and comments are excluded.

| | before | after |
|---|---:|---:|
| `DimensionShift` `set_option` | 18 (17 `respectTransparency`, 1 `maxRecDepth`); Edison's working tree 16 (his `shiftUp` tag had freed `cokernelπ_shiftUpMap`, one flag commented out) | 0 |
| `DimensionShift` `erw` / `change` | 12 / 31 | 0 / 0 |
| `DimensionShift` code-level `show` (comments masked with `generate.py`'s `_comment_mask`) | 38 (27 of them `show … from`) | 0 |
| `DimensionShift` `attribute [-instance] AddCommGroup.toIntModule` | 7 | 0 |
| `DimensionShift` lines / hand-written declarations | 3,268 / 139 | 2,447 / 177 |
| other four files: `set_option` / `erw` / `change` | 17 / 10 / 33 | unchanged |
| global `@[implicit_reducible]` on own definitions, in the five files | 0 (Edison's working tree: 1, `shiftUp`) | 7: `ind`, `indFunctor`, `Rep.kLinearDualFunctor`, `shiftUp`, `shiftDown`, `augmentationIdeal`, `normQuotient` |
| local `implicit_reducible` on Mathlib definitions | 0 | 2: `CategoryTheory.ihom`, `Rep.ihom` |
| dashboard (whole repo) | 451 `set_option`, 347 `erw`, 709 `change` (Edison's working tree: 449 / 347 / 709, 3 `sorry` incl. his WIP one) | 433, 335, 678; 2 `sorry` |

The five files went from 273 to 311 hand-written declarations: 28 removed, 66 added, 137 kept with a changed signature. No new `set_option`, `sorry` or `erw` anywhere.

**Verification.**
- **Builds.** Steps `3296a63`–`92663b0`: `lake build CFT` green, 2912 jobs. Warnings, keyed by file and message with line numbers stripped, identical to the baseline (73 lines: 69 header-linter, 2 `<;>`, the 2 deliberate `sorry`s). Steps `d8389aa`–`92663b0` forced a rebuild of the changed modules; at `92663b0` also of their 15 direct importers (136 artefacts deleted). `81885ec` and `b43cfa8` change comments only (a Lean-aware comment stripper gives identical code); `b43cfa8` was built green, then cold: `rm -rf .lake/build && lake build CFT` in the clone rebuilt all 164 CFT modules from scratch (2912 jobs, 3.5 min), 0 errors, 73 warnings identical to the baseline, only the 2 deliberate `sorry`s. The ported Lean sources in Edison's tree are byte-identical to `b43cfa8` (all 183 tracked files compared), so the cold build stands for them (Part I §4).
- **Axioms.** `collectAxioms` over every constant of the five modules (641 at `4e60901`, 543 in Induced + DimensionShift at `92663b0`): only `propext`, `Classical.choice`, `Quot.sound`.
- **Lint.** `#lint only unusedArguments simpNF in CFT.Foundations`: one hit, the pre-existing simpNF on `indTensorRightIso_hom_tmul`.
- **Consumers at `k = ℤ`, `V = QZMod`.** Every call shape in `/home/edison/cft` that uses a changed name was replayed in probes. Every old ℤ statement was re-derived from the new general declarations; a local `abbrev ZDual M := (Rep.ihom M).obj (Rep.trivial ℤ G ℤ)` shim makes the old texts parse verbatim, and they close by the bare new terms. The only exceptions are the ℤ-diamond cases in the remaining items.
- **Tables.** The tables below come from a signature dump, not from memory. Both versions of the five files were compiled: the old ones into an olean overlay over the clone's build (`lean --root=<scratch>` with the overlay first on `LEAN_PATH`). Then `PrettyPrinter.ppSignature`, level parameters and reducibility status were printed for every constant of the five modules, and the dumps diffed. Auto-generated `congr_simp` and `@[reassoc]` `_assoc` constants are left out.

**Old → new → why: removed declarations with a replacement** (22 of the 28)

| old (`31c9bba`) | new (`b43cfa8`) | how | why |
|---|---|---|---|
| `zdual_shortExact_of_forgetSplitting` | `kLinearDual_shortExact_of_forgetSplitting` | renamed; `{k G : Type u}` → `{k : Type u} {G : Type v}` | Never ℤ-specific; the `zdual` prefix named a spelling that is gone. |
| `zdualAugmentation_shortExact_generic` | `kLinearDual_augmentation_shortExact` | renamed; `{k G : Type}` → `{k G : Type u}`; now `pre_augmentation_shortExact (Rep.trivial k G k)` | Same. It is the `V = k` case of the any-`V` lemma. |
| `zdualNorm_shortExact_aux` | `kLinearDual_norm_shortExact` | renamed; ℤ → `[CommRing k] [Group G] [Finite G]` | Its only user, `zdualNorm_shortExact`, was a repackaging (`:= zdualNorm_shortExact_aux`). |
| `zdualTensorIhom_iso` | `ihomTrivialTensorFiniteFree_iso` | renamed; `{k G : Type}` → `{k : Type u} {G : Type v}`; `[Module.Free k N]` → `[Module.Projective k N]` (with `[Module.Finite k N]`) | It is the twin of the kept `tensorIhomTrivialFiniteFree_iso`. Mathlib's `dualTensorHomEquiv` needs only finitely generated projective. The "FiniteFree" in the name is kept on purpose; free callers still work through `Module.Projective.of_free`. |
| `zdualTensorIhom_iso_hom_hom_toLinearMap` | `ihomTrivialTensorFiniteFree_iso_hom_hom_toLinearMap` | as above; proof now `rfl` | As above. |
| `zdualLeftRegular_iso` (`ZDual ℤ[G] ≅ ℤ[G]`) | `dualLeftRegularIso` | restored at `[CommRing k] [Group G] [Finite G]`, `{k : Type u} {G : Type v}`, object `(Rep.ihom (Rep.leftRegular k G)).obj (Rep.trivial k G k)`; built from the new `leftRegularDualEquiv` (`[CommSemiring k] [Finite G]`, no group); equivariance by basis ext, no `show … from rfl` | ZDual route removed; content back at general `k`. |
| `zdualLeftRegular_iso_inv_hom_apply` | `dualLeftRegularIso_inv_hom_apply` + `leftRegularDualEquiv_apply` | old: `(id (inv v)) w = w.coeff.sum …`; new: `inv.hom v = leftRegularDualEquiv v` (`rfl`), with the sum formula on the equivalence | The `id (α := …)` retyping was a seam. The formula belongs to the linear equivalence, not to the `Rep` iso. |
| `zdualLeftRegular_iso_hom_apply` | `dualLeftRegularIso_hom_apply_coeff` | same statement at `k`; no flag, no `change` | This is the lemma Edison's working tree has `sorry`'d under a commented-out flag. |
| `zdualLeftRegular_iso_hom_augmentation` | `dualLeftRegularIso_hom_augmentation` | RHS `∑ g, single g 1` → `(normElementHom k G).hom 1` (the same element by definition); no `Fintype` binder; `{k G : Type u}` | `augmentationHom` and `normElementHom` are single-universe. |
| `zdualUnit_iso` | `dualUnitIso` (+ `dualUnitIso_hom_hom_apply`) | `{k : Type u} {G : Type v}`, no finiteness; built as `Rep.mkIso` of `LinearMap.ringLmapEquivSelf` | Its `rfl` lemma used to reach through `MonoidalClosed.unitIsoSelf` → `unitNatIso` → `conjugateIsoEquiv`; now it unfolds only our own definition. |
| `zdualAugmentationHom_eq_normElementHom` | `dual_augmentationHom_eq_normElementHom` (+ square form `pre_augmentationHom_comp_dualLeftRegularIso_hom`) | spelled `(MonoidalClosed.pre ε).app (Rep.trivial k G k)` instead of `(kLinearDualFunctor ℤ G).map ε.op` | One spelling of the dual. The old spelling is closed by the bare new term, through the `kLinearDualFunctor` tag. |
| `zdualNormElementHom_eq_augmentationHom` | `dual_normElementHom_eq_augmentationHom` (+ `pre_normElementHom_comp_dualUnitIso_hom`) | old spelled `(internalHom.flip.obj (trivial)).map N.op` | As above. |
| `zdualAugmentationIdeal_iso` (`ZDual I_G ≅ J_G`) | `dualAugmentationIdealIso` (+ `pre_kernelι_comp_dualAugmentationIdealIso_hom`) | general `k`; new characterising lemma | Content restored. |
| `zdualNormQuotient_iso` (`ZDual J_G ≅ I_G`) | `dualNormQuotientIso` (+ `dualNormQuotientIso_hom_comp_kernelι`) | general `k` | Content restored. |
| `tensorZDualAugmentationIdeal_iso` | `tensorDualAugmentationIdealIso` | general `k`; freeness and finiteness are instances now, no hypotheses | Content restored. |
| `tensorZDualNormQuotient_iso` | `tensorDualNormQuotientIso` | as above | Content restored. |
| `zdualAugmentation_shortExact` | `kLinearDual_augmentation_shortExact` (`V = k`) / `pre_augmentation_shortExact` (any `V`) | the old `ShortComplex.mk` statement at ℤ is closed by the bare term | Content restored, stated for any coefficient. |
| `zdualNorm_shortExact` | `kLinearDual_norm_shortExact` / `pre_norm_shortExact` | as above | As above. |
| `ihomIndIso_normHom_compat` | `ihomIndLeftIso_normHom_compat B V` | restated with Induced's `ihomIndLeftIso` in place of `ihomIndIso`; any `CommRing k`, any `V`; no flag | `ihomIndIso` is gone (next table). |
| `ihomIndIso_shiftUpHom_compat` | `ihomIndLeftIso_shiftUpHom_compat B V` | as above; its `maxRecDepth 4000` and `attribute [-instance]` went with it | As above. |
| `ihomIndIso` | `ihomIndLeftIso B V` (Induced, unchanged) | deleted. It was `ihomIndLeftIso A QZMod` rebuilt as a ten-factor composite through `indTensorIso`, `ihomCurryIso`, `tensorIhomTrivialFiniteFree_iso` and `zdualLeftRegular_iso`, and `ihomIndIso_eq_ihomIndLeftIso` proved them equal. Zero-edit shim if ever wanted: `abbrev ihomIndIso B := ihomIndLeftIso B QZMod`. | Duplicate of an existing iso, reached by the long way round. |
| `ihomIndIso_eq_ihomIndLeftIso` | the restated `shiftDownBaseIhomIso_kernelι_compat` | deleted; with the shim it is `rfl` | The dual-clause lemmas now state `ihomIndLeftIso B V` themselves, so the reconciliation step is gone. |

**Deleted by decision** (6 of the 28). Nothing replaces them, and none has a code user in any tree. Recover from `31c9bba` if needed.

| old | why |
|---|---|
| `ZDual` (`abbrev ZDual M := (Rep.ihom M).obj (Rep.trivial ℤ G ℤ)`) | A second name for one spelling of the dual (Part I §1.16). Statements spell the object out, or go through `pre`. |
| `ihomTensorIso` | `(internalHom.flip.obj Z).mapIso (β_ X Y).symm.op ≪≫ MonoidalClosed.ihomCurryIso Y X Z`, a composite of Mathlib isos. Only `ihomIndIso` used it. |
| `ihomCurryIso_hom_apply`, `ihomCurryIso_precomp_apply` | ℤ-only element lemmas for Mathlib's `ihomCurryIso`, used only in `ihomIndIso`'s proofs. `curry_hom_apply` (kept, now general) is the surviving element lemma for currying. |
| `ihomIndIso_hom_eq` | Unfolding lemma of the deleted `ihomIndIso` composite. |
| `instTorsionFreeAugmentationIdealV` | Mathlib derives `Module.IsTorsionFree k (augmentationIdeal k G).V` over any domain from the new `Free` instance (checked by `inferInstance` at `[CommRing k] [IsDomain k]`). At literal ℤ a hand-written instance problem hits the `toIntModule` diamond; pin with `letI := (augmentationIdeal ℤ G).hV2` (Part II §16). It only fed the PID freeness route. |

Only one removed name has a code user outside the file: `ihomIndIso_eq_ihomIndLeftIso` at `/home/edison/cft` `Cup/TateDualShiftBridge.lean:234` (port edits below). `zdualAugmentationHom_eq_normElementHom` appears only in comments, at `ClassFormations/CofinalLayerHomTNNonposStepC.lean:71,170`.

**Added** (66, all in DimensionShift). The new names of the restored and renamed rows above (28) are:
- `leftRegularDualEquiv` (+ `_apply`);
- `dualLeftRegularIso` (+ `_inv_hom_apply`, `_hom_apply_coeff`, `_hom_augmentation`);
- `dualUnitIso` (+ `_hom_hom_apply`);
- `dual_augmentationHom_eq_normElementHom`, `dual_normElementHom_eq_augmentationHom`, `pre_augmentationHom_comp_dualLeftRegularIso_hom`, `pre_normElementHom_comp_dualUnitIso_hom`;
- `dualAugmentationIdealIso`, `pre_kernelι_comp_dualAugmentationIdealIso_hom`, `dualNormQuotientIso`, `dualNormQuotientIso_hom_comp_kernelι`;
- `tensorDualAugmentationIdealIso`, `tensorDualNormQuotientIso`;
- `pre_augmentation_shortExact`, `pre_norm_shortExact`;
- `kLinearDual_shortExact_of_forgetSplitting`, `kLinearDual_augmentation_shortExact`, `kLinearDual_norm_shortExact`;
- `ihomTrivialTensorFiniteFree_iso` (+ `_hom_hom_toLinearMap`);
- `ihomIndLeftIso_normHom_compat`, `ihomIndLeftIso_shiftUpHom_compat` (replacing the two `ihomIndIso_*_compat`).

The genuinely new API (38):

| group | declarations | purpose |
|---|---|---|
| dual clause, any `V` | `pre_app_hom_toLinearMap`, `pre_app_hom_apply_eq_comp`, `preShortComplex` (`abbrev`), `preShortComplex_shortExact_of_retraction`, `preShortComplex_shortExact_of_section`, `preShortComplex_shiftUp_shortExact`, `preShortComplex_shiftDown_shortExact`, `ihomShiftUpIsKernel`, `cokernelπ_shiftUpBaseIhomIso_hom` | Exactness of `Hom(−, V)` on the `k`-split shift sequences, and the characterising lemmas of the base isos. `@[reassoc]` is on `cokernelπ_shiftUpBaseIhomIso_hom`, `ihomShiftDownCokernelIso_hom` and `ihomShiftUpKernelIso_hom`. |
| dual helpers | `leftRegularDualEquiv_symm_apply_coeff`, `leftRegularDualEquiv_single_apply`, `dualLeftRegularIso_hom_hom_apply` | Element-level API of the self-duality, stated over `MonoidAlgebra k G` (Part II §8, `types_congr_hom`). |
| injective coefficients | `ihom_op_map_shortExact_of_injective` | `Hom(−, V)` is exact for `[Module.Injective k V]`. `ihomQZMod_op_map_shortExact` is now its corollary. |
| augmentation API | `augmentationHom_single`, `normElementHom_apply_coeff`, `leftRegular_hom_ext` | Simp-usable element lemmas, stated over the reduced carrier (Part II §8, `types_congr_hom`). |
| explicit bases | `restrictNeOne`, `extendNeOne`, `restrictNeOne_extendNeOne`, `coeff_extendNeOne_one`, `restrictNeOne_single_one`, `extendNeOne_single`, `extendNeOne_restrictNeOne_add`, `extendNeOne_restrictNeOne`; `augmentationIdealIncl_exact`, `restrictNeOne_comp_augmentationIdealIncl_bijective`, `augmentationIdealEquiv` (+ `_apply`), `augmentationIdealBasis`, `augmentationIdealIncl_augmentationIdealBasis`; `normQuotientπ_surjective`, `normQuotientπ_exact`, `normQuotientπ_comp_extendNeOne_bijective`, `normQuotientEquiv` (+ `_apply`), `normQuotientBasis` (+ `_apply`) | Free and finite `I_G`, `J_G` over any ring, with bases `{[g] − [1]}` and `{π[g]}` for `g ≠ 1` (Part II §16). |
| the two sequences | `augmentation_shortExact`, `norm_shortExact` | `0 → I_G → k[G] → k → 0` and `0 → k → k[G] → J_G → 0` as `ShortExact` facts, `[Ring k]`. |

**Kept name, changed signature** (137). No explicit argument moved except the new `V`, and no binder was renamed, so named-argument calls keep working. No `@`-explicit or `.{…}` use of these names exists in either tree, except the pre-existing universe pins listed under port edits.

| change | declarations | why |
|---|---|---|
| `[CommRing k]` → `[Ring k]` (48) | Induced: `indRep`, `indRep_apply`, `ind` (+ tag), `ind_ρ_apply`, `indMap`, `indMap_hom_apply`, `indFunctor` (+ tag), `indFunctor_obj`, `indFunctor_map`, `indFunctor_map_exact`, `instPreservesZeroMorphismsRepIndFunctor`, `instPreservesHomologyRepIndFunctor`, `IsInduced`, `IsInduced.of_iso`, `isInduced_ind`, `isInduced_res_ind`, `indUntwist`, `coindV_bot_eq_top`, `indCoindBotEquiv`, `indCoindBotEquiv_coe_apply`, `ind_sum_apply`, `ind_rho_single`, `norm_ind_apply`, `indFunctor_additive`, `isInduced_biprod`, `indDescent`, `indDescent_ind_apply`, `ind_rho_single'`. DimensionShift: `shiftUpHom`, `shiftUp` (+ tag), `shiftUpIter`, `shiftUpIter_zero`, `shiftUpIter_succ`, `shiftUpHom_naturality`, `shiftUpMapIso`, `mono_shiftUpHom`, `shiftUpShortComplex`, `shiftUpShortComplex_shortExact`, `shiftUpMap`, `cokernelπ_shiftUpMap`, `shiftUpShortComplexHom`, `shiftUpShortComplexHom_τ₁`, `shiftUpShortComplexHom_τ₃`, `shiftUpShortComplex_res_shortExact`, `shiftDownShortComplex`, `shiftDownShortComplex_shortExact`, `normElementHom`, `normQuotient` (+ tag) | Most general assumptions. `Rep`, cokernels and kernels need only `Ring`. The boundary was found by a whole-file probe with `[CommRing k]` → `[Ring k]`. Sections were split, and each declaration left at `CommRing` fails for a named Mathlib reason (`Rep.coind`, invariants, coinvariants, `groupCohomology`, Tate cohomology, the monoidal structure, `Rep.ihom`). |
| `[CommRing k] [Group G]` → `[Ring k] [Monoid G]` (4) | `augmentationHom`, `augmentationIdeal` (+ tag), `constLinearMap`, `repHasCoproductsOfShape` | These never use inverses. `ind` itself needs `Group` (`σ⁻¹`). |
| `[CommRing k]` → `[Ring k]`, instance order becomes `[Ring k] [Finite G] [Group G]` (12) | `normLinearMap` (`[Ring k] [Finite G] [Monoid G]`), `normHom`, `normHom_hom_apply`, `normHom_hom_single`, `normHom_comp_single`, `normHom_naturality`, `shiftDown` (+ tag), `shiftDownIter`, `shiftDownIter_zero`, `shiftDownIter_succ`, `shiftDownMapIso`, `indMap_comp_normHom` (also `{k G : Type v}` → `{k : Type u_1} {G : Type u}`, moved next to `normHom_naturality`) | As above. The order is a side effect of `variable [Monoid G]` … `variable [Group G]` after `[Finite G]`. It only matters for `@shiftDown k G _ _ _ A`, which has no user (remaining items). |
| drop `[Finite G]` (5) | `isInduced_ihom_ind_right`, `isZero_tateCohomology_ind_pos`, `isZero_tateCohomology_ind_zero`, `isZero_tateCohomology_ind_negOne`; `isZero_groupHomology_quotientToInvariants_res_ind` (also `[Finite K]` → `[Finite (K ⧸ N)]`, moved after `[N.Normal]`) | Flagged by `unusedArguments`. A `[Finite K]` caller still works, via Mathlib's `Finite α → Finite (α ⧸ s)`. |
| universes `{k G : Type u}` → `{k : Type u} {G : Type v}` (31) | IhomShortExact, all 20: `ihomPrecomp`, `ihomPrecomp_hom`, `_id`, `_comp`, `_zero`, `_add`, `_sum`, `pre_zero`, `pre_add`, `preHom`, `instAdditiveOppositeRepFunctorInternalHom_cFT`, `pre_zsmul`, `ihomShortComplex`, `_X₁`, `_X₂`, `_X₃`, `_shortExact`, `_shortExact_of_injective`, `_mono_f`, `_functionExact`. StandardResolution: `ihomInto`, `instPreservesZeroMorphismsOppositeRepIhomInto`, `ihomInto_forget₂_natIso` (moved into the new section `IhomInto`), `preApp_apply`, `invariantsEquivRepHom_naturality`. DualStandardComplex (`H : Type u` → `Type v`): `Rep.kLinearDualFunctor` (+ tag), `_obj`, `_map`, `Rep.instPreservesZeroMorphismsOppositeKLinearDualFunctor`, `Rep.ofMulActionDualIso`, `_hom_hom_apply` | Only these upstream files pinned the dual lemmas to one universe; Mathlib does not. `standardCochain…` and `dualStandardComplex` stay single-universe, as forced by `Rep.standardComplex`. |
| ℤ / `G : Type` → general `k` (14) | `augmentationIdealIncl` (+ codomain `(Rep.leftRegular ℤ G).V` → `MonoidAlgebra k G`; `k` implicit, so a bare call needs `(k := ℤ)`), `augmentationIdealIncl_injective`, `instFreeAugmentationIdealV` (`[Ring k] [Monoid G]`, no `[Finite G]`), `instFiniteAugmentationIdealV` (`[Ring k] [Monoid G] [Finite G]`), `normQuotientV_free`, `normQuotientV_finite` (`[Ring k] [Group G] [Finite G]`), `indTrivialIso` (`[Ring k]`, `{k : Type u} {G : Type v}`, `k` implicit), `curry_hom_apply` (the `have this := …` retyping is gone from the statement), `pre_app_hom_apply` (`{k : Type u} {G : Type v}`), `shiftDown_tensorIso`, `shiftDownIter_tensorIso`, `shiftUpIter_tensorIso` (`{k G : Type u} [CommRing k]`), `QZMod` (`{G : Type}` → `{G : Type u}`, `[Group G]` → `[Monoid G]`; still `Rep ℤ G`), `ihomQZMod_op_map_shortExact` (`{G : Type u}`) | The ℤ-module diamond and the `ZDual` spelling were the only reasons for ℤ (Part II §16). The codomain of `augmentationIdealIncl` is spelled reduced for `simp` (Part II §8). |
| `{k : Type} {G : Type}` → `{k G : Type u}` (9) | `indTensorRepEquiv`, `indTensorIso`, `indTensorIso_inv_hom_tmul` (also loses `@[simp]`: simpNF), `indTensorIso_hom_augmentation`, `shiftUpHom_indTensorIso_compat`, `shiftUpBaseIso`, `shiftUpHom_hom_apply` (→ `{k : Type u_1} {G : Type u} [Ring k]`, moved next to `shiftUpHom`), `isSplitEpi_forget_augmentationHom` (→ `[Monoid G] [Ring k]`), `tensorLeft_preservesKernel_augmentationHom` (→ `[Monoid G] [CommRing k]`) | They were stated in `Type 0` only because the section was. The monoidal structure forces carrier universe = `k`'s. |
| new explicit coefficient `V` after `A`/`B`; `QZMod` → `V`; `internalHom.flip.obj QZMod).map f.op` → `(MonoidalClosed.pre f).app V`; `[CommRing k]`, `{k G : Type u}` (11) | `ihomShiftUpKernelIso`, `ihomShiftUpKernelIso_hom`, `ihomShiftDownIsCokernel` (now over `preShortComplex`), `ihomShiftDownCokernelIso`, `ihomShiftDownCokernelIso_hom`, `shiftUpBaseIhomIso`, `shiftDownBaseIhomIso`, `shiftDownBaseIhomIso_kernelι_compat` (RHS `ihomIndIso B` → `ihomIndLeftIso B V`), `shiftUpIter_ihom_iso`, `shiftDownIter_ihom_iso`, `shiftUpIter_ihom_iso_one_cokernel_comm` | The dual clause holds for every coefficient (`V = QZMod` is the blueprint's case), with one spelling of the dual. `shift*Iter_ihom_iso A V 1` still unfolds definitionally to `shift*MapIso (Iso.refl _) ≪≫ shift*BaseIhomIso A V`, which the unported consumers rely on. |
| other (3) | `preservesLimit_parallelPair_of_isSplitEpi` (drops `[HasBinaryBiproducts C] [HasBinaryBiproducts D]`); `tensorIhomTrivialFiniteFree_iso` (+ `_hom_hom_toLinearMap`): `{k G : Type}` → `{k : Type u} {G : Type v}`, `[Module.Free k N]` → `[Module.Projective k N]` | Unused arguments; Mathlib's `dualTensorHomEquiv` needs only f.g. projective. |

**Port-time edits for the unported development** (`/home/edison/cft`). All were checked by replay against the clone.
- **`Cup/TateDualShiftBridge.lean`.** Insert the coefficient (`QZMod`, or the file's `(Foundations.QZMod (G := G))`):
  - `:132` `shiftUpIter_ihom_iso A 1` → `A QZMod 1`;
  - `:164` `shiftUpIter_ihom_iso_one_cokernel_comm A` → `A QZMod`;
  - `:194`, `:204`, `:258` `shiftDownIter_ihom_iso A 1` → `A QZMod 1`;
  - `:225` `shiftDownBaseIhomIso A` → `A QZMod`.

  At `:233–234`, drop `Foundations.ihomIndIso_eq_ihomIndLeftIso` from the `rw`. `rw [hrefl, Foundations.shiftDownBaseIhomIso_kernelι_compat]` then closes `key`, and `kernelι_compat` needs no explicit `V` there. The docstrings at `:117`, `:174`, `:254` say `… A 1`.

  Optional: `comm₁₂` of `dualShiftBridgeIso` becomes `(ihomIndLeftIso_normHom_compat A QZMod).symm`, replacing a ~20-line `hcomm` that has a `change`. The private `ihomIndLeftIso_hom_normHom` (1 `change`, 3 `erw`) becomes `((Iso.inv_comp_eq _).mp (ihomIndLeftIso_shiftUpHom_compat A QZMod)).symm`.
- **`TateNakayama/Duality.lean`.** Insert `QZMod` at `:2867` and `:3658` (`shiftUpIter_ihom_iso A 1` / `shiftDownIter_ihom_iso A 1`), and at `:3286` and `:3386`. The `open CFT.Foundations (… shiftUpIter_ihom_iso shiftDownIter_ihom_iso)` at `:2853` is unchanged.
- **`augmentationIdealIncl`.** No user in `/home/edison/cft`. Any future ℤ call writes `augmentationIdealIncl (k := ℤ)`.
- **Unchanged and replayed:**
  - `indTrivialIso`: `TateNakayama/Theorem.lean:1016,1711,2234,2956`, `ClassFormations/RelativeTNCoinduced.lean:106`, `Cyclic/Periodicity.lean:360`; `k` is inferred.
  - `rw [indMap_comp_normHom]`: `Cup/TateBase.lean:443,494`, `TateNakayama/Duality.lean:1194`.
  - The `pre_app_hom_apply` users all have private copies.
  - `isInduced_ihom_ind_right`, `ihomShortComplex*`, `Rep.ofMulActionDualIso`, `QZMod` (≈800 uses), `shiftUpHom_hom_apply`.
- **Not from this campaign, same edit sites.** `shiftDown.{u, u, u}` at `Cup/TateExplicit.lean:5642,5643,5648,5746,5747` fails with "too many explicit universe levels" since §C15. Drop the pin or write `.{u, u}`. (The original's `Foundations/TateResCorBridge.lean` and `InflationRestrictionGroupChange.lean` pins need nothing: CFT_clean already has its own pin-free copies.)
- **Comments.** `ClassFormations/CofinalLayerHomTNNonposStepC.lean:71,170` should name `dual_augmentationHom_eq_normElementHom`.
- **Edison's working tree.** His uncommitted `DimensionShift.lean` differs from `31c9bba` in three places, and the port supersedes all three:
  - `@[implicit_reducible]` on `shiftUp`: in the port.
  - `cokernelπ_shiftUpMap` without its flag, proved by `rw [shiftUpMap, cokernel.π_desc]`: the port has the identical proof.
  - A `sorry` in `zdualLeftRegular_iso_hom_apply` under a commented-out flag: the lemma is deleted, and its content is proved as `dualLeftRegularIso_hom_apply_coeff`.

  Edison approved the port ("do b and c"). His uncommitted state was snapshotted first; the five ported files are byte-identical to `b43cfa8`, and his other 11 modified files (10 Lean, byte-identical to `31c9bba`, plus the ledger/dashboard files) were not touched by the Lean port.

**Remaining, known and accepted**
- **The ℤ-literal diamond at consumers** (Part II §16). A hand-written `Module ℤ X.V` instance problem elaborates to `AddCommGroup.toIntModule`, not `X.hV2`, so these fail at literal ℤ:
  - `[Module.Injective ℤ V.V]` does not feed `ihom_op_map_shortExact_of_injective`;
  - `[Module.Free ℤ A.V]` does not feed `tensorIhomTrivialFiniteFree_iso`;
  - a hand-written `inferInstance : Module.Free ℤ (augmentationIdeal ℤ G).V` fails;
  - so do `(φ : M.V →ₗ[ℤ] V.V)` binders, an explicit `forget₂ (Rep ℤ G) (ModuleCat ℤ)`, and `(ind A).ρ.norm x τ = …` written over ℤ.

  A Mathlib-only control (`(A : Rep ℤ G) … A.ρ.norm x = A.ρ.norm x := rfl`) fails the same way, so this is Mathlib's, not a regression. No current call shape is affected: the lemmas elaborate their own instance problems.
- **Load-bearing `implicit_reducible`.**
  - The 2 local tags on Mathlib definitions (`CategoryTheory.ihom`, `Rep.ihom`) are needed because the dual-clause statements mix `(ihom X).obj V`, which `pre` produces, with `(Rep.ihom X).obj V`, which `ihomIndLeftIso` uses. Removing both gives 23 error lines; removing only `CategoryTheory.ihom` gives 12 errors.
  - The 4 own-definition tags in DimensionShift (`shiftUp`, `shiftDown`, `augmentationIdeal`, `normQuotient`) are needed too: removing the three that Edison's tree lacks gives 8 error lines. Each of `augmentationIdeal` and `normQuotient` alone breaks both dual characterising lemmas.
  - These are trade-offs, not free. A global tag changes implicit-transparency unfolding in every downstream file. The full build accepted all 7 unchanged, but a future proof that needs one of these to stay opaque will meet it.
  - `indFunctor` still carries its own `respectTransparency` flag in `Induced.lean`.
- **`[Semiring k]` not taken** (option (a) in the menu offered to Edison). A whole-file probe compiles `indRep`, `ind`, `indMap`, `indFunctor` (without `_map_exact` and the `PreservesHomology` instance), `IsInduced`, `isInduced_res_ind`, the untwist/coordinate/descent lemmas, `constLinearMap`, `normLinearMap`, `shiftUpHom` and `normHom` at `[Semiring k]`. `shiftUp` and `shiftDown` genuinely need `Ring` (`HasCokernel`/`HasKernel`), as do `indFunctor_map_exact`, `isInduced_biprod` and `repHasCoproductsOfShape`. `tensorPow` needs only `[Monoid G]`. This was probe-verified only, with no build; it needs another section split, so it waits for Edison.
- **Pre-existing simpNF on `indTensorRightIso_hom_tmul`.** `Rep.tensor_V` and `Rep.tensor_ρ` rewrite its LHS's implicit type arguments. `@[simp]` was kept rather than risk implicit `simp` users.
- **Smaller items.**
  - `shiftUpIter_ihom_iso_one_cokernel_comm` closes by `exact key`, a defeq step across the plain recursive `shiftUpIter`/`shiftDownIter` at `1`. Tagging those two is Edison's call.
  - `normQuotientBasis_apply` cannot be `@[simp]`: `Rep.hV1` vs `MonoidAlgebra`'s `AddCommMonoid`.
  - Three proofs still name their own definitions inside `simp`: `normLinearMap`, `normElementHom`, `indTensorIso`. Each is a candidate for an `_apply` lemma.
  - The `[Finite G]`-first binder order in section `Down` (fix: `variable [Group G] [Finite G]`).
  - Duplicates to consolidate:
    - `pre_app_hom_apply`, `pre_app_hom_toLinearMap` and `pre_app_hom_apply_eq_comp` state one fact;
    - `IhomShortExact.ihomShortComplex_shortExact_of_injective` vs `ihom_op_map_shortExact_of_injective`;
    - `indMap_comp_normHom` vs `normHom_naturality` (equal by `rfl`);
    - `indTensorRightIso` vs Induced's `indTensorFirstIso`.
  - Not attempted: at `b43cfa8` the other four files still had flags (Induced 10, IhomShortExact 4, StandardResolution 3 plus 10 `erw`; live counts in `dashboard/SUMMARY.md`). They are the next targets for the same tag method.

**What to take from it**
- Part I §1.4, §1.8, §1.16 (sharpened) and Part II §8, §16: tag the definition before keeping a flag; one spelling per object; prove over general `k` at the weakest assumptions that compile, and specialise at the consumer.
- The method that made this cheap: strip every flag, compile once, attribute the errors, run leave-one-out over candidate tags, then run the build. The flags took one afternoon. Generalising the content took the rest.
- Three process failures from the same day: §F11 (a harness regex that could not see coded errors), §F12 (delegated agents and the owner's tree), §F13 (a progress cron, again).

### C17. `Rep.hV2` at instance priority 1100; Tate cohomology finite over any suitable ring (2026-09-25)

Edison asked where the remaining ℤ-module problem is. A read-only sweep in the clone mapped it from four
sides: a text scan with a comment masker, a metaprogram over every compiled `CFT` declaration, a probe of
each general API from a hand-written ℤ caller, and the Mathlib sources. Each claimed workaround was then
tested for being load-bearing.

- **Two diamonds, not one.** The `CharacterModule` diamond (`CharacterModule.instModule ℤ` vs
  `AddCommGroup.toIntModule`) sits in 10 declarations of `Transfer`, `HMinusTwo`, `HMinusTwoNaturality`,
  17 instance pairs, not defeq even at default transparency. Mathlib defines the module structure by
  precomposition, so at ℤ `(n • f) a = f (n • a)` agrees with the pointwise `zsmul` only through
  `map_zsmul`. It is intrinsic to ℚ/ℤ duality and untouched here; most of its bridges are load-bearing.
  The `Rep` diamond had exactly one exposed statement, `finite_tateCohomology`.
- **Root cause of the `Rep` diamond.** `Mathlib/RepresentationTheory/Rep/Basic.lean` declares
  `attribute [instance] hV1 hV2` at default priority, and instance search tries `toIntModule` first.
  `ModuleCat` has the same shape and fixes it with `attribute [instance 1100] ModuleCat.isModule`.
  Mathlib master (checked this day) is unchanged and has no PR or issue for it.
- **`finite_tateCohomology`, generalised with Edison.**
  - `isNoetherian_tateCohomology [IsNoetherian R A]`;
  - `finite_tateCohomology_of_finite_quotient [Finite (R ⧸ Ideal.span {(Nat.card G : R)})]`;
  - the ℤ corollary with its old signature. With the priority it is one line (Edison's golf).

  Both hypotheses are needed: `Ĥ⁰(G, R) = R ⧸ (#G)` for trivial `R`, and `Ĥ⁻¹` of
  `ℤ[x₁, x₂, …] ⧸ (2xᵢ)` is not finitely generated. The private `finite_of_fg_of_nsmul_eq_zero` went; it
  was an unused wrapper of `AddCommGroup.finite_of_fg_isAddTorsion`.
- **Staged fix.** `CFT/ForMathlib/RepresentationTheory/Rep/Basic.lean`: `attribute [instance 1100] Rep.hV2`,
  imported by the 21 roots of the `Rep` import graph (Part II §16). The per-declaration
  `attribute [local instance 1100] Rep.hV2 in` was not enough: the hand-written-binder call shape of
  the original repo's `TateNakayama/FiniteCoeffFiniteness.lean:85` failed against it.
- **Verification.** Full build green (2913 jobs); warnings equal the baseline minus two `<;>` lints of
  the removed `convert`; the 2 deliberate `sorry`s only; both call shapes (hand-written
  `[Module.Finite ℤ B]`, concrete `Rep.trivial ℤ G ℤ`) elaborate.
- **Not done.** The `CharacterModule` side. The verifiers found a few removable pieces there:
  `coe_cast_module_linearEquiv` via a `letI`, the explicit `@LinearEquiv` types of `reflAb*`, and the
  flag on `characterModuleReflexive_naturality` with a changed proof. The rest needs the objects stated
  with `CharacterModule.instModule` or as `AddEquiv`s. A local priority on `instModule` was probed and
  conflicts with the nested double duals.

### C18. Dead debt removed only where nothing absorbs it: 56 of 121 (2026-09-26)

§C17's attribution sweep, run with and without the bump, found 121 items in 21 files that compile
without their debt regardless of the bump. Edison asked for their removal: "do it cleanly, don't
remove technical debts with terminal non implicit reducible `exact`s (i.e `with_implicit exact ..`
don't work) or a million haves and then some `rw`s where `have`s are used to abuse defEq on the
type of the equations".

- **Standard.**
  - Allowed edits: delete a flag, delete a `change`/`show`, turn `erw` into `rw`, and the recorded
    replacement for 7 other items.
  - No repairs.
  - An edit is accepted only if it passes the absorber test (Part II §8), both on its own and in
    the combined final text.
- **Pipeline.** Everything ran in the clone, and every compile went through a 5-slot machine-wide
  throttle.
  1. A tester per file group.
  2. An adversarial reviewer with a finer, per-tactic wrap.
  3. A retest with the flag switched on.
  4. A final gate over all accepted edits: re-insertion demo, strict `rw` plus goal hash, and a
     diff audit.
  5. A cold build with a whole-environment hash.
- **Result.**

  | kind | candidates | removed | kept: hidden defeq | kept: closer needs default anyway | kept: flag absorbs or is entangled | kept: other |
  |---|---|---|---|---|---|---|
  | flag deletion | 17 | 17 | | | | |
  | `change` / `show` | 59 | 29 | 15 | 9 | 5 | 1 (simp args go unused) |
  | `erw` → `rw` | 38 | 4 | | 8 | 25 | 1 (inside `conv`) |
  | other | 7 | 6 | 1 (`convert` → `exact`) | | | |
  | **total** | **121** | **56** | **16** | **17** | **30** | **2** |

  - **Removed per file:**

    | file | removed |
    |---|---|
    | Deflation | 15 |
    | CompleteStandardHomIntertwiner | 9 |
    | Induced | 9 |
    | Tate | 7 |
    | AcyclicResolution | 4 |
    | ChangeCompat | 3 |
    | Transfer | 2 |
    | Corestriction | 2 |
    | FiniteRepZeroModelTate | 2 |
    | ContinuousExtensionClass | 1 |
    | TateGroupCohomologyDelta | 1 |
    | Shapiro | 1 |

  - **The 17 flags.**
    - CompleteStandardHomIntertwiner: three `maxHeartbeats 800000` and five
      `backward.defeqAttrib.useBackward`. The three lemmas now take 122, 33 and 124 of the default
      200 units, measured at the profiler root on the final text. The docstring's "passes at 800000"
      is gone.
    - Induced: eight `respectTransparency`. Four of them sit on the defs `indFunctor`,
      `indQuotInvOfMap`, `indTensorFirstIso` and `ihomIndLeftIso`. Their type and value hashes are
      unchanged, so this is the payoff of §C16's `implicit_reducible` tags.
    - Deflation: one.
  - **"Other".** A redundant `haveI`, two `.toAddEquiv` hops (syntactically equal `Expr`s),
    Transfer's `huniv` bridge, and `reflAb*` typed without the explicit `toIntModule` (instance
    search picks the same instance; hashes equal). TateGroupCohomologyDelta's
    `rw [Subsingleton.elim …]` became `exact Iso.inv_hom_id _`, which passes `with_implicit`.
- **Verification.**
  - Cold build green: 2913 jobs, and the 71 warnings are identical to the baseline by file and
    message.
  - Whole-environment `Expr` hash of 3854 declarations (types and proof-erased values, private
    ones included): 0 changes.
  - The final gate passed 54 of 56. The other two were `tateSnakeInputHomL₀.comm₁₂/₂₃`. There
    the deleted `change` was itself default-level, and the `exact` left behind passes
    `with_implicit` (it fails with the `change`). By the standard, that is clean.
- **What the first pass missed.**
  - The whole-block `with_implicit` wrap accepted 17 Tate items. The Tate reviewer showed that 10
    of them compiled only because the declaration's `respectTransparency false` flag unified
    implicit arguments at default (Part II §8).
  - The flag-on retest that followed cut 4 more items in Transfer, 5 in Deflation, 1 in
    FiniteRepZeroModelTate, 1 in CompleteStandardHomIntertwiner, and 10 in the Shapiro group
    (tested with the flag from the start).
  - Goal comparisons made from `pp.all` dumps were void because of elision, and were redone
    with hashes.
  - My flag-scope helper repeated §9 trap 2 (§F14).
- **Pre-existing defeq abuse next to the edits.** Not touched; follow-up.
  - A `have` restating an equation up to defeq, then used by `rw`:
    - CompleteStandardHomIntertwiner residual: `hcsC := rfl`, then `rw [hcsC]`;
    - Induced `isInduced_quotientToCoinvariants_ind`: `hφ_apply`;
    - AcyclicResolution `seamShortComplex_shortExact`: `hxg`, `hu'`;
    - Deflation `modifiedHomologyZeroToHomologyZero_mono`: `h2`;
    - Tate `tateCyclesIsoZero_naturality`: `hstep`;
    - Transfer: `hDG`/`hDH` (consumed by `erw`), and `hTval`, `he_mk` in `corCosetSum_eq_comp_ver`;
    - Shapiro `coindResTrace_eq_shCounit`: `hL`, `hmg`.
  - Default-level `rfl`/`change` closers: Deflation `botLayerCoinvCoeffIso` and
    `normToInvariants_layer_shift` (and its profinite twin).
- **Not done.**
  - The 65 kept items. Each needs a seam, not a deletion: a restated lemma, `@[implicit_reducible]`,
    or a statement in Mathlib's spelling.
  - §C10's compile-only `erw` verdicts have not been re-tested with the flag on (Part II §10).

### C19. The first whole-tree sweep after the bump: 47 more items, none freed by it (2026-09-26)

After §B3, Edison asked whether Mathlib #44191 (`asIso` and `asIso'` made `implicit_reducible`),
together with the bump as a whole, freed any debt. All three kinds were swept over the whole tree,
under §C18's standard, in the bumped clone.

- **Flags.** `sweep_set_options.py` retested all 416 scoped flags. 2 are removable:
  `respectTransparency` on `dualDiffShiftLift_isCocycle` (TateConnectingReprNegGeneral) and on
  `normHom_hom_normEquivariantLift` (TateNegModel).
- **`erw`.** `sweep_erw.py` found 207 of 331 rewrites compile as `rw`. 192 of those sit in
  declarations flagged `respectTransparency false`, and 17 inside definitions. A verifier applied
  the Part II §8 test to each demoted call, in theorems only: the demoted call has to pass as
  `set_option backward.isDefEq.respectTransparency true in with_implicit (…)`, and the goal right
  after it has to be structurally identical to the original's. That kept 16 calls (24 rewrites).
  This is §10's warning with a number attached: 207 compile-only verdicts, 24 clean ones.
- **`change`/`show`, never swept before.** 689 tactic sites. In rounds, one deletion per
  declaration per compile, 98 compile without the tactic. The re-insertion demo (Part II §8)
  kept 36 of them. Review then refuted 7:
  - 4 were docstring prose that begins with the word "change" (§F15).
  - 3 were in flagged declarations. There a closer needs default transparency in both texts, and
    the goals differ.
  29 removed.
- **Attribution: nothing was freed by the bump.** Every one of the 47 removals also compiles in
  the pre-bump tree. #44191 does not show up among them. The debt was dead before; nothing had
  looked. The flag sweep last ran on 2026-08-25, before §C16's `implicit_reducible` tags, which
  most likely freed the 2 flags. No change sweep had ever been run.
- **Verification.**
  - A final gate re-derived all 47 checks in the merged text: 47 of 47 pass.
  - Cold build green; warnings identical to the post-bump build by file and message (71).
  - `Expr` hashes of all 3854 declarations are unchanged, types and proof-erased values both.
- **Removed per file.**

  | file | edits |
  |---|---|
  | InflationRestriction | 8 `change` |
  | Transfer | 1 `change`, 5 `erw` calls |
  | ExtensionClassification | 4 `change` |
  | TateNegModel | 1 `change`, 2 `erw` calls, 1 flag |
  | TotalComplexAssembly | 3 `erw` calls |
  | TotalComplexQuasiIso | 1 `change`, 1 `erw` call |
  | TateConnectingReprNeg | 2 `change` |
  | DoubleCoset | 2 `change` |
  | CorestrictionShapiroCochain | 1 `change`, 1 `erw` call |
  | ChangeCompat, CompleteResolutionComparisonExplicit, ContinuousExtensionClass, CorestrictionResolution, CorestrictionResolutionMap, CorestrictionTransfer, HomologyGroupIso, RestrictedFree, TateConnectingReprNegTwo | 1 `change` each |
  | CompleteResolutionRestrictedLift, CompleteStandardComplexGroupIso, CompleteStandardHomIntertwiner, Shapiro | 1 `erw` call each |
  | TateConnectingReprNegGeneral | 1 flag |

- **Now accepted, previously rejected.** `CompleteStandardHomIntertwiner`'s `erw [hmor]` and four
  `Transfer` `erw`s (`cor_dual_eq_transfer`, `res_dual_eq_pi`) were kept in §C18 as "closer needs
  default transparency anyway". The goal hash now shows that the goal after the rewrite is
  identical with `erw` and with `rw`. The closer after it therefore sees the same goal either way.
- **For Edison to judge.** 8 of the `erw` demotions are followed by a tactic that needs default
  transparency in the original too (goal identical, so nothing moved onto it): Transfer ×4,
  CompleteStandardHomIntertwiner, CompleteResolutionRestrictedLift, CorestrictionShapiroCochain,
  Shapiro. The same holds for 5 `change` removals: InflationRestriction ×3,
  ExtensionClassification, HomologyGroupIso. Those closers are the remaining debt in each proof.
- **Not done here, done in §C20:** the 17 `erw` rewrites inside definitions (gated), the 62 `change`
  sites that compile without the tactic but whose deleted text needs default transparency, and the
  13 closers listed above.

### C20. Seams for the default-level steps: 62 of 75 sites, 16 `erw` inside definitions (2026-09-26)

Edison, on §C19's open list: "do them all".

- **Scope.** Three kinds of site were left:
  - 62 `change`s that compile when deleted, but whose own text needs default transparency;
  - 13 closers (`exact`/`rfl`, and one `have`) that need default transparency;
  - 9 `erw` calls (17 rewrites) inside definitions, which §C19 gated.
- **Diagnosis before fixing.** The probe `dashboard/tools/seamprobe.lean` (Part II §8) ran at all
  75 sites. For each, it named the smallest set of constants the step unfolds beyond `.implicit`.
  - Most sets were Mathlib's quotient and coinvariant machinery: `Quotient.mk`/`liftOn'`,
    `Submodule.mkQ`/`liftQ`, `Representation.Coinvariants.mk`/`lift`, `LinearMap.codRestrict`,
    `QuotientAddGroup.lift`, `AddCon.lift`.
  - About a dozen were our own definitions: `normCoinvariantsToInvariants` (5 sites), `homToChar`
    (4), `secFun`, `negTwoSeamBottomMap`, the `augmented*` family, and a few more.
  - So the fix is explicit rewriting through API lemmas, not tags.
- **Allowed fixes.**
  - Rewriting with API lemmas, Mathlib's or ours, via `rw`/`simp only`/`dsimp only`.
  - Unfolding a definition through its equation lemma (`rw [f]`, `dsimp only [f]`, `unfold f`).
  - One new API lemma per definition, placed next to it.

  §C18's prohibitions held. Tags were decided centrally, and only as Part I §1 rule 4's local
  fallback.
- **Result.**
  - **Sites fixed per file:**

    | file | sites fixed |
    |---|---|
    | InflationRestriction | 9 |
    | Tate cluster (Tate, TateChangeOfGroup, TateConnectingReprNeg(Two), TateCohomologyZero) | 12 |
    | Transfer, ChangeCompat, Corestriction, CorestrictionShapiroCochain | 11 |
    | Shapiro, ShapiroGlue, ShapiroGlueHomology, TateCorGroupIso | 8 |
    | ExtensionClassification, ContinuousExtensionClass and 4 small files | 10 |
    | Deflation | 5 |
    | total complex and resolutions | 5 |
    | InflationRestrictionGroupChange, HomologyGroupIso | 2 |

  - **New API lemmas:** `secFun_apply`, `NormalizedCocycle.Extension.extensionOfCocycle_rightHom_apply`,
    `contCochainElt_apply` and `normCoinvariantsToInvariants_coinvariantsMk`.
  - **One local tag.** In `FiniteRepZeroModelTate`:
    `attribute [local implicit_reducible] CochainComplex.ConnectData.cochainComplex
    CochainComplex.ConnectData.X`. A `have` statement there equates differentials across the
    `ConnectData` spelling.
  - **`erw` inside definitions.** 8 calls (16 rewrites) demoted. Each passes the flag-on check; the
    goal after it is identical, or both versions close it; and every constant of the module keeps
    its value hash. `SubtypeBarComparison.barCmp` is entangled with its flag, so it stays.
- **One accepted hash change.** Two fixes in `TateConnectingReprNeg` edit a proof that sits inside a
  lemma statement: the membership proof of a subtype literal. That changes the raw type hash of
  `…moduleCatHomologyClass` and `…_liftCycles`. Their proof-erased type hashes are identical, so the
  statements agree up to proof irrelevance and no caller can tell. This is the only hash change
  accepted anywhere in these campaigns.
- **Not fixed (13), and why:**
  - **Tate `tateCoker0Iso_pi`:** it needs Mathlib's `Representation.Coinvariants` machinery tagged
    upstream.
  - **Deflation l.2655/4013:** they work only with `dsimp -index only [...]`, a simp setting used
    nowhere else. It is held for Edison's decision. l.2655 also has a flag-free 15-step `rw` chain;
    l.4013 has none within its heartbeat budget.
  - **ShapiroGlue l.900 / ShapiroGlueHomology l.110:** a later `rw` fails flag-on in both versions,
    and the goal hashes before it differ.
  - **CompleteResolutionRestrictedLift l.384:** a local `LinearMap.ofClass` tag is not enough.
  - **CompleteStandardHomIntertwiner `hcomm`:** a local `Representation.trivial` tag fixes the
    statement but not its `by simp`.
  - **TotalComplexAssembly l.1132:** it needs `augmentedRow` tagged, which another section
    deliberately makes irreducible.
  - **CompleteResolutionTateBridge l.799, SubtypeBarComparison l.117, CompleteResolutionComparisonExplicit
    l.177, CompleteResolutionSeamExact l.86:** these reach Mathlib's standard-complex internals
    (`classifyingSpaceUniversalCover`, `Action.ofMulAction`, `LinearMap.ofClass`).
  - **InflationRestriction l.1286:** the final review refuted its fix (next bullet).
- **The review caught a moved seam.** At InflationRestriction l.1286, the fix
  `dsimp only [tgInfComplex, ModuleCat.hom_ofHom]` passed `with_implicit`. But `ModuleCat.hom_ofHom`
  never fired there: the coercion is `ConcreteCategory.hom`. The goal kept a different form, and the
  next, pre-existing `change` now needed four constants instead of one. The probe showed this. The
  original `change` is restored.
- **Verification.**
  - Seven fixing agents, then a second round with rebuild rights for the cross-file lemmas, then
    three independent reviewers: 73 of 74 hunks confirmed.
  - Cold build green; 2 warnings (the deliberate `sorry`s).
  - Whole-tree `Expr` hash: 0 value changes; 2 type changes, both the statement-internal proofs
    above; 5 new constants (the 4 lemmas and one generated `congr_simp`).
- **Pre-existing debt the agents noted next to their edits** (not touched):
  - `have … := rfl` consumed by `rw`/`erw` in Transfer (`hDG`/`hDH`), Tate
    (`natCard_ker_normCoinvariants_eq`), ChangeCompat (`conj_zero_eq_id_of_mem`), Shapiro (`hsymm`) and
    CompleteResolutionTateBridge (`hneg`/`hpos`);
  - default-level `fin_cases … rfl` in Corestriction's `corCochain_one_apply`.

### C21. Kernel cost won back in ShapiroGlue, Shapiro and CorestrictionResolutionMap (2026-09-27)

Edison, on the build-time audit ("so can you fix them?"), then "allow" for the one definition-body change.

- **Why.** Cold builds of 13 commits from the port (`4743cf6`) to `d05b0f4` (3–6 runs each) showed
  CPU down ~20 % but wall time up ~13 % (178 s → 201 s). Wall time is the import-graph critical path,
  and two upstream changes had made files on it slower, both as kernel time spent on defeq between two
  spellings of one object. Each was bisected and then reproduced by an independent agent:
  - **Lean `v4.34.0-rc1` → `rc2`** (Mathlib `85e3a25e00`, #43012; attributed by elimination to
    lean4#14806, which removed the kernel's union-find defeq cache): `ShapiroGlue` 11 → 42 s. Steps that
    equate the `Ext` / `linearYoneda` / `leftDerived` spelling with the `linearYonedaObj` / `isoExt` /
    `ofHom` spelling now re-derive the Hom-module operations at every occurrence. Mathlib #42599
    (flattened `Monoid`) added 2–9 % more kernel time to the same declarations.
  - **Mathlib #40156** (`be629e7a12`, `SubmonoidClass.toMonoid` lost `priority := 75`): `Shapiro`
    30 → 58 s. `Monoid ↥H` now takes the `SubmonoidClass` path while `[Group H]` lemmas instantiated at
    `↥H` keep `Subgroup.toGroup`; the kernel reconciles them by unfolding `Rep k ↥H`'s hom-group structure.
- **Rules.** Statements unchanged (type hash of every constant); Part I's clean standard for every
  changed step; no new `set_option`, `change`, `show`, `erw` or restating `have`; local
  `implicit_reducible` tags only as the last resort, each shown necessary by leave-one-out. One
  owner-approved exception: the body of the def `extδ`.
- **Method.** Five fixers in separate clones, one per region (§17), each followed by an independent
  skeptic that re-measured every heartbeat claim, redid the `with_implicit` tests and rebuilt a reviewed
  file with only the accepted changes; then one integration, a whole-tree `Expr` hash and timed builds.
  All six results were accepted in full.
- **Result (kernel khb, before → after).**

  | declaration | file | kernel |
  |---|---|---|
  | `projRes_isoExt_inv_naturality` | ShapiroGlue | 101.9k → 0.2k |
  | `isoExt_inv_naturality_general` | ShapiroGlue | 91.4k → 1.0k |
  | `map_subtype_eq_glue` | ShapiroGlue | 35.7k → 2.1k |
  | `isoExt_inv_extδ` (+ `_assoc`) | ShapiroGlue | 55.7k → 44.1k |
  | `extδ` (def) | ShapiroGlue | 19.3k → 16.9k |
  | `groupCohomologyIso_barResolution_hom` | ShapiroGlue | 17.1k → 8.2k |
  | `groupCohomologyIsoExt_inv_naturality'` | ShapiroGlue | 15.4k → 0.2k |
  | `groupCohomologyIso_inv_naturality_general` | ShapiroGlue | 15.9k → 0.3k |
  | `groupCohomologyIsoExt_inv_extδ` | Shapiro | 147.2k → 62.5k |
  | `isoExt_inv_naturality` | Shapiro | 119.5k → 40.2k |
  | `groupCohomologyIso_inv_extδ` | Shapiro | 62.6k → 6.2k |
  | `groupCohomologyIso_inv_naturality` | Shapiro | 55.7k → 0.4k |
  | `groupCohomologyIso_hom_eq_corBarTauPrecomp` | CorestrictionResolutionMap | 56.2k → 3.8k |

  - Module kernel sums: ShapiroGlue 370.6k → 110.8k, Shapiro 452.1k → 176.4k (total work −68 %, most of it
    `tateCor_tateSh_eq_succ_of` 304k → 10.6k and `tateCor_tateSh_eq_pred_aux` 261k → 3.5k of elaboration),
    CorestrictionResolutionMap 59.5k → 7.5k.
  - Cold `lake build`, median of 3 alternating runs on an idle machine: **203.7 s → 131.0 s wall**,
    user CPU 1328 s → 1209 s; module times ShapiroGlue 51 → 18 s, Shapiro 59 → 24 s,
    CorestrictionResolutionMap 9.4 → 3.9 s. That is also below the port's 178 s.
- **Techniques that did the work.**
  - One general lemma, `isoExt_inv_naturality_linear`, proved once over an abstract `R`-linear abelian
    category, where the two spellings are cheap to compare; the `Rep` statements become one-line
    applications (`projRes_isoExt_inv_naturality` is `isoExt_inv_naturality_general P f n`).
  - Equation-lemma helpers `groupCohomologyIsoExt_eq_trans` / `groupCohomologyIso_eq_trans`, used instead
    of rewriting with Mathlib's definitions, whose bodies carry abstracted instance proofs.
  - In `Shapiro`, reuse of the `[Group H]` lemmas of ShapiroGlue at `P := shRes H`, and a bar-resolution
    proof of `groupCohomologyIso_inv_extδ` that never builds an `Ext` object.
  - In `extδ`, the `Rel` argument `rfl` became `(by simp)`: the `rfl` spelled `n + 1` through
    `ComplexShape.up` unlike the declared type, costing one kernel `Ext` comparison per unfolding.
  - Elaboration: `rw` chains instead of `Eq.trans`/`congrArg`/`calc` ladders; statements elaborated
    without an expected type where that avoided unfolding `≫`; `Rep.coind.{u, u, u, u}` pinned so no
    postponed `max ?v u =?= u` constraint switches off defeq caching (the spare-universe trap).
- **Debt removed on the way.** 8 `respectTransparency` flags (4 per file), both `maxHeartbeats 400000`
  in Shapiro, 6 `erw` (2 + 4), 5 default-level `change`/`show` and a `calc`, and the duplicated
  30.9M-heartbeat `fact1 := rfl`.
- **Added, for review.** Last-resort local tags, each necessary by leave-one-out and none leaking out of
  its file: `section IsoExtNaturalityLinear` (6: `Ext`, `HomologicalComplex.homologyFunctor`,
  `ComplexShape.up`/`down`/`up'`/`down'`); `attribute [local implicit_reducible] Rep.barResolution in` and
  `… shResLinYonedaFunctor in` (each replacing a flag); `section δSquares` in Shapiro (5: `groupCohomology`,
  `groupCohomology.cochainsFunctor`, `Rep.barResolution`, `resLinYonedaFunctor`, `shResLinYonedaFunctor`;
  `groupCohomologyIsoExt_inv_extδ` itself needs only the last). New helpers:
  `groupCohomologyIsoExt_eq_trans`, `groupCohomologyIso_eq_trans`, `isoExt_inv_naturality_linear`,
  `epi_tateδ_of_isZero`, `groupCohomologyIso_hom_eq_barResolution`.
- **Coupling to know about.** `isoExt_inv_naturality_linear` also relies on the file-level tags
  `ChainComplex.linearYonedaObj` and `HomologicalComplex.unopFunctor` (ShapiroGlue's attribute line after
  the `variable` block). If that line changes, move those two into the lemma's section.
- **Verification.** Whole-tree `Expr` hash: every one of the 3859 existing types identical; the only value
  change is `extδ`; additions are the helpers and generated lemmas. Cold build green with exactly the 2
  deliberate `sorry` warnings, in the integration clone, in all six timed runs and in the owner's tree.
- **Left, with reasons.**
  - Statement floors from #40156: `groupCohomologyIsoExt_inv_naturality` (31.2k kernel for its statement
    alone), `groupCohomologyIsoExt_inv_extδ` (30.5k), `isoExt_inv_naturality` (12.7k) mix both `Monoid ↥H`
    paths in the statement itself. Removing that needs a statement change or restoring
    `attribute [instance 75]` on the six `(Add)SubmonoidClass` instances CFT-wide, which removed 99.7 % of
    Shapiro's #40156 growth in a test; a global instance-priority change is the owner's call.
  - Pre-existing debt next to the edits: `hL := rfl` in `isoExt_inv_naturality_general` (default-level,
    now passed as an argument); the restated `hSh` in `corSh_comm_δ`; the flag, `erw` and terminal `rfl`
    of `groupCohomologyIso_barResolution_hom`.
  - Untouched regressed modules off the critical path: `DimensionShift`, `StandardResolution`,
    `CorestrictionResolution`, `Deflation`.

### C22. `StandardResolution`: the `Rep.ihomFunctor` experiment, reverted (2026-08-19; backfilled 2026-09-28)

Edison asked whether `standardCochain` should be built more concretely than through
`MonoidalClosed.internalHom`. He then proposed more `Rep.ihom` API plus a `Rep.ihomFunctor`
wrapper. The experiments ran in the scratchpad and, uncommitted, in his tree.
- **Findings that still hold.**
  - On `Rep`, `MonoidalClosed.pre` is precomposition by `rfl` at default transparency:
    `((MonoidalClosed.pre f).app A).hom.toLinearMap x = x ∘ₗ f.hom.toLinearMap := rfl`.
    `preApp_apply`'s 7-line proof is therefore `rfl`. The missing API is a `rfl` bridge, the
    `Rep` twin of `ModuleCat.monoidalClosed_pre_app`, not a redefinition.
  - A concrete `ihomFunctor` (`obj := Rep.ihom X.unop`, `map := lcomp`) is `rfl`-equal to
    `internalHom`, provided the universe is pinned: `MonoidalClosed (Rep k G)` exists only for
    `Rep.{u} k G` with `k : Type u`. It was a drop-in replacement: the file and its 24
    dependents compiled unchanged (2876 jobs).
  - **It bought nothing.** The 2×2 (flags on/off × `erw` kept/demoted) showed that the three
    flags protect the `simp only` steps *before* the `erw`s. They sit at three unrelated
    transport seams, none of them `pre`:
    - `HomologicalComplex.op`'s zero-morphism instance path;
    - bundled `ModuleCat` homs against linear maps;
    - `(ComplexShape.down ℕ).symm` against `up ℕ`.

    Two `erw`s demoted to `rw`, and a control build showed they demote without the functor too.
  - The two `erw`s that stay: `Linear.leftComp_apply` is `rfl`, but the `Linear k (Rep k G)`
    instance path that `linearYonedaObj_d` produces differs from the lemma's. §C23 met the same
    seam in `ShapiroGlue`.
  - `standardAug_comp_d` was proved without its flag, on Edison's WIP restructuring through
    `Rep.unitIsoSelf`, after about ten rewriting formulations failed (Part II §8). The proof
    derives the zero composite as a term
    (`congrArg Quiver.Hom.op (Rep.standardComplex.d_comp_ε k G)`), states the reassociation as
    an `rfl` equation, and then uses `rw`. It relies on
    `attribute [local implicit_reducible] HomologicalComplex.op Rep.standardComplex classifyingSpaceUniversalCover standardCochain standardAug in`.
    The proof text is in the 2026-08-19 transcript and depends on that WIP, so it does not apply
    to `HEAD` as is.
  - `with_reducible rfl` fails on `standardCochain_X` even when `standardCochain` is an
    `abbrev`: the content sits in `mapHomologicalComplex` and `HomologicalComplex.op`.
- **Reference project** (kbuzzard/ClassFieldTheory, cloned; lessons in Part I §1.15–§1.16):
  - it has no standard resolution;
  - `MonoidalClosed`/`Rep.ihom` appear only under `obsolete/`;
  - coinduction is a concrete `@[simps]` `Representation R G (G → V)`;
  - acyclicity is a `TrivialCohomology` typeclass, proved in six lines from `coindIso`;
  - corestriction is averaging in degree 0 plus dimension shifting.
- **Outcome.** Edison reverted the experiment. `HEAD`'s `standardAug_comp_d` still has its flag
  and two `erw`s. Nothing was written here at the time, so these results survived only in the
  transcript (Maintenance protocol: log reverted experiments).
- **Next time.** Start from the findings above, not from the functor. Two strategic questions
  are open items in `roadmap.json`:
  - Retire the `CorestrictionResolution` route for ordinary cohomology? The blueprint asks only
    for the explicit cochain map.
  - Introduce a `TrivialCohomology` class?

### C23. Two default-level seams in `ShapiroGlue`: `linYonedaMap` and `unopFunctor_obj` (2026-09-27)

Edison asked two questions while §C21 ran:
- Why does his `linYonedaMap` patch need `simp [Linear.leftComp_apply _]`?
- Why does `simp only [HomologicalComplex.unopFunctor_obj]` not fire in
  `homologyUnop_hom_naturality` when `rw` does?

Each finding went through a skeptic. The mechanisms are in Part II §8: the `_` acts as a
per-lemma `no_index`, and `unopFunctor_obj` is only `@[backward_defeq]` while every occurrence
sits in a dependent position.

- **Verified, not applied.**
  - Building `linYonedaMap` from `(linearYoneda k _).map f` and its naturality square. Both
    fields pass `with_implicit` with two tags instead of three, and all 41 uses compile
    unchanged. `ShapiroGlue` and `Shapiro` build in the same time, so this seam is not behind
    their slowness (Part II §19).
  - A hand-written twin `unopFunctor_obj' … := rfl` with the ending
    `rw [← Quiver.Hom.op_inj.eq_iff]`. Every step passes `with_implicit` in a file that tags
    `op`, `unop`, `opFunctor` and `unopFunctor`, and each of the four is needed. The twin is
    itself a default-level seam wherever `unopFunctor` is untagged.
- **Landed** (`d3391ae`, Edison's work):
  - `linYonedaMap` through `ModuleCat.ofHom (Linear.rightComp _ _ f)` with
    `simp [Linear.leftComp_apply _, Linear.rightComp_apply _]`;
  - `homologyUnop_hom_naturality` through `rw! (castMode := .all)` with Mathlib's lemma;
  - a file-level tag line (`linearYonedaObj`, `op`/`unop`/`opFunctor`/`unopFunctor`,
    `linearYoneda`). §C21's `isoExt_inv_naturality_linear` now relies on it too.
- **Upstream, open.** Tagging the eight defs of `Mathlib/Algebra/Homology/Opposite.lean`
  `implicit_reducible` makes 16 of its 28 simps lemmas `@[defeq]` and frees all 22 of its
  `set_option` lines (8 `useBackward`, 14 `respectTransparency`). This was tested on a module
  copy of the file, and dropping any one of the eight tags breaks it. Before opening that PR:
  - Coordinate with Joël Riou's drafts: #25848, and #32840, which also tags `linearYonedaObj`.
  - Kim Morrison's #40112 (tag rfl-projection lemmas like hand-written `:= rfl`) was closed
    unmerged.
  - lean4#13557 (open) would remove the lenient `:= rfl` path that twins rely on.

  The PR candidate is an open item in `roadmap.json` (named, without these counts).

### C24. Filling the four licensed sorries (2026-09-30 → 10-01)

- **Scope.** The four `cited`/`MAJOR` sorries `main` carried since the bump: the profinite normalized
  section (`ExtensionClassification`), continuous sections of profinite surjections
  (`ProfiniteSurjectionSection`), characters separating closed subgroups of compact abelian groups
  (`PontryaginSeparation`, MAJOR GAP) and bounded exponent ⇒ trivial identity component
  (`CompactBoundedExponent`). Four tend tasks (`tasks/sorry-*.yaml`), two-session budget, a memo as
  the fallback outcome, dispatched the minute the sorry rule (§D) landed on `port/cft`.
- **Result.** All four proved in ONE session each, statements byte-identical, discharged with
  `sorry_check.py --discharge`: +87, +168, +468, +488 lines. `scripts/sorry_check.py --list` on
  `port/cft`: 0 sorries, 0 axioms (the baseline keeps two entries reserved for unported modules).
  Cost $16 for the eight worker/reviewer sessions (`worktrees.*_session_usage_json`). Two
  discharges then conflicted on adjacent deletions in `scripts/sorry-baseline.json` (→ §D).
- **Where the lessons went.** Part II §22 (routes, traps), §20 (seam-free auxiliaries); Part IV
  M45–M48 (the four results are Mathlib material). Sources: the `Lessons:` blocks of `tasks/sorry-*.yaml`.

### C25. Warning cleanup on `g21-consolidate` (reshape-qtif worktree): the vestigial-`DecidableEq` sweep — 33 → 8, 25 genuinely fixed, 0 suppressed (2026-11-17)

- **Scope.** Edison's "fix all warnings" on the `g21-reshape-qtif-wt` worktree (branch `g21-consolidate`). Only a **full-olean-delete census rebuild** is authoritative (`find .lake/build -path '*/CFT/*' \( -name '*.olean' -o -name '*.trace' -o -name '*.ilean' \) -delete` + `lake build`): warnings re-emit only on recompilation, so an incremental build silently hides unchanged modules' warnings. Baseline census: **33** warnings.
- **Result.** **25 genuinely fixed, 8 documented load-bearing residuals, 0 suppressions, 0 new warnings introduced** (no trading one warning for another). Full-olean-delete census rebuild (the honesty test): EXIT=0, 10674 jobs, exactly **8** warnings, 0 errors — reconfirmed by a second rebuild after the docstring corrections. Per-category delta:
  - `unusedDecidableInType` (UDIT): **20 → 1** (19 fixed; 1 load-bearing residual, `GroupHomologyIsoComparison:64`).
  - `unusedSectionVars` (SV): **6 → 0** (all genuinely removed via `omit … in` / binder drop).
  - `concreteInstances` (`[NeZero (expr).toNat]`, in-type): **4 → 4** (all load-bearing; the degree cast is part of the statement).
  - `linter.style.setOption` (`maxHeartbeats` markers): **3 → 3** (tracked load-bearing budget overrides).
- **Dominant class — `unusedDecidableInType` (UDIT) from vestigial `DecidableEq` threading.** Mathlib v4.36 DROPPED `DecidableEq` from the `groupHomologyIso`/`indIso` API, so the repo's explicit `[DecidableEq _]` provenance-threading params are now dead (unused in the lemma *type*). Removed the vestigial binders across the Shapiro/coinflation machinery:
  - `HomologyCoindIsoCoinf.lean:70` `indIso_coinflation_corLayer_compat_invForm` — dropped `[DecidableEq (Q ⧸ N)]`; the ambient `open scoped Classical in` fills it.
  - `HomologyRestrictionShapiroDesc.lean` — `indChangeOfGroup_chainNaturality_gen` (`:900`, dropped `[DecidableEq G₂]`, `G₁` section var kept), `groupHomologyIso_changeOfGroup_naturality` (`:1340`, dropped `[DecidableEq G₂]`), `barMapψ_chainNaturality` (`:1735`, dropped `[DecidableEq S₂]`, `S₁` section var kept + proof `classical`).
  - `HomologyMackeyCoinvariantsBridge.lean:181` — dropped the `@`-explicit `(Classical.decEq (G ⧸ U))` positional arg at a call site (the upstream instance-implicit removal changed the lemma's `@`-arity).
  - **Honesty check (test, don't trust prose).** 4 docstrings asserted these binders were load-bearing ("opaque `DecidableEq` binders rather than `open Classical` so the elaborator does not unfold `propDecidable`…"). The build DISPROVED every claim — removal clean, no new warning, no new `maxHeartbeats`. The now-false docstrings were corrected to record the binder as vestigial/removed/build-certified (`CoindIsoCoinf:66-69`, `ShapiroDesc:894-897`/`1728-1732`/`2068-2070`/`2113`).
- **The 8 residuals (NOT suppressed — build is the arbiter):**
  - **1 UDIT, GENUINELY load-bearing:** `GroupHomologyIsoComparison.lean:64` `groupHomologyIso_comparison_eq_homologyMap [DecidableEq G]`. Entangled with `set_option backward.isDefEq.respectTransparency false`, no `classical` in scope, 10 downstream consumers, and TWO `@`-explicit callers that deliberately pin the instance (`CompleteStandardHomIntertwiner:568` `@… (Classical.decEq ↥K)` with a "Subsingleton-wall" comment; `…DegOneNaturalityPush:340` `@… instK`). Removal breaks the syntactic leaf-rewrite / cancellation match. Kept as the single deliberate UDIT debt; a real fix needs a `groupHomologyIso_inv_decEq_irrel`-style normalization + 2-caller rework (→ §M upstream suggestion, beyond a warning sweep).
  - **3 `linter.style.setOption` — tracked `maxHeartbeats` markers (load-bearing budget overrides):** `TateCorGroupIso:752`, `HomologyIndIsoCoinf:683`, `HomologyRestrictionDelta:60`.
  - **4 `linter.concreteInstances` — `[NeZero (expr).toNat]` binders, in-type (the degree cast is part of the statement, not a free-variable instance):** `DiagonalCornerBridge:162`, `Compat:3009`, `CompatLayerDeltaBothSeamPosCts:118`, `DeflationCupProjectionGenuineDecoupledBase:168`.
- **Classification: CFT-LOCAL cleanup, NOT a Mathlib-upstream suggestion.** v4.36 ALREADY dropped `DecidableEq` from `groupHomologyIso`/`indIso` upstream, so the remaining `[DecidableEq _]` params are dead *CFT-side* provenance — cleared by local binder removal (this §C25), not by any Mathlib change. It does NOT belong in `dashboard/upstream-suggestions.md` (respectTransparency-scoped, filing-gated on an in-tree Mathlib beneficiary this item lacks; maintained on PR #58, not `g21-consolidate`). The sibling catalogue of ~99 such UDIT sites lives in the reshape-proof `§G39` note, held for an Edison batch call. The one plausible *upstream* angle is `GroupHomologyIsoComparison:64`: the `DecidableEq` drop does not auto-clear it (its 2 `@`-pinned callers hold the instance), and a `groupHomologyIso` `decEq`-irrelevance normalization upstream would — but that still needs a Mathlib beneficiary before it could be filed.
- **Status.** Committed as `2aff0724f` and pushed as PR #58 head (`debt/g20-build-certifiable`, DRAFT, HELD for v4.36.0). Edison's 32-comment review round on `2aff0724f` is logged in §C26. Dashboard `index.html`/`SUMMARY.md` regen deferred to merge (they already carry an in-flight §G21 state).

### C26. PR #58 review round on `2aff0724f` — all 32 reviewer comments fixed + generalized, build-certified, replied (2026-11-17)

- **Trigger.** After §C25 landed as `2aff0724f` (PR #58 head), Edison posted **32 inline review comments**. The brief: don't just patch the flagged line — *generalize each pattern across every changed file* ("remove al comments like that"), fix genuinely (no suppression, no statement change, no new warning), and reply to each.
- **Method.** A 27-agent workflow, one disjoint file-owner per batch (no write races); each agent applied its pattern(s), generalized to all matching sites in its files, build-certified every edit with a race-free per-file `lean` check, and reverted-on-failure. 27/27 agents, 0 errors. Gated by an aggregate honesty scan of the diff + an **authoritative full `lake build`** (10674 jobs, RC=0).
- **Certification.** 48 files changed, net **−271 lines** (81+/352−). Full build green: **0 errors, 0 `sorryAx`, exactly the 8 §C25 residuals** — warning-NEUTRAL. Two residuals line-shifted by the deletions, confirming consistency: `Compat` 3009→2990 (−19), `TateCorGroupIso` 752→743 (−9). A warning can only arise in a recompiled module; all edited files + downstream recompiled and emitted only the known 8, so the round introduced **zero new warnings**. Diff honesty-scanned: **0** `set_option linter`/`@[nolint]`/`sorry`/`admit`/`native_decide` added, **0** `theorem`/`def`/`lemma` statement/signature lines changed, **0** new `set_option`.
- **Pattern outcomes (reviewer's taxonomy; each generalized, not just the flagged site):**
  - **A — named `Fintype.ofFinite` instances → `attribute [local instance] Fintype.ofFinite`** (12 flagged, generalized tree-wide): 35 named per-module instances collapsed to the blanket attribute form the reviewer asked for. **Mid-file placement preserved** where instances were deliberately out-of-scope (`HomologyCoindIsoCoinf` attribute at L87, after `indIso_coinflation_corLayer_compat_invForm`@L72 — NOT hoisted). This REVERSES port-track rule 1 (see the annotated Part II / §3430 entries): the port gate is not run on this branch and the attribute form is upstream-idiomatic.
  - **B — mechanical "BUMP (v4.36)…redundant" narration → deleted** (generalized): ~13 pure-narration lines removed; every mathematically-substantive comment kept or reworded (Deflation `moduleCatCyclesIso` keying note kept; the Tate one removed *with* its now-gone workaround).
  - **C — `open scoped Classical in` on statement → `classical` in proof** (DeflationTateNegBridge ×2): statements didn't need it.
  - **D — `change`/`show` API-mismatch bridges → real lemma** (Inflation, Transfer, FiniteLayerCompact): e.g. Inflation `change …; rw [Group.Abelianization.map_of]` → `congrArg Additive.ofMul (Group.Abelianization.map_of …)`.
  - **E — `have`-defeq (2):** Tate REPLACED by direct `rw [ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]` (not defeq abuse); Deflation KEPT + explained (mixed `ConcreteCategory.hom`/`ModuleCat.Hom.hom` goal — direct `rw` can't key) → upstream suggestion.
  - **F — over-broad `attribute [local implicit_reducible] … in` lists → measured-minimal** (TateResCorBridge ×2, TateCorGroupIso ×2, InflationRestriction, CochainDescent): per-decl build-trial minimization, e.g. a 24-decl list → 9 (each kept decl's removal fails the `rw` at `invariantCochainZero_apply`); `…barResolution HomologicalComplex.homologyMapIso in` → `…barResolution in`; `tateCohomologyFunctor tateComplexFunctor in` → `tateComplexFunctor in`. Seal-line / `respectTransparency` counts unchanged (minimized *within* existing seals).
  - **G — `infer_instance`/`classical`** (PNilpotent, CompleteStandardHomIntertwiner): simplified where synthesis suffices; where an instance is pinned, explained.
  - **H — local `HasFiniteBiproducts`** (ContinuousCohomologyBiproductZero, CofinalH1ZeroDualHomFormation): CofinalH1 vestigial instance DELETED (builds without it); ContinuousCohomologyBiproductZero 2 named carriers → 1 `attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts` (Mathlib's own idiom), build-proved non-synthesizable → upstream suggestion.
  - **I — respectTransparency seam at `implicit_reducible`?** (FiniteLayerCupCochainZeroHomology): tested — the finer lever can't reach this DEFAULT-FAIL seam; KEPT `respectTransparency false` + explained (honest counted debt).
  - **Z — ℤ-module diamond** (FiniteLayerCompact): genuine non-defeq `Module ℤ` diamond (`Submodule.module` vs `AddCommGroup.toIntModule`); explicit `letI` KEPT + explained → upstream suggestion.
- **Kept-as-load-bearing (honest, not dodged):** the Z-diamond pin, the DEFAULT-FAIL respectTransparency seam, the Deflation `have`. Each carries a reviewer reply stating precisely what breaks without it.
- **3 new Mathlib-upstream suggestions → `dashboard/upstream-suggestions.md` §5:** (1) low-priority `HasFiniteBiproducts` instance for `Abelian` categories; (2) make `Submodule.module` / `AddCommGroup.toIntModule` defeq (or a canonical reducible path) to kill the ℤ-diamond; (3) a ModuleCat-normalised `@[simp]` form of `moduleCatCyclesIso_inv_iCycles_apply` for mixed-spelling goals. (The sweep's 4th suggestion — `GroupHomologyIsoComparison:64` vestigial `DecidableEq` — is the §C25 UDIT residual, already gated OUT of `upstream-suggestions.md`: CFT-local, no in-tree beneficiary.)
- **Replies.** All 32 comments answered on GitHub, one threaded reply each.
- **Status.** Committed on `g21-consolidate`, pushed to `origin/debt/g20-build-certifiable` (PR #58, DRAFT, still HELD for v4.36.0). Debt counts unchanged (warning-neutral; Pattern F minimized decls *within* seals), so dashboard regen stays deferred to merge.

### C27. PR #58 follow-up review round — 8 more reviewer comments (idx 64–71), 2026-11-17/18

- **Trigger.** After the §C26 round, Edison posted **8 further inline comments** (idx 64–71) on PR #58. Same brief: fix genuinely, **generalize each pattern tree-wide**, reply to each. No suppression, no statement/signature change, no new warning — build is the arbiter.
- **Per-comment outcome (7 fixed, 1 deferred):**
  - **idx 64** `FiniteLayerCompact.lean:697` — ℤ-module instance **diamond** on `↥(Representation.invariants (coeffMFiniteLayer A C _).ρ)`. Genuine local **consolidation** (not a dodge): new section-scoped `instModuleInvariantsCoeffMFiniteLayer` (`:637`) pins `Submodule.module _` once per layer, retiring **6 proof-body `letI`** (file `letI` 35→29). Root cause diagnosed: upstream `Rep ℤ G` bundles its own `hV2 : Module k V` field (Mathlib **PR #44219**, priority 1100), only *propositionally* (not *definitionally*) equal to `AddCommGroup.toIntModule` at `k=ℤ` → **2 concrete upstream asks** filed in `upstream-suggestions.md` §5.2 ((a) make `hV2`'s `zsmul` defeq-inherit `AddCommGroup V`; (b) priority-1100 `Module k ↥(invariants ρ)` instance in `Invariants.lean`). Residual `letI` are genuine (statement-signature pins can't be changed; `finiteLayerCycles.module` is a distinct carrier). **DONE** (committed `81c3741`).
  - **idx 65** `Nakayama/Duality.lean:1433` — re-audit all `local implicit_reducible` seals for **minimal carriers**. **DONE** (resolved 2026-11-18 in a dedicated per-seal build-bisection run *after* idx-68, as planned): **82/255 carriers retired across 11 files; 7 whole seals deleted, 19 trimmed; seals 99→92.** Full per-seal breakdown + certification in **§C28** below.
  - **idx 66** `CompleteStandardHomIntertwiner.lean:591` — DecidableEq-drop narration comment, "delete all of them". **DONE** (generalized; verified no DecidableEq-drop narration remains).
  - **idx 67** `PNilpotent.lean:191` — `have hFG := inferInstance`, remove if auto-inferable. **DONE** (removed; synthesis suffices).
  - **idx 68** `Tate.lean:91` — named `Fintype.ofFinite` instance, "why not `attribute [local instance] …`?" generalized **tree-wide**. The headline of this round: **216 named local Fintype wrappers → `attribute [local instance] Fintype.ofFinite`** (net; 217 converted by the two batch commits, then **1 reverted** — see below) across **191 files**, in two deterministic batches — **batch A** (182 generic `instFintypeOfFinite<X> (α) [Finite α] : Fintype α`, commit `42b68f0`) + **batch B** (35 concrete-type `instFintype<X> : Fintype <T>` siblings, commit `60703391d`). Obsolete Route-P / PORT_STANDARD.md rule-1 narration deleted with each; consecutive/blank-separated duplicate registrations collapsed. **FiniteRepZeroModelTate.lean** handled manually (two interleaved `attribute … in` blocks → section-level blanket, genuine decl-scoped `… in` preserved). One diagnostic comment naming a now-removed instance reworded (`CompleteStandardHomIntertwiner`). **Two named wrappers remain.** (1) `instFintypeQuotQuotOfQuot` (ChangeCompat.lean) — a genuine `by`-tactic construction, not a thin `Fintype.ofFinite` alias. (2) `instFintypeSubgroupCrux` (`TateNegOneShapiroCrux.lean:53`) — **reverted post-batch**: the blanket `attribute` form re-routes the section's `[Fintype G]` through a proof position and trips the `unusedSectionVars` linter on `homologyIsoOp_negOne_hom_eq_standardToRestrictedLift` (empirically: single-file `-Dlinter.mathlibStandardSet=true` FAILS under the blanket, PASSES with the named wrapper), so keeping the named `Fintype ↥H` wrapper keeps that hypothesis used-in-type and warning-clean — a genuine fix must not introduce a new warning; documented inline. Net **+204 / −1232 = −1028 lines** (the 1-site revert restores ≈ 6). This REVERSES port-track rule 1 (reviewer-requested, upstream-idiomatic; see §3430). **DONE**.
  - **idx 69** `Tate.lean:885` — Mathlib v4.36/#45589 narration, "delete all". **DONE** (verified gone).
  - **idx 70** `Cup/TateExplicit.lean:1332` — v4.36 narration, "delete". **DONE** (verified gone).
  - **idx 71** `TateSeamH1System.lean:878` — BUMP narration, "delete comment". **DONE** (verified gone).
- **Certification (2026-11-18, authoritative full-census rebuild).** Deleted every `CFT/*` `.olean`/`.trace`/`.ilean` then `lake build` (so no unchanged module silently hides a warning): **10674 / 10674 jobs, exit 0, 0 errors, 0 `sorryAx`/`admit`/`sorry`.** Warning census = **7 distinct warnings, ALL pre-existing documented §C25 residuals, ZERO new** from this round's edits (the 216-wrapper conversion + 55 orphaned-docstring deletions + idx 64/66/67/69/70/71 edits add no warning; each of the 5 directly-touched files was first re-checked clean in isolation via `lake env lean -Dlinter.mathlibStandardSet=true`, RC=0). The 7:
  - **1 UDIT** `GroupHomologyIsoComparison.lean:64` (vestigial `DecidableEq` in a frozen signature — intrinsic, rule 5).
  - **2 `linter.style.setOption` "Unscoped maxHeartbeats"** `HomologyIndIsoCoinf.lean:683` (budget measured 333641 hb — fails @300k, passes @350k) and `HomologyRestrictionDelta.lean:60` (statement-size cost, frozen text). The *budgets* are measured-load-bearing (documented residual debt); the *warning* is a scoping-structure matter (see note).
  - **4 NeZero concreteInstances** `DeflationCupProjectionGenuineDecoupledBase.lean:163`, `CompatLayerDeltaBothSeamPosCts.lean:118`, `Compat.lean:2990`, `DiagonalCornerBridge.lean:162` (`[NeZero …toNat]` has no free vars — intrinsic to the explicit-degree instances).
  - **Baseline 8 → 7:** the §C25-documented `TateCorGroupIso.lean` maxHeartbeats residual is now **clean** — a post-§C25 commit (`29c68c4f5` / bump `b2884cc5a`) restructured the `… in`-attribute chain below the `set_option maxHeartbeats 400000 in` (`tateCohomologyFunctor in` → `attribute [local instance 10000] Fintype.ofFinite in`) while **retaining the 400000 budget** (git-diff verified: the `set_option maxHeartbeats … in` line is unchanged; census confirms no warning). The budget marker stays as counted debt. This shows the `setOption`-maxHeartbeats warning is *sometimes* clearable by `in`-chain restructuring; the 2 remaining cases each wrap a nested `set_option … in` and are tracked as a scoping-restructure candidate (budgets stay regardless — a follow-up, not this round's regression).
  - Diff honesty pre-scan (post-edit, re-verified): **0** `set_option linter`/`@[nolint]`/`sorry`/`admit`/`native_decide` added, **0** statement/signature lines changed, **0** new `set_option` beyond the ones removed; no `@`-usage of any removed instance (grep-verified); local instances don't propagate to importers, so only the edited modules + their recompiles were at risk, and the census proves none regressed.
- **Debt delta.** 216 named instances retired (net; 1 of 217 reverted to avoid a `unusedSectionVars` regression); net ≈ −1022 lines. Dashboard `index.html`/`SUMMARY.md` regen stays deferred to merge (carries in-flight §G21 state).
- **Status.** Batch A `42b68f0`, batch B `60703391d`, warning-fix + revert + certification commit on `g21-consolidate`; build **certified green** (see Certification above). Pushing to `origin/debt/g20-build-certifiable` + posting the 8 replies. idx-65 minimal-carrier re-audit now **DONE** (§C28); the 2 "Unscoped maxHeartbeats" scoping candidate is the next L0 action.

### C28. idx-65 resolution — `local implicit_reducible` minimal-carrier audit, 2026-11-18

- **Trigger.** PR #58 reviewer comment idx-65 (`Nakayama/Duality.lean:1433`): the `attribute [local implicit_reducible] … in` seals carry more unfolding targets than they need — audit every seal for its *minimal* load-bearing carrier set and drop the rest. Deferred from the §C27 round (file-overlap with the idx-68 Fintype sweep) and run after it, exactly as the idx-65 reply promised.
- **Why these are honest, build-certifiable reductions.** A `local implicit_reducible` carrier only widens the reducibility horizon of *elaboration search* in the seal's own file; it never enters a proof term and never propagates to importers (decl-scoped `… in` and file-wide alike). So a single-file `lake env lean` recompile of the seal's own module is a **complete and sound oracle** for whether a carrier is load-bearing — removing a redundant one cannot hide debt (matches [freewin], [implicit-reducible-honest-seam]).
- **Method (per seal, RC oracle, 90 s/trial = load-bearing).** (1) *whole-dead test* — remove the entire `attribute … in`; RC=0 ⇒ the seal is dead, delete it. (2) else *remove-one-rebuild* over each carrier — RC≠0 ⇒ load-bearing, RC=0 ⇒ removable. (3) *joint-confirm* — keep only the load-bearing set and rebuild; RC=0 confirms the removable set is jointly (not just individually) redundant, else fall back to keeping all (mutual-redundancy). **0 seals hit the mutual-redundancy fallback.** Inventory discovery was Unicode-safe (whitespace-split carrier tokenizer; an earlier ASCII-class tokenizer truncated `LinearMap.mk₂'ₛₗ`→`LinearMap.mk` and `…ShortExact.δ`→`…ShortExact.`, which would have validated *different* decls — caught and purged before applying; all 99 seals round-trip against source, 0 trailing-dot carriers).
- **Inventory.** 99 `attribute [local implicit_reducible] … in` seals / 255 carriers (94 decl-scoped, 5 file-wide).

Inventory: **99 `attribute [local implicit_reducible] … in` seals / 255 carriers** (method: whole-seal dead-test → per-carrier remove-one-rebuild → joint-confirm; `lake env lean` single-file recompile is a complete oracle — `implicit_reducible` is file-local). **0 mutual-redundancy** (every removable set joint-confirmed).

**Result: 7 seals fully dead (deleted), 19 trimmed, 73 fully load-bearing (kept). 82/255 carriers removed. Seals 99→92, carriers 255→173.**


**A. Dead seals — whole `attribute … in` line deleted (13 carriers):**

| seal | carriers removed |
|---|---|
| `NumberTheory/ClassFieldTheory/ClassFormations/RestrictedDeflationNeg.lean:1274` | `HomologicalComplex.iCycles`, `Submodule.subtype` |
| `NumberTheory/ClassFieldTheory/ClassFormations/RestrictedDeflationNeg.lean:1432` | `HomologicalComplex.iCycles` |
| `NumberTheory/ClassFieldTheory/ClassFormations/RestrictedDeflationNeg.lean:1537` | `HomologicalComplex.iCycles`, `Submodule.subtype` |
| `RepresentationTheory/Homological/TateCohomology/ShapiroGlue.lean:363` | `isoOfQuasiIsoAt`, `HomotopyEquiv.ofIso` |
| `RepresentationTheory/Homological/TateCohomology/Tate.lean:837` | `CategoryTheory.ShortComplex.homologyIsoKernelDesc`, `CategoryTheory.ShortComplex.rightHomologyIsoKernelDesc` |
| `RepresentationTheory/Homological/TateCohomology/Tate.lean:924` | `tateComplexFunctor`, `tateCohomologyFunctor` |
| `RepresentationTheory/Homological/TateCohomology/TotalComplexQuasiIso.lean:936` | `HomologicalComplex.stupidTruncXIso`, `HomologicalComplex.restrictionXIso` |

**B. Trimmed seals — kept minimal load-bearing, dropped redundant (69 carriers):**

| seal | kept (load-bearing) | dropped (redundant) |
|---|---|---|
| `NumberTheory/ClassFieldTheory/ClassFormations/DeflationCupProjectionNegOne.lean:312` | `Representation.tprod` | `LinearMap.ofClass` |
| `NumberTheory/ClassFieldTheory/ClassFormations/DeflationCupProjectionNegSucc.lean:446` | `Representation.tprod` | `LinearMap.ofClass` |
| `RepresentationTheory/Homological/ContCohomology/HomologyBarResolutionBridge.lean:60` | `Rep.barResolution` | `HomotopyEquiv.ofIso`, `groupHomologyIso`, `groupHomologyIsoTor` |
| `RepresentationTheory/Homological/ContCohomology/HomologyBarResolutionBridge.lean:292` | `Rep.Tor` | `groupHomologyIso` |
| `RepresentationTheory/Homological/ContCohomology/HomologyRestrictionShapiroDesc.lean:914` | `Rep.barResolution` | `LinearMap.mk₂`, `CategoryTheory.Functor.mapProjectiveResolution`, `LinearMap.mk₂'ₛₗ`, `Finsupp.singleAddHom`, `HomologicalComplex.comp`, `LinearMap.mk₂'`, `TensorProduct.mk`, `Finsupp.lsingle` |
| `RepresentationTheory/Homological/ContCohomology/HomologyRestrictionShapiroDesc.lean:968` | `Rep.barResolution` | `LinearMap.mk₂`, `CategoryTheory.Functor.mapProjectiveResolution`, `LinearMap.mk₂'ₛₗ`, `Finsupp.singleAddHom`, `HomologicalComplex.comp`, `LinearMap.mk₂'`, `TensorProduct.mk`, `Finsupp.lsingle` |
| `RepresentationTheory/Homological/ContCohomology/HomologyRestrictionShapiroDesc.lean:1216` | `Rep.barResolution` | `groupHomologyIso`, `CategoryTheory.ConcreteCategory.hom`, `HomotopyEquiv.ofIso`, `Rep.Tor`, `groupHomologyIsoTor` |
| `RepresentationTheory/Homological/ContCohomology/HomologyRestrictionShapiroDesc.lean:2191` | `MulAction.toEndHom`, `MulEquiv.toMonoidHom`, `Representation.ofMulAction`, `MonoidAlgebra.mapDomainLinearMap`, `Action.ofMulAction`, `Representation.linearize`, `TypeCat.endEquiv` | `Representation.Equiv.symm`, `Representation.IntertwiningMap.comp`, `Representation.Equiv.mk`, `Representation.linearizeOfMulActionIso`, `LinearEquiv.refl`, `Representation.linearizeTrivialIso`, `Equiv.refl` |
| `RepresentationTheory/Homological/ContCohomology/HomologyRestrictionShapiroDesc.lean:2225` | `MulAction.toEndHom`, `MulEquiv.toMonoidHom`, `Representation.ofMulAction`, `MonoidAlgebra.mapDomainLinearMap`, `Action.ofMulAction`, `Representation.linearize`, `TypeCat.endEquiv` | `Representation.Equiv.symm`, `Representation.Equiv.mk`, `Representation.linearizeOfMulActionIso`, `LinearEquiv.refl`, `Equiv.refl` |
| `RepresentationTheory/Homological/ContCohomology/HomologyRestrictionShapiroDesc.lean:2254` | `MulAction.toEndHom`, `MulEquiv.toMonoidHom`, `Representation.ofMulAction`, `classifyingSpaceUniversalCover`, `Rep.standardComplex`, `MonoidAlgebra.mapDomainLinearMap`, `Action.ofMulAction`, `Representation.linearize`, `TypeCat.endEquiv` | `Rep.barResolution`, `Representation.IntertwiningMap.comp`, `Rep.standardComplex.εToSingle₀`, `Rep.standardComplex.ε`, `Rep.barComplex.isoStandardComplex`, `MonoidAlgebra.single` |
| `RepresentationTheory/Homological/ContCohomology/HomologyRestrictionShapiroDesc.lean:2323` | `CategoryTheory.Functor.mapProjectiveResolution`, `Rep.barResolution` | `Representation.trivial`, `Representation.IntertwiningMap.comp`, `HomologicalComplex.comp`, `Function.Injective` |
| `RepresentationTheory/Homological/ContCohomology/TateCohomologyZeroCoind.lean:500` | `classifyingSpaceUniversalCover`, `Rep.standardComplex`, `Action.ofMulAction` | `LinearEquiv.toModuleIso`, `CategoryTheory.NatIso.mapHomologicalComplex`, `CategoryTheory.NatTrans.mapHomologicalComplex`, `CategoryTheory.Linear.leftComp`, `HomologicalComplex.comp`, `CategoryTheory.linearYoneda` |
| `RepresentationTheory/Homological/TateCohomology/AcyclicResolution.lean:564` | `ChainComplex.linearYonedaObj` | `Rep.barResolution` |
| `RepresentationTheory/Homological/TateCohomology/AcyclicResolution.lean:1524` | `groupCohomology.cochainsFunctor` | `CategoryTheory.ShortComplex.ShortExact.δ` |
| `RepresentationTheory/Homological/TateCohomology/Nakayama/Duality.lean:309` | `Rep.ihom` | `Equiv.inv`, `Function.Involutive.toPerm`, `Representation.norm`, `Representation.linHom` |
| `RepresentationTheory/Homological/TateCohomology/Nakayama/Duality.lean:479` | `LinearMap.range`, `Set.range`, `Submodule.copy` | `Rep.ihom`, `Submodule.subtype` |
| `RepresentationTheory/Homological/TateCohomology/Nakayama/Duality.lean:578` | `tateComplexFunctor`, `tateCohomologyFunctor` | `Rep.coinvariantsMk` |
| `RepresentationTheory/Homological/TateCohomology/Nakayama/Duality.lean:1433` | `Rep.ihom`, `CategoryTheory.ihom` | `Representation.IntertwiningMap.comp`, `Rep.mkIso`, `LinearMap.compLeft`, `LinearMap.intertwiningMap_of_isIntertwiningMap` |
| `RepresentationTheory/Homological/TateCohomology/ShapiroGlue.lean:569` | `CategoryTheory.Functor.mapProjectiveResolution`, `Rep.barResolution` | `LinearMap.ofClass` |

**C. Fully load-bearing — untouched: 73 seals** (every carrier's removal breaks its file's elaboration; genuine counted debt).

- **One induced warning, genuinely fixed.** Trimming the `:2323` seal in `HomologyRestrictionShapiroDesc.lean` (dropped the `HomologicalComplex.comp` carrier, among others) changed how `simp only` keys inside `stepCLhsComm`, leaving `ChainComplex.single₀_map_f_zero` an unused simp argument (`linter.unusedSimpArgs`). The bisection's `lake env lean` (no style-linter flag) is elaboration-green but blind to this linter; the authoritative full census caught it. Fixed genuinely by dropping the now-dead simp argument (itself a micro-reduction — **not** a suppression); re-verified clean in isolation (`-Dlinter.mathlibStandardSet=true`, RC=0, 0 warnings).
- **Certification (authoritative full-census rebuild).** Deleted every `CFT/*` `.olean`/`.trace`/`.ilean` then `lake build`: **10674 / 10674 jobs, exit 0, 0 errors, 0 `sorryAx`/`admit`/`sorry`.** Warning census = **exactly the 7 documented §C25/§C27 residuals, ZERO new** (`HomologyRestrictionShapiroDesc` absent after the simp-arg fix). Each of the 11 edited files was also re-checked clean in isolation (`lake env lean -Dlinter.mathlibStandardSet=true`, RC=0, 0 warnings). Diff honesty: **0** `set_option linter`/`@[nolint]`/`sorry`/`admit`/`native_decide` added; **0** statement/signature lines changed (proofs/attributes only); net source ≈ **−33 lines** from the seal trims (−1 more from the simp-arg fix).
- **Debt delta.** `implicit_reducible` seals **99→92** (−7 whole seals), carrier-instances **255→173** (−82). This is the L0-catalogue carrier metric; the dashboard's auto-scanned `set_option` tiles (`respectTransparency`, etc.) are **unaffected** (the scanner does not count `attribute [local implicit_reducible]`), so `index.html`/`SUMMARY.md` regen stays deferred to merge (carries in-flight §G21 state); `g20-l0-catalogue.md` gets the carrier-metric note.
- **Status.** Applied on `g21-consolidate`; build **certified green** (see Certification). Committing + pushing to `origin/debt/g20-build-certifiable` (PR #58, DRAFT, HELD). The 2 "Unscoped maxHeartbeats" scoping candidates (`HomologyIndIsoCoinf:683`, `HomologyRestrictionDelta:60`) remain the next L0 action.

## D. Infrastructure

- **`CFT/ForMathlib/` — staging for Mathlib-bound declarations** (2026-08-30). A module there
  mirrors the Mathlib path it targets, uses Mathlib's namespaces and names, and names the PR in
  its header; it is deleted on the bump that contains the PR, and nothing downstream changes
  because the names were Mathlib's all along. First occupant: the two `rfl` simp lemmas of
  Mathlib #43221 (`QuotientGroup.quotientQuotientEquivQuotient_symm_mk` / `_apply_mk`), the gap
  §C9 found. `CFT.lean` imports `CFT.ForMathlib` so orphaned staging files still build. The rule
  that keeps it honest: a file here is an open PR or a candidate that should become one — not a
  home for local helpers (those stay next to their consumers, Part I §7 notwithstanding). Search
  Mathlib's open PRs before writing a candidate (Part I §1 principle 14): if one exists, stage its
  text under its names, as §C12 did with #41545.
- **The sorry gate** (`scripts/sorry_check.py`, 2026-09-30; Part I §1, `PORT_STANDARD.md` rule 5):
  `--check` (run by `scripts/port-gate.sh`), `--discharge MODULE TAG`, `--tracked-json`, `--list`. The
  census follows Lean's lexer (nested comments, strings, char literals, guillemets, raw strings) and
  refuses what a lexer cannot follow (braces in string literals, symlinks under `CFT/`); hardened by
  three adversarial review rounds (25 defects). The baseline is frozen against the merge base, and
  `scripts/sorry-baseline.json` merges through the `jsonunion` driver (`.gitattributes`): a shrink-only
  JSON file needs that driver from day one — the first two concurrent discharges conflicted without it.
  A worktree has the rule iff `python3 scripts/sorry_check.py --help | grep -c discharge` prints > 0.
- **The tracker** (`dashboard/`): `generate.py` re-scans the tree, computes dependency levels and
  blast radius from the import graph, diffs origin against the pre-bump baseline, and emits both
  the interactive `index.html` and the GitHub-rendered `SUMMARY.md`, every item annotated.
- **Why `SUMMARY.md` exists**: the repo is private on a free plan, so GitHub Pages is unavailable
  and an access-controlled public URL is not possible. GitHub renders Markdown for exactly the
  audience that has read access, so the Markdown twin *is* the shareable link.
- **aftk** (`mathlib-initiative/aftk`, a lakefile dependency). It gives a semantic cross-check
  of the tracker, a declaration-level blast radius (`rdeps`), and a warm proof daemon. Field
  notes, gotchas and the comparison with the dashboard are in `AFTK.md`; Part I §1.5 and §2.1
  rely on it.
- **CI** (`.github/workflows/ci.yml`).
  - No docgen job: it is slow, by Edison's choice.
  - The hosted runner keeps ~14 GB free; the 2 GB lake cache, Mathlib's 7.2 GB of oleans and this repository's
    build output outgrew it on 2026-10-01 (PR #23: "No space left on device" at job 4102/4141). A "Free disk
    space" step now deletes the preinstalled toolchains we never use (+30 GB, ~40 s) and a "Disk usage" step
    prints the margin after the build (33 GB at slab 5). **Watch** that number: it shrinks ~1 GB per 80 modules.
  - `--wfail` stayed off while the tree carried deliberate `sorry` warnings; since 2026-10-01 it
    carries none (§C24), so it can be switched on — Edison's call.
  - An `if: always()` step compares `lean-toolchain` with
    `.lake/packages/mathlib/lean-toolchain`. Bumping one without the other shows up as an opaque
    olean load failure.
  - No outbound notifications: the repo is secret.
- **The per-module benchmark attempt** (PR #14, closed 2026-08-31). Facts worth keeping:
  - Lake ignores `LEAN`/`LEAN_SYSROOT`, so wrapping every `lean` call needs a shadow sysroot
    with a copied `lake`.
  - git's `core.quotePath` drops non-ASCII paths unless `-z` is used.
  - Site keys that embed paths turn a rename into a fake regression, and cache keys must include
    the tool's key-layout version.
  - One non-UTF-8 byte anywhere in history aborts a scan.
  - `pull_request` checkouts at depth 1 may lack the recorded head sha.
  - GitHub serves no logs of an in-progress job.
  - A `workflow_dispatch` fired just before a push runs the old sha, and under
    `cancel-in-progress` "cancelled" means superseded.

  Metrics: Part II §19.
- **Sharing.** Edison works through remote VS Code, so localhost URLs and server `file://` paths
  do not reach his browser. Share through an artifact page or the Ports panel.
- **Generated bytecode** (`__pycache__/`) is ignored and never tracked.

## E. Failures — the expensive lessons

### F1. A self-feeding rewrite commented out ~7,300 lines (2026-08-17)

Fixing **3** wrapped-comment continuations, a global pass over 150 files applied the rule "if the
previous line is a `--` comment and this line is not, prefix it with `--`". Each prefixed line
became the next iteration's "previous line", so it cascaded: **~7,300 lines of code across 150
files turned into comments, 1083 errors — on uncommitted work**, where `git checkout` would have
destroyed the entire bump.

**Why:** the transform read its own output (`out[-1]` was the just-modified line, not the original).

**Recovery that worked** — reusable: the damage only ever *added* text, so the pre-change git
baseline was an oracle. Line present verbatim in baseline → genuine comment, keep. Its
un-commented form present → code, restore. Neither (a line the bump had modified) → keyword
classifier, then let the compiler adjudicate. That recovered 7,108 lines from git and 193 from the
classifier, keeping 7,439 genuine comments. It was validated against a hand-repaired file first,
reproducing that fix **byte-for-byte** before being allowed to touch anything else, and verified
afterwards by a per-file declaration census (net −21, fully explained).

**Rules taken:** Part I §3, all five.

### F2. Blaming the material instead of the tool (2026-08-17)

The scoping conversion reported **36 stragglers** — files where per-declaration scoping "failed".
They looked like genuinely hard mathematics. **25 of them were one bug in my insertion walker**
(Part II §9 trap 2): the flag was landing inside docstrings. After the fix, they converted
cleanly in minutes.

**Rule:** when a mechanical pass has a high failure rate, **suspect the tool before the material** —
inspect two or three "hard cases" by hand before building a theory about why they are hard.

### F3. A regex anchored on the wrong thing (2026-08-17)

In the alias removal, the docstring pass required a backtick immediately before the identifier, so
inside a code span like `` `cohomology X ⟶ cohomology A n` `` only the **first** occurrence was
renamed. Four dangling references survived — one of which the mechanical rename had turned into
the tautology `X = X`. The build could never catch this; an independent adversarial review did.

**Rules:** Part I §5. Anchor patterns on the token itself, and have mechanical work reviewed by
something that reads prose.

### F4. Trusting a reporting mechanism that never fired (2026-08-17)

A 3-minute progress cron was armed and listed as scheduled, but **not one tick was ever
delivered** — it only fires when the session is idle, which never happened between turns. Reports
that had been promised simply did not exist, and the gap went unnoticed for a long stretch.

**Rule:** Part I §6 — an armed schedule is not a working one. Confirm the first tick arrives, and
prefer a mechanism that pushes rather than one that waits for idleness.

### F5. A wrapper that reported success over a failed build (2026-08-17)

`lake build … > log 2>&1; echo "LAKE_EXIT=$?"` returns the exit status of `echo`, so the harness
reported "completed (exit code 0)" while the log recorded `EXIT=1` and a real failure.

**Rule:** Part I §4 — read the log, never the wrapper's exit code.

### F6. Hand-copying a generated number, and the drift that followed (2026-08-17)

This file's ancestor `BUMP_SET_OPTIONS.md` was itself the live tracker — hand-maintained counts,
"regenerate after every build round" — because the dashboard did not exist yet. When the dashboard
was built, and again when this file was restructured, the hand-typed counts table came along out of
habit. **Within a day it disagreed with the generator** (it claimed `respectTransparency` sat in 90
files; the scanner counted 87), and nothing flagged the contradiction. The repo owner spotted it by
asking why two files both looked like trackers.

**Why:** the same fact had two sources, one of which required a human to remember to update it.
That the stale copy lived in a document *about* keeping things current is the whole lesson.

**Rule:** Part I §9. Derived facts live in the generator's output only; this file links to them and
holds what a scanner cannot produce — judgement, intent, and history. Applied: Part II §7 now
carries no counts at all.

### F7. A generator that was not deterministic (2026-08-18)

Building the alias queue, an idempotency check — run the generator twice, compare — showed the
output changing between identical runs. Cause: `upstream_debt` was sorted out of a **set** with the
key `(level, -blast)`, so ties were broken by string-hash iteration order. Every regeneration would
have produced a spurious diff, and reviewers would have learned to ignore tracker churn.

**Rule:** a generator's output is part of the repo, so it must be a **pure function of the inputs**.
Sort every collection with a total key (add the name as final tiebreaker), and prove it: run twice,
and under several `PYTHONHASHSEED` values, and diff. The only permitted variation is an explicit
timestamp.

### F8. Re-making a documented trap in a fresh tool (2026-08-18)

A new declaration-deleting tool walked up from a declaration over `@[...]`, `--` comments and the
docstring — checking `startswith("--")` **before** `endswith("-/")`. This repo's docstrings
routinely end on a line like `-- blueprint.tex … -/`, so the walker stepped *into* the docstring,
deleted from there down, and orphaned the `/--` opener. Exactly Part II §9 trap 2 — a trap I had
already hit twice, written up, and put in this file.

**Why it recurred:** the write-up lived in the *field notes*, and I consulted the field notes when
reasoning about Lean, not when writing a Python walker. Knowledge filed under the wrong task does
not fire.

**Rule:** when a trap concerns *tooling*, the guard belongs in the tool, at the line it governs —
a note in a document does not fire while you are writing Python. Before writing any new code that
parses Lean structure, re-read Part II §9; it is a checklist for tool authors, not background
reading. (The build caught this one in seconds; the cost was small only by luck.)

**Postscript, same session:** it happened *again* within the hour — placing an `omit [Finite G] in`
between a docstring and its theorem, which is trap 1 of the very same list. Two different traps
from one checklist, both re-made while writing tooling rather than Lean. The helper scripts now
enforce both placements in code.

### F9. A "tidy-up" that changed proofs: deduping `rw` lists (2026-08-18)

A review found 3 tactic lists where the alias rename had produced a literally repeated token
(`simp only [X, X]`). Fixing them, I ran a blanket pass collapsing consecutive duplicates in every
bracketed tactic list — **258 lists across 73 files**. `simp`/`dsimp`/`unfold` sets are idempotent
so those were harmless, but **`rw [h, h]` rewrites twice**: collapsing it changes the proof. 28
errors.

Recovery took four passes and was messier than the damage: restoring repetitions from `HEAD` by
*content* over-fired (a file containing both `rw [X]` and `rw [X, X]` had every `rw [X]` inflated),
then a per-error heuristic removed some that `HEAD` legitimately had. The audit that finally settled
it compared each tactic line against `renamed(HEAD line)` and asked whether the current form is its
dedupe — leaving exactly 2 differences, both duplicates *created* by the rename and correctly
collapsed.

**Why:** the fix was scoped to the tool's convenience (all bracketed lists) rather than to the
problem (3 known sites). Rule §3.3 — *for a handful of known sites, edit them individually* —
already said not to do this; the count was 3.

**Rules:**
- **A "tidy" transform is a semantic transform until proven otherwise.** Repetition in `rw`/`erw`
  is meaningful; only set-like tactics (`simp`, `dsimp`, `unfold`) are idempotent.
- **When reverting a bulk edit, align by position, not by content.** Content matching silently
  conflates identical lines elsewhere in the file — that is what turned a 28-error problem into a
  four-round hunt.

### F10. A per-file check that ran the compiler differently from the build (2026-08-25)

The first flag sweep (§C6 v1) elaborated every file with `lake env lean` and accepted 101
removals, each verified "compiles, no new warnings". The downstream `lake build` then failed in
`DimensionShiftFunctor.lean` (a `rw` whose lemma lived two files up) and emitted seven linter
warnings in four files. Three separate blind spots:

1. **`lake env lean` ignores `[leanOptions]`.** The lakefile sets `maxSynthPendingDepth = 3` and
   `weak.linter.mathlibStandardSet = true`; the probe ran with neither. So one file could not even
   pass its baseline (an instance search needing depth 3 — I recorded it as "file skipped" without
   asking why), the linters were silent (so removing a `linter.*` suppression looked free), and
   what "compiles" meant differed from what CI means.
2. **A green compile says nothing about exported statements.** `cokernelπ_shiftUpMap` elaborated
   fine without its flag; the `@[reassoc]` lemma generated from it elaborated to a *different*
   statement, and the consumer's `rw` missed. Statement drift was already documented (Part II §9
   / the scoping memory) as something to *watch for*; the check did not watch for it.
3. **Verification that reports what it did not do.** `rm -rf .lake/build/lib/lean/CFT` ran from
   the wrong working directory, deleted nothing, and printed "build outputs wiped" — the following
   "clean" build was incremental. Caught only because the earlier line of the same script had
   errored visibly on a `git diff` for the same reason.

Two smaller ones from the same session, both about process control: `pkill -f "lake build CFT"`
matched **my own shell**, whose command line contained that string, and killed the script before
the restore step ran; and `pgrep -f '^lake build'` reported 0 while a build was running (the
command line is the toolchain's full path), so I launched a duplicate `lake build` into the same
workspace.

**Why:** the check reproduced the *shape* of the build (same file, same imports) but not its
*configuration*, and asserted properties (no new warnings, nothing changed) it had no instrument
for. Each of the three shortcuts felt like an implementation detail.

**Rules** (now Part I §13 and Part II §14):
- **Run any elaboration check with the build's options, explicitly.** Mirror `[leanOptions]`
  as `-D` flags; a baseline that fails is a signal about the harness, not a file to skip.
- **A removal is safe only if the module's exported signatures are unchanged.** Hash them
  (type and proof-erased value, `pp.all`) before and after; the compiler's exit code is not a
  proxy for this.
- **A destructive step must verify its own effect** (count what was deleted) before anything
  downstream is allowed to claim "clean".
- **Match processes by the binary's path, never by a substring that also appears in the
  command doing the matching**; check `pgrep -a` output before trusting a zero.

### F11. A harness regex that could not see coded errors (2026-09-25)

The leave-one-out harness for §C16's `implicit_reducible` candidates counted errors per variant
with a regex on `error: `. The first candidates for `ind` were misspelt, so their `attribute`
lines raised `error(lean.unknownIdentifier): …`. The regex did not count those errors, so the
tagged variants looked identical to the untagged baseline, and the tags were recorded as
"useless". The real verdict came only when the output was read by hand.

**Why:** Lean now prints most errors with a code, `error(lean.<code>):`. The pattern was written
against the old shape, and the harness was never shown an input that it should reject.

**Rule** (Part I §4): count diagnostics by `severity` from `--json`, or match
`error(\([^)]*\))?:`. Validate every new harness on one known-bad input before it judges
anything. That is §2.4 again, applied to a twenty-line script instead of a tool.

### F12. Delegated agents and the owner's tree (2026-09-25)

The §C16 workflows ran their subagents with a shell that starts in `/home/edison/CFT_clean`
(Edison's tree, with 16 uncommitted files) and returns there before every call. Two things
followed:
- **Relative paths.** Any relative path or bare `git` command lands in Edison's repo, not in the
  experiment clone. Nothing of Edison's was lost. The protection was a PATH RULE added to every
  task prompt after the fact ("every command starts with `cd /home/edison/.cache/cft-dual &&` or
  uses absolute paths"). Nothing enforced it.
- **A misread status report.** One auditor reported that untracked files (`DSX_audit_1.lean`,
  `VerifyAxioms.lean`) "briefly appeared" in Edison's tree and vanished seconds later. They were
  sibling agents' probe files in the *clone*. The report came from one concatenated `git status`
  output covering both trees, attributed to one of them.

Separately, parallel verifiers wrote probe files (`DSX_gen_*`, `DSX_fa_*`, `VerifyZ*.lean`) into
the shared clone. Several "tree is clean" verdicts therefore had to carry a caveat about files
nobody owned.

**Why:** the isolation was a convention in prose, repeated per prompt, and the reports named no
tree.

**Rule** (Part I §3.2): experimental work happens in a clone, and delegated commands name it by
absolute path. Probes live in each agent's own scratch directory and compile with
`lake env lean --root=<scratch>`. This works against the clone's oleans; the §C16 signature
tables were produced that way, with an overlay olean directory placed first on `LEAN_PATH` for
the old versions. A cleanliness claim is `git -C <tree> status --short` for exactly one tree.

### F13. The progress cron, again (2026-09-25)

During the §C16 workflows, Edison asked twice, "where is the progress report?". The 3-minute
reports had been scheduled with a cron job, which is exactly what §F4 had already shown does not
deliver. In the VSCode session it is worse than §F4 found: the cron never fires at all, idle or
not, and never wakes the agent.

**Why it recurred:** Part I §6 already said to prefer a `Monitor`, but in the soft form "prefer X",
and the one-line index entry for the standing progress-report instruction still said "arm a
`*/3 * * * *` cron". The instruction that fired at the moment of launching work was the stale
one-liner, not the rule. This is the §F8 pattern: knowledge filed where it does not fire.

**Rule** (Part I §6, now imperative): no cron for progress reports. Arm a `Monitor` that emits
events and a 180 s heartbeat, confirm the first tick, and stop it at the end. When a rule changes,
fix every short form of it (index lines, summaries) in the same turn.

### F14. §9 trap 2, a third time, copied from a repo tool (2026-09-26)

For §C18 I wrote `flagscope.py`, a helper that reports whether a declaration carries
`respectTransparency false`. Its walk up the modifier stack was copied from
`dashboard/tools/hbprof.py`'s `stack_start`. That function checked a leading `--` before a trailing
`-/`, which is exactly §9 trap 2 and the §F8 failure.

What went wrong:
- On declarations whose docstring ends in `-- blueprint.tex … -/`, the walk stopped inside the
  docstring and reported "unflagged".
- 3 CompleteStandardHomIntertwiner/Induced declarations and 9 of Shapiro's candidate declarations
  were misreported, so the flag-on test (Part II §8) would have been skipped for them.
- A reviewer who read the stacks by hand caught it. The Shapiro tester was told mid-run.
- `hbprof.py` itself had the same defect. Its profiler lines would have landed inside such
  docstrings.

**Why:** §F8's rule ("the guard belongs in the tool") had been applied to the tools that were
written then. `hbprof.py` came later and was never checked against §9. Copying it copied the bug.

**Rule:**
- `hbprof.py` now checks `-/` first, with a comment citing §9.
- Before a helper that parses Lean structure is given to agents, run it against a hand-read sample
  that includes a `-- blueprint.tex … -/` docstring tail (§2.4).
- Copying a walker counts as writing one: check it against §9 first.

### F15. A sweep that counted docstring prose as tactics (2026-09-26)

§C19's `change` sweep found candidate sites with a line-start regex: an optional `·`, then `change`
or `show`. Four docstring lines begin with the word "change" ("change of resolution…", "change of
coordinates…"). They matched, so did their deletions, and so did the re-insertion demo: inside a
docstring, `with_implicit change …` is still just prose. The sweep proposed deleting 4 lines of
documentation. The adversarial reviewers caught all 4 before anything was applied.

**Why:** the scanner reasoned about lines, not tokens. The repo already has a comment masker in
`dashboard/generate.py`, and §9 trap 4 records the same class of bug (`/-` in prose). The sweep was
a scratch script and did not use the masker.

**Rule** (Part I §4, §2.4): a scanner that looks for Lean syntax masks comments and docstrings
first, with the repo's masker. Before it judges anything, run it on a sample file that has a
docstring line starting with a tactic keyword.

### F16. A bump's warnings hidden by baseline-relative checks (2026-09-26)

The README and the CI notes say the cold build has two warnings, the two deliberate `sorry`s. It
had 71. The other 69 were `linter.style.header`: "The module doc-string for a file should be the
first command after the imports". Each of 69 files had `attribute [local instance]
Fintype.ofFinite` between its imports and its `/-! … -/` block. That layout dates from the port
(2026-08-16) and was fine then. Mathlib #40347 (2026-09-01) reimplemented the header linter, and
the new version flags it. The warnings arrived with the `2ff8073df3` bump on 2026-09-14, whose
milestone note says "counts flat": true for debt, silent about warnings.

For 12 days nobody saw them. Every check that day and after compared warnings with the previous
build. §C18's, §B3's and §C19's cold builds all reported "identical to the baseline (71)", and each
was right, because the baseline already contained the regression.

**Fix.** Move each module docstring directly under the imports, with the attribute line and its
explaining comments right after it. A script did this for all 69 files, building each output from a
frozen copy of the original and refusing any preamble other than blank lines, `--` comments and one
`attribute`. Cold build: 71 → 2 warnings, no new ones. `Expr` hashes of all 3854 declarations are
unchanged. A per-file `lake env lean` check cannot see this linter; only `lake build` reports it.

**Rule** (Part I §4): after a bump, account for every warning by message against the documented
target. "Same as last time" is not a check when last time was already wrong.

**Correction (2026-09-28).** "For 12 days nobody saw them" is wrong.
- The report on the 2026-09-14 bump named all 69 `linter.style.header` warnings, plus two `<;>`
  warnings, before PR #17 was opened.
- They were kept out of the bump so that it stayed reviewable, and were listed under "Follow-up
  (deliberately not in this PR)" in the PR body.
- No open item, annotation or target note recorded the deferral, and the milestone note said
  "counts flat".

The failure was the untracked deferral as much as the baseline-relative checks.

**Rule** (Part I §4, Maintenance protocol): record a deferral in `roadmap.json` the same day, and
record any exception to a documented target where the target is written.

### F17. A wrong rule in a fan-out packet (2026-08-16, backfilled)

The warning-fix packets told every agent to put `omit [Foo] in` "directly above the `theorem`
keyword, after any docstring". That is a hard parse error: after a docstring, Lean expects a
declaration keyword. Mathlib places `omit` before the docstring 82 times to 1. The first
verification build found 11 parse errors, each an agent faithfully replicating the rule. The
repair script then missed variants of the same placement, and the next two builds found 5 more
(a `--` comment line between the docstring and the `omit`) and 1 more (a multi-line `omit`
block): 17 parse errors over three builds. Several agents flagged the rule as invalid in their
reports. It was settled only after the fact, with a standalone Lean file and the Mathlib count.

**Why:** the packet was reviewed as prose, not compiled. A rule sent to N agents becomes N
edits.

**Rule** (Part I §6A.1, Part II §12): check every rule in a packet against the compiler (a
standalone snippet) and against Mathlib precedent before the fan-out. Make reviewers return
guard counters for the known failure (`omitPlacementErrors`, `namedOmits`, both must be 0). With
them, rounds 2–3 of the re-run built green first time.

### F18. A repair script anchored on the error line (2026-08-16, backfilled)

During the bump, a script converted failing `rw` to `erw` by walking back from each error line to
the nearest `rw [`. In a multi-line proof this landed on a different, working rewrite, which the
compiler accepted in its broken form. `IhomShortExact` went from 1 error to 8, and the tree from
17 to 24. The `erw` pass helped nowhere else either: 5 of 7 sites were unchanged. The revert
diffed against the baseline commit, so only the script's `erw`s were undone.

**Why:** Lean proofs repeat tactic shapes, so a position derived from an error line is not an
identity.

**Rule** (Part I §3.8, §3.9): anchor on the construct, never on a line or a walk; revert by diff
against the baseline.

### F19. The shared Mathlib checkout, overwritten twice (2026-08-26, 2026-08-30)

- **2026-08-26.** With a bump PR open, a new branch was cut from `main` in Edison's tree. That
  moved the tree to the pre-bump `lean-toolchain` and manifest. The next `lake build` started
  rebuilding Mathlib from source under the wrong toolchain and overwrote oleans. Recovery:
  `lake exe cache get`.
- **2026-08-30.** A scratch worktree for the benchmark tool symlinked `.lake/packages` from the
  main checkout but had a different manifest. Lake checked the shared Mathlib clone out at
  `bb682550` and rebuilt about 550 modules over the owner's cache before it was killed.
  `2ca39e6298` was restored and the cache re-fetched.

**Why:** both times Mathlib's checkout was treated as read-only, when Lake treats it as the
manifest's to move.

**Rule** (Part I §3.2): never switch the owner's working tree under him, and never share
`.lake/packages` across manifests. Clones get their own `.lake` (`git clone --shared` +
`lake exe cache get`) and a `--no-build` check before building.

### F20. Racing builds, and a push on an unread verdict (2026-09-18)

A build was killed through its `timeout` wrapper, which left the `lake` child running, and a
second build started in the same workspace. The two rewrote each other's oleans. The log showed
`failed to open file '…/X.olean'` and contained both "Build completed successfully" and "build
failed". A commit (`d92ef5e`) was pushed on the strength of the module-chain build while that
full-build log was still unread, and the log then read red because of the race. The commit
itself was sound: a single clean local build of it was green, and CI went green on its follow-up
`f96ec11` (run 35353648530), which contains it. The CI run on `d92ef5e` itself (35351346350) was
cancelled by the branch's `cancel-in-progress` rule when `f96ec11` was pushed. What was wrong was
pushing on a verdict nobody had read.

**Rule** (Part I §4): one build per workspace, checked by PID before launching; kill process
trees, not wrappers; never push or report on a partial build or an unread log.

### F21. 139 concurrent compiles (2026-09-26)

For §C17's attribution sweep, nine workflow agents each ran parallel compiles (`&`,
`xargs -P`). They reached 139 concurrent `lean` processes, with 28 of 30 GB used and load at 104.
The run was stopped before the OOM killer acted.

**Why:** each brief was safe on its own, and nothing counted compiles across agents.

**Rule** (Part I §6A.6): every compile goes through a machine-wide `flock` slot wrapper (at most
5). Briefs forbid backgrounded or parallel compiles, standalone sweeps count against the same
slots, and the heartbeat shows free memory.

### F22. Restarts, a resume cache and a full `/tmp` (2026-09-27)

The §C21 regression hunt and fix campaign lived through about six session restarts. Three things
went wrong:
- **Resuming re-ran finished work.** The resume cache behaves as if keyed on the sequence of
  `agent()` calls. Editing one earlier prompt re-ran bisect A, which had already finished and
  been verified, along with later agents.
- **Stopped agents kept running.** A stopped workflow's skeptics kept running and recreated
  clones at the paths their replacements were using.
- **`/tmp` filled up.** Full heartbeat traces filled the 16 GB `/tmp` tmpfs twice. Bash failed
  with EDQUOT and the Read/Write hooks timed out, which stalled agents at low load.

Recovery went through the journal, killing orphans by PID in a loop, and moving scratch data to
the home disk. Finished results were then saved to `final_results.json`, which a minimal finish
workflow read as data.

**Rule** (Part I §6A.6–§6A.8): restarts are routine. Keep finished results on disk and resume
from them, give every run's clones unique paths, and filter or gzip traces, with `/tmp` usage in
the heartbeat.

### F23. §F5 again, through a pipe (2026-08-19, 2026-08-30, 2026-09-26)

- **2026-08-19.** `lake build … | grep …` reported 0, grep's status, over a failed build. The
  report went out and was corrected in the next message.
- **2026-08-30.** Review of the CI radar found that its step `radar.py … | tee` goes green when
  the script crashes, because GitHub's default shell (`bash -e`) has no `pipefail`. A reviewer
  reproduced it with an invalid base sha before the job was relied on.
- **2026-09-26.** The same shape ran the other way: a green build returned status 1, the
  trailing grep's, because it found no error lines. This time the log was read before
  reporting, so the build was correctly reported green.

**Rule** (Part I §4): take lake's status from lake (`REAL_EXIT`), use `set -o pipefail` in CI,
and read the log's own verdict line.

### F24. Merge races ate a fifth of the spend (2026-09-29/30)

In the port's first 12 h, 27 worktrees produced 48 merges and 41 bounces into `port/cft` (worst:
5); merge-race revision turns cost ≈$163, 20% of the spend (operator log 2026-09-30), 19 bounces
in the first hour alone (commit `24596d712`). **Why:** every chunk appended to the same shared
files (`dashboard/definitions.json`, `annotations.json`, `seam-baseline.json`, the map, task
YAMLs); with a union driver, races moved to add/add on verdict files and concurrent baseline
shrinks (commit `4c1ee485c`). **Rule** (Part I §6A.2, §6A.10): design shared state for
concurrency before fanning out.

### F25. Approved work bounced on a task-file schema (2026-09-29/30)

Eleven reviewer-approved contributions (operator log 2026-09-30; nine by commit `9afd24690`)
bounced in tend's post-merge task validation for filing a child task with `priority: low`,
`normal` or `medium`; one task needed a sixth session. **Why:** only a post-merge validator knew
the rule. **Rule** (Part I §6A.10): the workers' gate runs every post-merge check first (keys,
enums, `id` = file name, known dependencies, no cycles); prompts list allowed values literally.

### F26. A seamcheck timeout read as a clean module (2026-09-30)

On `CFT.ProfiniteCohomology.Deflation` the gate's 1500 s seamcheck produced zero rows, read as
`hidden ours 0`; the module had 26 pre-existing hidden seams (commits `f3b375735`, `f51471988`).
§F4/§F5 again, inside a measurement tool. **Rule:** Part I §6A.10; mechanism in Part II §20.

### F27. A commit to the entrypoint mid-batch bounced a whole batch (2026-09-30)

An operator commit moved `port/cft` while a staging batch validated against the old tip, and
tend bounced every member (operator log 2026-09-30). **Rule:** Part I §6A.10.

### F28. A backgrounded command outlived its tool timeout (2026-09-30)

A `bash` call with a 595 s timeout ran over 40 minutes: a `( … ) &` subshell kept stdout open,
and the tool waits for EOF (operator log 2026-09-30). **Rule:** Part I §6A.6.

### F29. A human-only task dispatched forever (2026-09-30)

Only Edison could decide how 45 modules land (the TopRep ruling, found by
`port-profinitecohomology-l01-2-1`). The decision task `port-ruling-contcohom-toprep` was
"parked" on the last slab finalize, itself downstream of the 33 chunks waiting on the ruling;
tend silently dropped the back edge and kept dispatching it, each time a `blocked` report, an
approval and a re-dispatch (commits `373a7f061`, `89e3cb41e`; operator log 2026-09-30).
**Why:** tend has only `open`/`complete` and removes cycle edges without warning. **Rule** (Part
I §6A.10): depend on a far-off open task *not* downstream of the parked set
(`port-profinitecup-l25-1`), run `tend-task verify`, add a STOP paragraph; unpark by editing
dependencies when the ruling lands (`74a02fb20`).

### F30. A gate that charged a PR for the file's history (2026-09-29/30)

Three times on the first day a worker verified wrapper tags in an already-landed module (tree
green, seams gone), then had to revert them or record them `difficult`:
`port-profinitecohomology-l01-3` (five tags), `port-foundations-p15-payload` (a 2-hour dead end,
14 hidden seams to 0 over 21 modules), `port-foundations-tag-pass-1` (twelve tags, 327 → 282).
**Why:** the gate treated a touched file as wholly the PR's: `sigdiff` compared the
already-cleaned module with `port-source` and reported the cleanup as statement changes; rule 1
charged inherited `attribute [local instance]` lines; rule 2 charged every pre-existing hidden or
unannotated seam, including 24 in `DimensionShift` the baseline never measured (commits
`da118a3d6`, `9b80a6a81`, `03b8c4dba`). **Rule** (Part I §6A.10): a gate judges what the PR adds.
A file that exists at the merge base is specified by the merge base; a declaration
byte-identical to it is inherited; inherited seams and file-level lines are baselined, the
baselines only shrink, and only the operator re-measures them (commit `f51471988`). A verified
fix that the gate blocks is a gate bug: report it, never record it `difficult`.

### F31. A merge-race resolution that dropped, then doubled, a tag (slab 2)

`port-classformations-l02-1-1` took five revisions for one tag. Revision 3 resolved a conflict
in `InflationRestriction.lean` with `git checkout --theirs`: `port/cft`'s file lacked the
`infResComplexHigher` tag the task existed for, and the gate came back `hidden ours 1`.
Revision 4's trial merge failed the build: `port/cft` had meanwhile landed `attribute
[implicit_reducible] shiftUpFunctor` while the worktree kept `@[implicit_reducible]` on the `def`.
`port-profinitecohomology-l02-5` hit the sibling case: two modules each added
`CFT.Foundations.instFintypeOfFiniteLocal`. **Why:** a textual merge sees neither a lost nor a
duplicated attribute, nor a name clash across files. **Rule:** after merging the integration
branch, diff your delta (`git diff port/cft -- <file>`), grep both tag spellings, and build
before reporting (Part II §8 wrapper licence; §21 on local-instance names).

### F32. Deferred verdicts whose owner closed (slab 2)

`restrictedRes` and `tateRes` were `deferred` to `port-profinitecohomology-l01-6-1`, which
closed after tagging `restrictedTateComplexHomologyIso` only. The two verdicts pointed at a
completed task with the tags never landed, and the gate counted them as backed. Found by chance
by `port-profinitecohomology-l02-4` (revision 3), which tagged both. **Why:** `deferred` is a
promise made to another task, and nothing checks it when that task closes. **Rule** (Part I
§6A.10): a task re-verdicts every definition file naming it before it closes, and the slab
finalize lists every `deferred` verdict with its owner's status.

### F33. A graft on the PR head came back as a merge conflict (2026-10-01)

PR #21's `TechDebt.md` was grafted onto its head after the cut, so `main` acquired an edit that
`port/cft` never had; `TechDebt.md` moved on, and the slab-2 head conflicted with `main`. Caught by
`git merge-tree --write-tree main <head>`; fixed by merging `main` into the head in a scratch clone,
resolving to the branch version (main's blob was `port/cft`'s at `12a92adf9`) and pushing from that
clone (a `--shared` clone keeps its new commits in its own object store). The deeper cause was the
cutting convention itself: copying `port/cft`'s *current* `TechDebt.md` onto every PR head let §P4 ship in
PR #23 and left PR #24, the slab-4 PR, with no `TechDebt.md` change at all (Edison, 2026-10-01). Retired.
Rules: a slab PR carries exactly its own head's `TechDebt.md` — the finalize writes the slab's entry
before its tip, so the PR shows its slab's lessons and `main`'s copy moves with every PR; only the
regenerated dashboard files are grafted; run the trial merge before every push of a slab head.

### F34. An `ours` seam behind an uncaptured row reached `main` (slab 5)

`port-cup-l09-1` landed `HomComplexConnecting` with two declared rows whose minimisation failed
(`captured: false`, raw trace naming `homCochainComplexMap`). The gate skips such rows, so it passed,
and PR #22 carried the module to `main` before any slab-level check. In slab 4 all ten such rows had
cleared by measurement, which made "uncaptured = noise" look safe; here the module-wide `attribute
[local irreducible]` compile failed at a `(by exact hY)` that unfolded the definition its
`api-lemma` verdict says to rewrite with (`port-slab-05-finalize`, report §4.2). **Rule:** a chunk
runs the irreducible compile (Part II §20) on every uncaptured row whose raw trace names an `ours`
constant before it reports; a declared one also gets its annotation then, not at the finalize.

### F35. A faster minimiser that changed the verdicts (2026-10-01)

`port-tool-seamcheck-speed` first minimised `ours` constants before upstream ones (ddmin on the
rest) to cut the checker's wall time. On `CFT.ProfiniteCohomology.Deflation` two theorems
(`deflation_thirdIso_naturality_zero`, `…_profinite_zero`) gained `deflationTateZero` in
`needs_ours`: the oracle is **not monotone**, because minimisation checks run under a 200 000
heartbeat cap and a check with every upstream constant allowed timed out where leave-one-out's
smaller set passed. ddmin also lost on checks, since real load-bearing sets are dense (k/n 0.3–0.5).
What landed keeps the old search order (galloping leave-one-out over `s0.toList`) and skips only
rows with no `ours` constant (`--upstream superset`). **Rule:** a change to the checker's search is
accepted only after `dashboard/tools/seamcheck_equiv.py OLD NEW` shows identical `needs_ours` on heavy
modules; split work by dynamic claims, not mod k (one heavy theorem bounds a static slice); a speed-up
that moves one verdict is a regression in rules 2–4, not a trade-off.

### F36. `sigdiff` excused a changed signature through a homonym in another namespace (slab 8)

`port-profinitecohomology-l15-1` made the public local instance `instFintypeOfFiniteLocal` `private` in two landed
`ProfiniteCohomology` modules. `sigdiff a42a65732` passed both as "moved verbatim, same signature, to
CFT/Foundations/Tate.lean": `verbatim_home` compares the *declared* name text and the normalised signature, and
`Foundations/Tate.lean` declares `CFT.Foundations.instFintypeOfFiniteLocal`, a different constant. Harmless here (the
privatisation was the fix for slab 7's import clash), but the same path excuses any removal or change of a declaration
whose short name and signature recur publicly elsewhere — common for local instances and `_mk`/`_apply` lemmas.
**Rule:** in a PR review read every `skipping …` line of `sigdiff`, and check that the destination declares the same
*fully qualified* name (open namespaces included); the exemption should resolve namespaces before it matches
(slab-8 report §7 item 2).

### F37. `difficult` verdicts for definitions that are not seams (slab-9 window)

All six `difficult` verdicts of the window (`port-cup-l22-1-1`, `-1-1-1`: `tateCup`, `tateNegOneClass`,
`shiftUpPairingRight`, `shiftDownPairingLeft`, `negDegSeamPullback`, `negDegSeamLiftCanon`) say in their own `reason` that
the definition is *not* load-bearing: only NOT-CAPTURED rows of `Cup.TateExplicit` name it, and the irreducible test or a
what-if tag changes nothing ("nothing to fix; recorded because uncaptured rows name it"). The ledger's `difficult` count went
9 → 15 with no intrinsic seam behind the new six, and a verdict file is global: the next consumer that really unfolds
`tateCup` finds "difficult" and cites it. The cheap path is already taken once: slab 9's two declared
`TateDeflationRestrictionFinite` rows cite `tateLayerRelabelIso`'s `difficult` (judged on another consumer) while their own
annotations name the cure (follow-up `port-slab-09-followup-1`). **Rule:** a trace constant the irreducible probe clears is
not a seam in that row — record the probe in the task notes, write no verdict for it; `difficult` is for a seam measured as
intrinsic in a named consumer, and its `reason` names that consumer. Before citing a `difficult` verdict, read whose consumer
it judged and try the cure your own annotation names (slab-9 report §5, §7 items 1–2).

### F38. The finalize harvest loses lessons: a 120-line budget and a window that can skip tasks (audit 2026-10-02)

- **What happened.** A bullet-by-bullet audit of all 710 `Lessons:` bullets of the 198 completed tasks against this file
  (20 parallel readers, adversarial re-check of every proposal) found 191 unrecorded: slabs 1–5 harvested per slab with no
  marker and a line budget; slabs 6–9 marked tasks `harvested:` yet dropped 82 of their bullets to the budget; the slab-8
  finalize's window harvest skipped two tasks outright (`port-classformations-l18-1`, `port-cup-l22-1-1-2`), which the
  slab-9 finalize picked up — into the next PR, against the rule that a PR carries its own lessons (§P8).
- **Fix landed.** 182 entries (from 193 proposals, duplicates merged) inserted at their Part I/II sections, each citing its
  task id, identical on the PR-28 head and `port/cft`; §P8 records the audit.
- **Rule.** A finalize's harvest is necessary, not sufficient: (a) it must mark every task completed since the previous
  finalize `harvested:` and list them in its §P section (a task with a `Lessons:` block and no marker is a bug in the
  finalize, not in the task); (b) its line budget is a floor for care, not a ceiling for lessons — a bullet that does not
  fit is merged into an existing one, never dropped; (c) before a slab PR merges, the operator runs the coverage audit
  over the PR's tasks (per-bullet grep with evidence, adversarial re-check) and lands what it finds in that PR.

### F39. A linter fix in a `def` body changed two landed signatures, and sigdiff could not see it (slab 12)

- **What happened.** A landed `ContCochainLayerColim` had turned an unused `haveI : Finite (H' ⧸ U)` into `have` for the
  `haveILetI` linter. In a `def`/`instance` body the `have` stays in the term, so the section's `[CompactSpace H']` became a
  parameter of `isIso_contFiniteLayerCochainInclusion_app` and `contFiniteLayerCochainSystemIso`. The statement *text* was
  unchanged, so sigdiff passed; a slab-12 consumer's port-source statement then failed with `failed to synthesize CompactSpace
  ↥H` (`port-profinitecohomology-l27-1`, fixed at the source by deleting the line; one downstream binder became unused).
- **Rule.** A linter edit in a `def`/`instance` body can change its binder list: delete an unused `have`/`haveI` there, never
  convert it; when a port-source statement fails to synthesize an instance nobody provides, compare `#check @callee` here and
  at `port-source` before adding a binder downstream. sigdiff compares text, not elaborated types (§F36, §21).

### F40. Debt reduction in the port's idle slots: porting first, and reduction is not hiding (Edison, 2026-10-03)

- **The principle (Edison, 2026-10-03).** "If there's a porting job, that's definitely the priority, but if we have extra
  space for other agents, then do debt reduction on `set_option`s and `erw`s on earlier modules — reduction is NOT hide
  the debt." Context: at levels 33–40 the import graph is three chains (ClassFormations, ProfiniteCohomology, ProfiniteCup)
  three to five modules wide, so 3–4 of the orchestrator's 12 worker slots carry the port for about a day and the rest idle.
- **Priority is enforced by the scheduler, not by hand.** Every open `port-*` chunk and finalize task carries
  `priority: high`; debt tasks are `priority: default`, so a chunk that becomes dispatchable always takes the next free
  slot (tend orders ready tasks `max` > `high` > `default`, FIFO within a level). At most 4 debt tasks are open at a time —
  the staging merge gate is serial and a gate run on a 2 kloc module takes 25–45 min; more would slow the chunks.
- **What counts as reduction.** A `set_option … in` or an `erw` is reduced only when the line is gone *and* the proof is
  honest at the standard transparency: fix at the definition (`@[implicit_reducible]` on a transparent wrapper, with its
  `dashboard/definitions/` verdict), an API lemma at the goal's spelling (`_apply`, `_hom`, the restated source lemma) used
  by plain `rw`/`simp`, a `@[simp]` junction lemma, proof restructuring (Part I §13), or — for `maxHeartbeats`/`maxRecDepth`
  — a genuinely cheaper proof. The order of preference is Part I §10's. **"Honest at the standard transparency" is a
  testable claim, not a build result.** A proof restructure only *reduces* debt if the new proof closes at
  **reducible** transparency; if it merely moves the defeq crossing onto a tactic that runs at *default* transparency
  (most commonly `exact`), the flag is gone from the source but the crossing is not — see the `rw→exact` trap in the next
  bullet and §G1.
- **What is hiding, and is rejected.** Swapping the flag for a `change`/`show`-only bridge (the dashboard counts `change` as
  soft debt: that number must not rise); swapping `erw` for a flag or a flag for `erw`; moving a marker onto the definition
  (def-level markers are the §P3 debt); `simp`/`unfold` of our own `def` that the seam checker then reports as a hidden
  `ours` seam; a file-level option; a `sorry`; any statement or hypothesis change (`port_gate_check.py sigdiff port/cft` on
  the module must print `rule 5 OK`); **and the `rw→exact` flag-in-disguise (§G1, 2026-10-11): deleting a
  `respectTransparency` flag that was propping up a `rw`-chain's terminal auto-`rfl` by turning the terminal `rw` into a
  plain `exact <lemma>`. `rw`'s terminal `rfl` runs at *reducible* transparency; a plain `exact` runs at *default*. If the
  `exact` closes only at default — i.e. `with_reducible exact <lemma>` fails and the lemma cannot be merged back into a
  flag-free `rw` — then the `exact` is silently crossing the identical defeq diamond the flag crossed, through an untracked
  mechanism, and the debt scan reports a false win. The honesty test before claiming such a reduction is the 4-variant
  probe: (A) merged `rw`+flag, (B) merged `rw` no flag, (C) `rw`; `with_reducible exact`, (D) `rw`; plain `exact`. A real
  reduction needs C to pass (or B to pass); if only D passes, restore the flag and annotate `upstream`.** **Refinement
  (§G3, 2026-10-13): the hiding shape does NOT require restructuring.** A `backward.*` flag can be an operational *no-op*
  already redundant with a default-transparency terminal `exact` — the proof is **byte-identical** with or without it, so a
  deadtest passes — yet the site still crosses a default-only diamond (here `(moduleCatLeftHomologyData S).H`, a plain-`def`
  `.H` projection that neither `with_reducible` nor `with_implicit` unfolds). **Deleting such a flag under-reports a site
  whose crossing survives at default — the same offence as the `rw→exact` split, with no edit to point at.** So the honesty
  bar is **the flag-free proof closing at `with_reducible`** (Edison 2026-10-13: *"only remove it when it could be merged
  into `rw`"*), applied to *every* removal including byte-identical ones — not "it still builds." The honest retirement is a
  seam that lets the residual close at reducible: either an upstream `@[simp]` carrier-identity `rfl`-lemma, **or — the one
  that actually retired §G3's two flags — tagging the blocking plain-`def` carrier `attribute [local implicit_reducible]
  <def> in` (a Lean-stdlib attribute: implicit transparency on one named def for one decl, strictly weaker than the global
  flag) and folding the terminal lemma into the `rw` chain.** Try the `implicit_reducible` seam before concluding a site is
  irreducibly default — an `exact`/`rw`-only search skips that rung. Absent any such seam, the flag stays as the honest
  marker. The mechanical gate (`check_debt_honesty.py`) now enforces exactly this and reports
  each site's transparency **floor** (reducible ⇒ HONEST, default ⇒ HIDING) rather than trusting a byte-identical build. The two
  mechanical sweeps (§C6, §C19) already removed every flag the compiler did not
  insist on, so every remaining site is load-bearing: a debt task is proof and definition work under the per-definition
  budget (PORT_STANDARD §3), not a sweep.
- **Measured, per task, in the task's notes:** the module's `set_option`/`erw`/`change` counts before and after
  (`python3 dashboard/generate.py` or the `grep -c` of the three patterns), `seamcheck.py` on the module before and after
  (hidden `ours` 0 both times — the gate's baseline-relative count, so also list the module's undeclared rows with a non-empty
  `needs_ours`, §F43; declared count down by the markers removed), `GATE PASS`. Every site that stays gets a reason
  the ledger can hold: an `upstream` annotation naming the Mathlib declaration, or a `construction` annotation whose
  definitions have verdicts — inherited modules (`Foundations.*`, `TateNakayama.*`) carry hundreds of markers with no
  annotation at all, and closing that gap is part of the task even where nothing can be removed.
- **Where the tasks come from.** `tasks/port-debt-<part>-<module>-<n>.yaml`, one module per task (disjoint files, so two
  debt tasks never conflict), chosen by the per-module inventory of landed modules (scoped core flags + `erw`; 2026-10-03:
  793 flags — 542 `respectTransparency`, 59 heartbeat — and 459 `erw` in 252 landed modules; the top ten modules hold a
  quarter of it). Lessons go in the task's `notes:` like any chunk's; the next finalize harvests them.

### F41. The in-run ours-blocked check skipped a seam behind a heartbeat-`DEFAULT-FAIL` row (slab 13)

- **What happened.** `port-slab-12-finalize-1` moved the ours-blocked check into seamcheck, selecting uncaptured rows whose
  recorded `needs` names an `ours` constant. `TateLES.tateProfiniteLES_exact₁` was uncaptured with `default: DEFAULT-FAIL` and
  `needs_ours []`: not selected, and the gate passed it. Probed by hand at 6M it FAILED (648 s): `simp only […,
  tateProfiniteδNeg, …]` had delta-unfolded the def; fixed by `rw` with its equation lemma (slab-13 report §4).
- **Rule.** A heartbeat-`DEFAULT-FAIL` trace is a prefix (§20), so an empty `needs_ours` on such a row proves nothing: probe every
  uncaptured `DEFAULT-FAIL` row of an undeclared theorem until `port-slab-13-finalize-1` selects them in seamcheck, and treat a
  `simp only [<our def>]` in such a proof as the first suspect.

### F42. The worker's seamcheck and the orchestrator's measured different things (slab-14 window)

- **What happened.** Since `52583283e` a `--cache none` gate (orchestrator, staging) runs `--upstream superset-ours`; a worker's gate
  (`cache=auto`) runs `min`. `port-debt-profinitecohomology-corlayercoefftransportdelta-1-1` passed its own gate and bounced on the
  orchestrator's: one block-all-ours check of `transportTailCoeffL_hom_mk` ran out of budget, so the row named every `ours` of its
  unminimised 78-constant set, and two `difficult` verdicts now record definitions a local-irreducible compile proves not load-bearing.
  The slab-14 finalize met the same over-report on three PR-window rows (`min`: clean; report §3). The same task found a gate hole by
  hand: a heartbeat marker that was a theorem's only declaration, removed from *above* its unchanged text, leaves the theorem
  "inherited", so its now-hidden `ours` row is never judged.
- **Rule.** Before reporting, run the gate as the orchestrator does (`PORT_GATE_SEAM_CACHE=none bash scripts/port-gate.sh`) when your
  module has ours-bearing FAIL rows. A superset row is evidence of nothing: decide it by `min` or a local-irreducible compile, and
  write a verdict only for a definition that is load-bearing. After removing a marker, read that theorem's row: `declared: false` with
  a non-empty `needs_ours` is a seam to re-declare (PORT_STANDARD rule 6). Tool fix: `port-slab-14-finalize-1`. Slab-15 window:
  remove an `HB-TIMEOUT`-at-400k seam rather than declare it — on the orchestrator's run a FAILing 40M re-check triggers
  `.default`, superset and ours checks at 40M (up to ~30 min each) and blew the 3600 s module timeout that the worker's gate
  passed (`port-profinitecohomology-l40-1`; replicate with `--timeout 7200`, and never two gates in one worktree).

### F43. A debt task reported "hidden ours 0" over a module with a decided hidden `ours` seam (slab-16 window)

- **What happened.** `port-debt-foundations-completeresolutioncomparisonexplicit-1` recorded "hidden ours = 0 in the gate both
  times (module's pre-existing hidden rows are baseline)" and closed. The slab-16 finalize's window run of the same module
  (`--upstream superset-ours --uncaptured-ours-check-units 1000000`) found `fNegMid_hom_single_mem` uncaptured with
  `blockours: FAIL` (47 ms; a `change` across `fNegMid`'s `Rep.ofHom` body) and two captured hidden rows on the same two
  definitions, none of them with a verdict. All three are text-identical to the 2026-08-16 Foundations baseline, so neither
  gate run judged them; the 8 window modules carry 33 such undeclared rows (superset, over-reported, report-16 §4).
- **Rule.** The gate's `hidden ours` is a *change* measure; a debt task's inventory is the module's own rows. Before and after,
  list every undeclared row with a non-empty `needs_ours` from the seamcheck JSON (not the gate line), decide the uncaptured
  ones by their `blockours` column, and treat the cheap ones (a `change`/`simp only [def]` across our definition) as the task's
  first targets; a finalize that meets a decided one files a non-blocking follow-up (`port-slab-16-followup-1`).

### F44. A captured declared `ours` seam landed with no verdict file, on the gate's inline-attempt fallback (slab 17)

- **What happened.** `FiniteReciprocity.Inflation.zmodToQModZ_invTop_eq` is declared, captured, `needs_ours [invTop]`. Its
  annotation carried an inline `tried` entry (a `--assume invTop` what-if: still FAIL) and deferred the attempt to
  `port-finitereciprocity-l48-1-1`, which closed without writing the verdict; round 3 of `-l49-1` re-pointed it to a new open
  task. `port_gate_check.py seams` accepts an inline `tried` with outcome + evidence as a complete attempt, so both chunk gates
  and the slab gate printed `rules 2-4 OK`; only the finalize's ledger scan (`dashboard/definitions/`) caught it.
- **Rule.** A what-if is not an attempt and an inline record is not a verdict. Next time a chunk cannot spend a definition's
  attempt, it writes `dashboard/definitions/<def>.json` (`difficult` with the pasted error, or a fix verified and `deferred` to
  a named task) — or lands the row blocked on that task. A finalize treats inline-only rows as missing and depends on the
  owning task rather than filing a twin (`port-slab-17-finalize` → `port-debt-finitereciprocity-invtop-1`).
- **Resolution** (`port-debt-finitereciprocity-invtop-1`). `invTop` ended in `hcard ▸ AddEquiv.refl _`; next time a definition ends
  in such a cardinality cast, rebuild it on Mathlib's congr equiv (`ZMod.ringEquivCongr h`, `finCongr`): consumers peel it with
  `subst` + `ZMod.ringEquivCongr_refl_apply`, and an rfl `_apply` lemma clears the row (`needs_ours [invTop]` → OK).

### F45. `difficult` verdicts that cite the `toIntModule`/`hV2` diamond as intrinsic (slab 18)

- **What happened.** `port-classformations-l50-2` recorded `homReducedCoeffMap` and `coeffTransportMor` as `difficult`: the
  consumer's elementwise proof died at `LinearMap.ext` ("synthesized AddCommGroup.toIntModule … inferred …hV2") and the
  all-`DFunLike.ext` variant on the internal-hom carrier (no `DFunLike` instance). Review rejected it; round 1 passed the
  instances explicitly (`@LinearMap.ext ℤ ℤ _ _ _ _ _ _ (Rep.hV2 _) (Rep.hV2 _) …`, §16's diamond entry) and both became
  `api-lemma`, the marker gone. Two standing verdicts cite exactly those two errors as the obstruction —
  `homLayerCoeffReductionIso` (`-l49-3`) and, written after l50-2's fix, `genuineResIhomFixedIso` (`-l57-1`); the slab-18
  finalize filed `port-slab-18-followup-1` to re-spend them.
- **Rule.** An instance-diamond error is evidence about the tactic, not about the definition. Next time, before writing
  `difficult` on it, try the explicit-instance `ext` idiom and paste *its* error; a finalize that sees a `difficult` reason
  refuted by a later chunk's idiom files a re-try task (non-blocking: the record is complete, its conclusion is stale).

## P. The cft → CFT_clean port (2026-09-29 →)

The port moves `cft`'s 1090 other modules (`port-source` = cft `main` at `79bc17893`, same Lean
and Mathlib) into this repository in import order, each held to `PORT_STANDARD.md`. Tend runs it
as slabs of level-ordered chunks, each ending in a finalize task and a PR from `port/slab-NN`
merged into `main` with a merge commit, so `port/cft` stays an ancestor. Slab 1 is PR #21.

### P1. Slab 1 — 63 modules, hidden ours 0 (2026-09-30)

- **Scope and result.** 17 chunk tasks (one emptied by a re-level) with children, plus the
  Foundations payload, tag-pass and continuous-cochain API tasks, landed 63 modules (PR: 125
  files, 88 new against `port-source`, 37 pre-existing against `main`). Over 64 modules and 451
  theorems (`tasks/sources/slab-01-report.md` §6–§8, base `main`): `hidden ours 0`; `declared
  ours 6`, all annotated with complete verdicts; 12 `erw` kept, each with its `rw` failure at the
  site; one ≈180-line proof (`exists_section_lift_local`) flagged for a second opinion; 330
  verdicts (302 `tagged`, 16 `deferred`, 7 `api-lemma`, 4 `difficult`); 10 new map rows.
- **Cost.** The first 12 h cost $860 for 106 of 464 tasks and 83 of 1089 planned modules: ≈$9.6
  per module, $0.73 per KB of source; reviewers 30%, merge races 20% (§F24), cache reads 44%.
  Repricing the same tokens at Opus 5.5 rates cut 37–38%, so both roles moved to Opus 5.5
  (operator log 2026-09-30).
- **The finalize's one Lean change.** Against the PR base `main` instead of the chunk merge
  bases, the slab had one hidden `ours` seam (`freeTensorHomDuality_naturality` on
  `ihomPrecomp`), missed at chunk level because `erw`/`change` then counted as declarations.
  Run the slab-level check against the PR base.
- **The ledger corrects itself only if its records are honest.** Two false blockers were
  retracted after a reviewer challenge, and a "transparent wrapper" verdict whose fix conceded an
  `Exists.choose` was rewritten as `api-lemma`. Keep retracted dead ends as `tried` entries so
  nobody repeats them.

### P2. Slab 2 — 49 modules; the gate's `hidden ours 0` stops at captured rows (2026-09-30)

- **Scope and result.** 13 chunk tasks and 8 children landed 49 modules (31 had already gone out
  in PR #21); the PR diff is 57 Lean files, 15 of them early level-3+ modules. Slab-level run
  (`seamcheck.py --cache none --jobs 8` over the 49, then `PORT_GATE_BASE=57b9180c8
  port_gate_check.py seams`, `tasks/sources/slab-02-report.md` §1): 542 theorems, `hidden ours
  0; declared ours 1`, gate and full build green, 0 warnings, 206 verdicts naming slab-2 tasks
  (189 `tagged`, 16 `api-lemma`, 1 `deferred`, no `difficult`). Six reshaped `TopRep` modules
  print 76 statements for review; 3 map rows, all for the dotted-spelling trap (§21).
- **What the gate does not see.** 19 rows are `captured: false`, and `cmd_seams` skips them
  outright; 10 have `CFT.*` constants in their trace, 9 of those cite definitions with no
  verdict (`HomologyRestrictionShapiroDesc` 7 rows, 3 declared without annotation;
  `TateNegOneShapiroReadOff.readOffChainMap_negOne_eval`; `Cup.termIso_d_seam`, slab 1's
  classifier-change casualty again). The `internalName` filter skips 75 of 557 theorems
  (`_eq_` and `private`). Filed `port-slab-02-fix-1..3` and the tool task
  `port-slab-02-finalize-1`. **Next time**, read the uncaptured rows and `checked` counts at the
  slab level; a gate pass certifies only what the checker measured.
- **Re-measured with the corrected checker** (session 2, same day, `seamcheck.py --cache none
  --jobs 10` over the 49 + `CompleteResolutionSeam`, 37 min; report §1, §4): 584 theorems;
  worker gate OK, but `PORT_GATE_BASE=57b9180c8` fails on two declared rows the worker base
  exempts as byte-identical to `port/cft`; 6 inherited rows newly `ours` (`fix-4`, `fix-5`).
  **Next time**, run the slab-level seams check against `git merge-base main HEAD`. Final (session
  3, same command, 37 min): 585 theorems, `hidden ours 0; declared ours 2` against both bases.
- **Cost in sessions** (task notes): `port-classformations-l02-1-1` took five revisions for one
  tag (§F31); two chunks bounced on a missing `Lessons:` block, two on an out-of-enum
  `priority` (`low`, `normal`: §F25); a parent whose children had landed closed in one
  verify pass (~8 s of gate on a cached tree). Seamcheck dominates wall time (§20).
- **Tags in landed modules are routine now.** 48 tag lines in 23 pre-existing files, plus 35 in
  `InflationRestriction.lean` (PR #21); the cheaper route every time the defining module was
  baselined. Where it was not, the tag waited (§8, "Tags come in families").

### P3. Slab 3 — 49 modules, closed in one finalize session with no fix task (2026-09-30)

- **Scope and result.** 17 chunk tasks (two FiniteReciprocity chunks emptied: six of the 55
  listed modules import a part aggregator and were re-levelled to 47–49, §21) and two
  children landed 49 modules, 44 of them new in the PR (203 Lean files at `ff2dfd5e6`, the
  whole branch). Slab-level run (`seamcheck.py --cache none --jobs 12` over the 49, then
  `port_gate_check.py seams` with `PORT_GATE_BASE=port/cft` and `=57b9180c8`;
  `tasks/sources/slab-03-report.md` §1): 319 theorems, `hidden ours 0; declared ours 1` on both
  bases, the declared row on slab 1's `difficult` `CompleteResolution.homologyIsoOp` pair;
  111 verdicts naming slab-3 tasks (96 `tagged`, 11 `api-lemma`, 4 `restructured`, none
  `difficult` or `deferred`); 2 map rows (spelling rows again, §21); 0 warnings.
- **Why no fix task this time.** Every chunk ran the checker slab 2 had corrected (private
  and `_eq_` theorems measured, `ours` by declaring module), and 29 of the 96 tags went into 16
  landed modules (§8, "Tags come in families"). The 4 uncaptured `ours` rows cleared by hand:
  one re-minimised under raised `maxRecDepth` to a Mathlib-only set, three inherited from
  PR #21 (report §4.1).
- **What the checker missed.** A `respectTransparency` marker on a `def`
  (`tateNormSnakeInputHom`) had no annotation; seamcheck checks Prop-typed constants only.
  Load-bearing by a removal test; annotated by the finalize (§20). **Next time**, list the
  slab's `set_option … in` lines attached to `def`s and check each has an annotation.
- **Cost.** Slab seamcheck 7 min (vs 37 for slab 2's 20.8 kloc); the finalize took one session.
  The PR-view warning check read the 203 files' stored lake `.trace` logs (none has a `warning`
  entry), so it needs no rebuild (`.lake/pr-checks.sh`, report §10).
- **Where the lessons went.** Part II §8 (rfl lemmas in the consumer's spelling; the tag exposes
  the body; dead ladders), §10 (`πᵢ.map`), §20 (def-level blind spot, stale `.olean`,
  convention check, cost), §21 (`TopRep` idioms, spelling rows); sources: the `Lessons:` blocks
  of `port-classformations-l03-1`, `-l03-2`, `-l04-1`, `port-cup-l03-1`, `-l04-1`,
  `port-profinitecohomology-l03-1` … `-l04-2` and `-l04-1-{1,2}`.

### P4. Port slab 4 — 76 modules, no `ours` seam left once the uncaptured rows were measured (2026-10-01)

- **Scope and result.** 23 chunk tasks (levels 5–7) and two children landed all 76 listed
  modules (26.2 kloc), all new in the PR (230 Lean files at `156015e21`). Slab-level run
  (`seamcheck.py --cache none --jobs 12` over the 76, then `port_gate_check.py seams` with
  `PORT_GATE_BASE=port/cft` and `=57b9180c8`; `tasks/sources/slab-04-report.md` §1): 659
  theorems, `hidden ours 0; declared ours 0` on both bases, 16 declared rows all annotated; 136
  verdicts naming slab-4 tasks (108 `tagged`, 28 `api-lemma`), 29 of them for 13 landed modules;
  no map row; 0 warnings; 13 reshaped `TopRep` modules print 47 statements.
- **The uncaptured rows are where the work is.** 17 rows are `captured: false`, 10 with `ours`
  constants in the raw trace. All 10 cleared by measurement (report §4.1): six `DiagonalComposite`
  rows re-minimised under `maxRecDepth 20000` to Mathlib-only sets; four modules compiled clean
  with the trace's `ours` constants made `local irreducible` (Part II §20), which also cleared
  three verdict-less Foundations/ProfiniteCohomology definitions in a declared row. Five
  heartbeat-`DEFAULT-FAIL` rows with no `ours` constant stay unmeasured: their raw trace is a
  prefix. **Next time**, run the module-wide irreducible compile as soon as an uncaptured row
  names an `ours` constant; it is cheaper than any re-measurement.
- **What the chunks missed.** A `maxRecDepth 8000` marker on an uncaptured row
  (`DiagonalMixedRHS.tensorRightDiff_single`) had no annotation: the gate asks only for captured
  `ours` rows. Annotated `elab-depth` by the finalize. Eight `set_option linter.unusedVariables
  false in` over slabs 3–4 contradict §12/§21 and are listed for Edison.
- **Cost.** Slab seamcheck 16.5 min (vs 7 for slab 3's 12.5 kloc), the tail three reshaped modules
  of 11–15 min each; the finalize took one session. The chunks' most repeated lessons were the
  `Fintype.ofFinite` replacement and its `omit` cascade (10 chunks), `rw` over `simp`/`unfold` with
  equation and rfl lemmas (5), and seamcheck wall time (5).
- **Where the lessons went.** Part I §6A.6 (`( nohup … & )` dies with the call); Part II §8
  (predicate defs, type synonyms, `api-lemma` checks, `Functor.comp` objects), §10 (tag before
  sweep), §12 (`omit` script trap), §13 (port shrinks), §20 (irreducible test, equation lemmas,
  cost), §21 (reshape triggers, `TopRep` limits, `Fintype.ofFinite`, unused binders). Sources: the
  `Lessons:` blocks of the 23 chunks and `port-profinitecohomology-l05-2-1`, `-l06-2-1`.
- **What cutting the slab-4 PR taught (PR #24, 2026-10-01; operator).** *A slab PR is not the slab.* Only 11
  of the 76 slab-4 modules were new to `main` in PR #24 (6 added, 5 edited); 70 had shipped in PRs #22–#23
  because their chunks landed before those cuts, while 26 slab-5 and 4 slab-6 modules rode along, each through
  its own contribution gate but before its slab's finalize. Three slab-4 modules were edited by later chunks
  after the finalize's measurement (`DoubleCosetIndex`, `TateLESDefs`, `RestrictionLimit`). So the PR itself is
  now checked as a unit: `prcheck.sh <head> <main>` measures every Lean file of the PR diff at the head with the
  corrected checker (`--cache none`, 24 jobs, ~15 min for 47 files: 434 theorems, hidden `ours` 0, declared 0
  against `main` and against `port/cft`) and refuses to push on a rules 2–4 failure; it is a standing step of
  `cut-stable-pr.sh`. Its blind spot is the gate's: the 9 uncaptured rows with `ours` constants in two early
  slab-5 modules were judged only by slab 5's finalize, which found one real seam behind them (§F34) — a PR
  that carries early chunks carries that risk until their finalize runs. **Next time**, read the `prcheck`
  uncaptured list before merging a PR, and let the next finalize close before merging if it names `ours`
  constants in modules of that PR. The Lean-identical graft of regenerated dashboard files stays the only
  change a PR head gets; copying the branch's current `TechDebt.md` onto heads is retired (§F33).

### P5. Port slab 5 — 72 modules; one `ours` seam behind an uncaptured row, fixed by the finalize (2026-10-01)

- **Scope and result.** 18 chunk tasks (levels 8–9) and three children landed 72 of the 75 listed
  modules (24.1 kloc; three re-levelled to 48–49, aggregator imports, §21). 17 of them, Cup level
  8–9 modules, had already reached `main` inside PR #22 unmeasured. Slab-level run
  (`seamcheck.py --cache none --jobs 12` over the 72, then `port_gate_check.py seams` with
  `PORT_GATE_BASE=port/cft` and `=bc3127497`; `tasks/sources/slab-05-report.md` §1): 553
  theorems, `hidden ours 0; declared ours 6` on both bases; 126 verdicts naming slab-5 tasks
  (82 `tagged`, 40 `api-lemma`, 3 `restructured`, 1 `difficult`: `tateLayerRelabelIso`, whose
  seam sits in a landed module's hypothesis); 2 map rows (one an identity row for a homonym the
  port itself created, §21); 7 reshaped modules print 24 statements; 0 warnings.
- **What the finalize changed.** One of 12 uncaptured `ours` rows was a real seam
  (`HomComplexConnecting.linearYonedaCupHomology_delta_left`/`…_homComplexδ_right`: `by exact
  hY` unfolded `homCochainComplexMap`, verdict `api-lemma`); fixed with the API lemma (§F34).
  Seven markers had no annotation: a def-level `.types` marker (`cyclesCup`, slab 3's blind spot
  again), three uncaptured declared rows, and three captured rows whose `L` holds non-convention
  Mathlib constants (`upstream`, which the gate never asks for). One `deferred` verdict whose
  owner had closed with the fix landed was re-verdicted (§F32's check, run as listed).
- **Cost.** Slab seamcheck 24 min (vs 16.5 for slab 4's 26.2 kloc); the tail was four modules
  with large default unfold sets (`HomologyIndIsoCoinf` ≈25 min in its chunk, `ResSylow`,
  `DiagonalChainPlusMinusBoundary`, `ContinuousInflationDelta`). The module-wide `local
  irreducible` probe took ~5 s per module and judged the 9 unannotated uncaptured `ours` rows in one round.
  The finalize took one session.
- **What the chunks taught.** The biggest shrinks of the port so far came from changing the
  *shape* of a transport proof, not from tags (§13): element-level `eqToHom` transport (179 → 15,
  173 → 19 lines) and bound-arity frame lemmas closed by `subst` (177 → 34). Most repeated lessons:
  test inherited `set_option … in` lines one by one (7 chunks; 3 of 13 to 8 of 16 dead), seamcheck
  wall time (8), the `omit` cascade (4, §12), `pkill -f` killing the tool's shell (2, Part I §4).
- **Where the lessons went.** §F34; Part II §8 (rfl ladders name the missing lemma; tags do not
  help keyed matching), §13 (transport shapes), §20 (def markers, upstream annotations, cost),
  §21 (homonyms; the unused-binder count). Sources: the `Lessons:` blocks of the 18 chunks and
  `port-cup-l08-1-1`, `-l08-1-1-1`, `-l09-1-1`.

### P6. Port slab 6 — 51 modules; three `ours` seams behind uncaptured rows of modules already on `main`, fixed by the finalize (2026-10-01)

- **Scope and result.** 13 chunk tasks (levels 10–11) and three children landed all 51 listed modules
  (28.3 kloc); 16 had reached `main` inside PR #25 unmeasured. Slab-level run (`seamcheck.py --cache none
  --jobs 8` over the 51, `MixedTargetCocone` re-run alone at `--timeout 5400`, then `port_gate_check.py
  seams` with `PORT_GATE_BASE=port/cft` and `=99abcf8b2`; `tasks/sources/slab-06-report.md` §1):
  662 theorems (3 `hb_timeout`), `hidden ours 0; declared ours 5` on both bases; 135 verdicts naming slab-6 tasks (116 `tagged`, 17 `api-lemma`, 2 `restructured`, none
  `difficult`/`deferred`; ledger-wide `deferred` 0); 2 map rows; 5 reshaped modules print 22 statements; 0 warnings.
- **What the finalize changed.** 25 uncaptured rows named `ours` constants; the module-wide irreducible
  probe failed in two modules already on `main`: `TateConnectingCochain` (`homCochainMap` ×2, whose
  verdict had called those rows "only unminimised partial sets") and `TateNegTwoFirstFactor` (`x.2 g s` on
  `Rep.EquivariantValueFun`). Fixed with each verdict's API lemma (report §4.2). §F34's rule postdates both
  chunks; **next time** a chunk that closed before a new rule is re-probed by the next finalize, not trusted.
  Two transparency markers were dead (a def-level one, an in-proof `rw` one), listed, not deleted.
- **Cost.** Slab seamcheck: 50 modules in 16 min at `--jobs 8` with the galloping minimiser (§20), then
  `MixedTargetCocone` alone 30 min after timing out at the default 1500 s (3 `hb_timeout` rows, unmeasured). Probes 6–50 s per module.
  The finalize took one session.
- **What the chunks taught.** `rw (transparency := .implicit)` as the seam-free bridge (Part II §8, three
  chunks); `simp only [rfl lemma]` re-learned by three chunks (§20); batch marker-deadness compiles (§20);
  measure theorem counts and proof lengths right after copying and split a > 2000-line module into a child
  before cleaning it (`port-classformations-l10-1`, `port-cup-l10-1`); `pkill -f` cost a session (Part I §4).
- **Where the lessons went.** §F35 (the checker-speed task); Part I §4 (`pkill` under tend), Part II §8
  (`rw (transparency := .implicit)`, `Rep.liftHomOfSurj`), §12 (`unusedDecidableInType` placement), §13
  (slab-6 shrinks), §20 (`fin_cases`/`aesop_cat` shapes, `hb_timeout`, batch deadness, verdicts for the
  before-run, minimiser cost), §21 (whole-application rows, `git log -S`, `linter.defProp`, `sigcheck` for a
  dropped instance). Sources: the `Lessons:` blocks of the 13 chunks and `port-classformations-l10-1-1`,
  `port-cup-l10-1-1`, `-l10-1-1-1`, and of the PR window's later-slab chunks `port-cup-l12-1` … `-l20-1`,
  `port-cyclic-l20-1`, `-l20-1-1`, `-l21-1`, `port-profinitecup-l16-1`, `port-triviality-l20-1`,
  `port-classformations-l09-1-1`, `port-ledger-hygiene-1`, `port-tool-seamcheck-speed`.

### P7. Port slab 7 — 59 modules, clean at slab level with no Lean change; the uncaptured rows held no seam (2026-10-01)

- **Scope and result.** 13 chunk tasks (levels 12–13) and one child landed all 59 listed modules (21.2 kloc); 39 had
  reached `main` inside PRs #25–#26 unmeasured, 8 of them edited again since. Slab-level run (`seamcheck.py --cache none
  --jobs 8 --timeout 5400` over the 59, then `port_gate_check.py seams` with `PORT_GATE_BASE=port/cft` and `=a42a65732`;
  `tasks/sources/slab-07-report.md` §1): 513 theorems, 0 `hb_timeout`, `hidden ours 0; declared ours 0` on both bases; 98
  verdicts naming slab-7 tasks (68 `tagged`, 29 `api-lemma`, 1 `restructured`, none `difficult`/`deferred`; ledger-wide
  `deferred` 0); 1 map row (a half-qualified spelling, §21); 1 reshaped module prints 8 statements; 0 warnings over the
  PR's 120 files (88 new, 68 of them later-slab modules).
- **The uncaptured rows, measured.** 6 rows `captured: false`; the §F34 probe (Part II §20) judged all of them in four
  10–25 s compiles: two declared `construction` rows naming the same four `api-lemma` isos split — one honest (the probe
  fails at an `erw`), one over-stated (clean, as slab 6's twin row was) — and two heartbeat `DEFAULT-FAIL` rows whose
  prefix trace named nothing of ours were cleared by making the three semireducible `ours` defs of their proof terms
  irreducible above each theorem (list them with `getUsedConstants` + `getReducibilityStatus`, ~3 s). **Next time**, probe
  a `DEFAULT-FAIL` row's proof-term `ours` defs, not its trace: the trace is a prefix.
- **What the check found besides.** One dead `respectTransparency` marker on a theorem whose row is OK
  (`restrictedNormSnakeδ_naturality_QLegTransport`); and a latent clash: six landed modules declare a non-private local
  `instFintypeOfFiniteLocal`, two of them collide on import (report §7 item 11; §21's module-specific-name rule, unapplied).
- **Cost.** Slab seamcheck 9 min for 59 modules / 21.2 kloc at `--jobs 8` (vs 16 + 30 min for slab 6), no module near the
  timeout. The finalize took one session, no fix task.
- **What the chunks taught.** Most repeated: the subtype-membership `rw … at z.2` motive trap (5 chunks, §8), tag-then-strip
  markers in one build (7, §8), UN/FlexibleFamily twin verdicts (4, §8), `simp only [rfl lemma]` charged again (4, §20), the
  `omit` cascade (6, §12, nothing new), codepoint line widths (4, already Part I §3).
- **Where the lessons went.** Part II §8 (subtype membership, twins and diagram layers, tag-then-strip and deep-tag cost,
  `attribute [local reducible]` → tag + `rw (transparency := .implicit)`, statements typed through `obj`), §13 (slab-7 shrinks),
  §16 (two ℤ-actions, `Eq.mpr` defs), §20 (`source_markers` docstring trap, `-DmaxSynthPendingDepth`, `--assume` on uncaptured
  rows, `unfold`/recursive defs, the `rfl-api` regex), §21 (`Fintype` for Mathlib's Tate API). Sources: the `Lessons:` blocks of
  `port-classformations-l12-1` … `-l12-4`, `-l13-1` … `-l13-5`, `-l13-2-1`, `port-profinitecohomology-l12-1`, `-l13-1`, and of
  the PR window's later-slab chunks `port-classformations-l14-1` … `-l14-4`, `-l15-1` … `-l15-5`, `-l16-1` … `-l16-3`, `-l17-2`,
  `-l17-2-1`, `port-cup-l21-1`, `port-profinitecup-l17-1`, `port-tatenakayama-l21-1`, `-l22-1`.
- **What cutting the slab-7 PR taught (PR #27, 2026-10-01/02; operator).** *An unmeasured row is not a clean row: two
  kinds of them hid real `ours` seams that every gate had passed.* (1) The PR-level check at the first head (134 files,
  1489 theorems, hidden 0, declared 17) reported one `hb-timeout` row, `TateNakayama.Duality::phi0KerCompare_hom_seam_negOneClass`
  (a slab-10 module landed early, so no finalize had measured it); the gate counts such rows without judging them. A targeted
  probe — the checker's template rendered with `units := 4000000`, a name filter, no minimisation, one `.implicit` check with
  s0 minus every `CFT.*` constant allowed and one with all of s0 — answered `upstream-only-allowed:FAIL all-s0-allowed:OK` in
  40 s: the stored term needed `tateCohomologyNegOneIsoKerNorm` / `tateNegOneClass`. Fix task `port-slab-10-fix-1` (one worker
  session) repointed the consumers through `tateNegOneClass_eq` and the `negSeam*` equation lemmas and tagged the wrapper.
  (2) The same probe run over the re-cut head's 23 *uncaptured* rows naming `ours` constants (8 modules, 10 lean processes in
  parallel, 6 s–42 min each) found 15 declared rows (allowed), 4 hidden rows clean, 2 hidden rows in a module already on `main`
  with unchanged theorems (baseline), and **2 hidden rows that are seams**:
  `ClassFormations.RestrictedNormSnakeDeltaTransport::restrictedNorm{Ker,Coker}Bridge_a'_conj` (slab 8, chunk
  `port-classformations-l16-4`): with the `CFT.*` constants of s0 blocked the stored terms fail with an application-type
  mismatch at the final `exact congrArg … (Category.id_comp _)`, at 4M and 40M heartbeats alike; a leave-one-out over the five
  `CFT.*` constants of s0 (28 min at 40M) names exactly one load-bearing definition for both rows, `restrictedInvCoeffNormRow'`.
  **The slab-8 finalize had recorded both rows clean** on the chunk's module-wide `attribute [local irreducible]` compile — that
  compile measures the *re-elaboration*, which finds another path; the gate's definition of a seam is the `.implicit` re-typecheck
  of the *stored term* (§20), and the two can disagree. The cause (fix task `port-slab-08-fix-1`, one session, proof-only): the
  proofs ended with `simp only [eqToHom_refl, restrictedTateδ_presReconcile_τ₁']` — `simp` uses an `rfl` lemma *definitionally*,
  so the stored cast still unfolds `restrictedInvCoeffNormRow'`; `rw [restrictedTateδ_presReconcile_τ₁']` before the `exact`
  carries the equation in the term (verdict `api-lemma`; a tag would still have left Mathlib's `ShortComplex.homMk` to unfold).
  (3) Both fixes landed on `port/cft` behind the slab-8 finalize, so a re-cut at the tip would have made PR #27 a two-slab PR;
  each was instead brought onto the slab-7 head by plumbing, byte-identical to its `port/cft` files (every lemma used already
  existed there; no other task had touched the modules), and the PR re-cut and re-checked there (second head: 135 files, 1571
  theorems, hidden 0, declared 16, `hb-timeout` 0; CI green; the final head adds the proof-only fix, re-checked the same way —
  PR #27's body has the rows). **Next time**: (a) an `hb-timeout` count ≠ 0 or an uncaptured row with `ours` constants in a
  module no finalize has judged blocks the PR until the targeted probe clears it (`/tmp/hbprobe7c.py`, `7d` for error text, `7e`
  for leave-one-out — they belong in `dashboard/tools/`); (b) the module-wide irreducible compile is evidence for a chunk, not a
  verdict for an uncaptured row — a finalize judges those rows with the stored-term probe; (c) `simp only [h]` with an `rfl` lemma
  `h` about one of our definitions is a seam in disguise — use `rw [h]`; (d) a fix for a held PR that lands behind a later
  finalize is cherry-picked onto the PR head, never used to widen the PR; (e) the gate's silence on `hb-timeout` rows was raised
  with Edison on 2026-10-01 — his ruling becomes a Part III entry.

### P8. Port slab 8 — 52 modules; clean at slab level with no Lean change, every uncaptured `ours` row probed clean (2026-10-01)

- **Scope and result.** 13 chunk tasks (levels 14–15) landed all 52 listed modules (17.8 kloc; the task title said 50):
  only 2 were on `main`, 40 had landed early inside the slab-7 window and 10 after it. Slab-level run (`seamcheck.py
  --cache none --jobs 8 --timeout 5400` over the 52, then `port_gate_check.py seams` with `PORT_GATE_BASE=port/cft` and
  `=a42a65732`; `tasks/sources/slab-08-report.md` §1): 375 theorems, 0 `hb_timeout`, `hidden ours 0; declared ours 1` on
  both bases (the declared row cites an `api-lemma` verdict); 67 verdicts naming slab-8 chunks (48 `tagged`, 19
  `api-lemma`, none `difficult`/`deferred`); 3 identity/pin map rows in the window; 0 warnings over the PR's 141 files
  besides the licensed `CorLayerCoeffTransport` sorry (operator-accepted, fill task `sorry-cor-layer-coeff-transport` open).
- **The uncaptured rows, measured.** 12 rows `captured: false`, 5 naming `ours` constants. One chunk-listed row
  (`coinvBridge`, `-l15-5`) had never been probed; with three others it came out clean in four 4–15 s irreducible compiles
  (report §4.1). The declared `construction` row `deflationTateNeg_desc` is clean too, and failing identically without its
  marker with or without the attribute — the third over-stated `construction` annotation in three slabs. **Next time**, a
  chunk that lists an uncaptured `ours` row — or removes a proof's markers and leaves its row `captured: false`, the §P10
  case — runs the §F34 probe itself; and test a `construction` annotation by removing the
  marker *without* the irreducible attribute: the same failure means the cause is Mathlib's.
- **What the check found besides.** `sigdiff`'s verbatim-move exemption matched a homonym in another namespace (§F36);
  three non-private `instFintypeOfFiniteLocal` share `CFT.ProfiniteCohomology` (Part II §21).
- **Cost.** Slab seamcheck 7 min for 52 modules / 17.8 kloc at `--jobs 8`; probes ≈ 1 min in all. One finalize session.
- **What the chunks taught.** Delete port-source markers first (again, two chunks); `git grep` a module's names in `CFT/`
  before porting (two identity rows); per-module `Fintype` instances push `rfl` API lemmas into the defining module;
  `congr 1`, `obtain ⟨c, rfl⟩ := mk_surjective` and `OrderDual` carriers hide seams; `OpenNormalSubgroup G` has no
  `OrderTop` (`Finset.inf` fails: split on `isEmpty_or_nonempty`, use `Finset.inf'`, `port-profinitecohomology-l14-1`).
- **Where the lessons went.** Part II §8 (NOT-A-PI via `mk_surjective`, `OrderDual` carriers, terminal `congr 1`,
  `types_comp_apply` respelling, `Cone` literals), §12 (`omit` → `variable` line), §20 (tactic-level probe and `obtain`,
  batch marker deletion, the bite check by `isDefEq`, `SeamCheck.run` on heartbeat-uncaptured rows, a `difficult` verdict is
  per consumer), §21 (grep names before porting; `Fintype` instances: private, `rfl` lemmas at the definition), §F36.
  Sources: the `Lessons:` blocks of `port-profinitecohomology-l14-1`, `-l15-1` (slab 8) and of the window's later-slab chunks
  `port-classformations-l16-4`, `-l17-1`, `-l17-3`; slab 8's other eleven chunks were harvested by slabs 6–7.
- **Correction, and what cutting the slab-8 PR taught (PR #28, 2026-10-02; operator).** *The two uncaptured rows this
  section calls clean were seams.* Report §4.1 records `RestrictedNormSnakeDeltaTransport::restrictedNorm{Ker,Coker}Bridge_a'_conj`
  as **clean**, "probed by the chunk, module-wide, not re-run" — the chunk's module-wide `attribute [local irreducible]` compile. The
  operator's stored-term probe at PR #27 (§P7 addendum; §20) failed both rows with every `CFT.*` constant of the recorded default set
  blocked and passed with them allowed, at 4M and 40M heartbeats, with an `ARG` mismatch, not a timeout; a leave-one-out named one
  load-bearing definition for both, `restrictedInvCoeffNormRow'` (a `ShortComplex.homMk`). The cause was `simp only` applying an
  `rfl` leg lemma *definitionally*, so the stored cast still unfolded the row; `rw` with the same lemma carries the equation in the
  term. Fix task `port-slab-08-fix-1` (one session, proof-only, verdict `api-lemma`) landed on `port/cft` at `f4a67282e`, reached
  `main` with PR #27 by cherry-pick, and this PR carries `main`'s versions of every file PR #27 fixed that way (`Duality.lean`,
  `Foundations/Tate.lean`, this module, two verdict files, two task files) so that its diff is the slab and nothing else. The
  finalize's care was not the problem; its instrument was: a module-wide irreducible compile shows the *re-elaboration* has another
  path, not what the *stored term* needs (§20 now says which probe judges an uncaptured row). *The PR is not the slab, again*: of
  the 51 slab-8 modules of the report's table, 45 had shipped in PR #27 (their chunks landed before the slab-7 cut), 2 earlier,
  and this PR adds 6 of them plus 10 early slab-9/10 chunk modules (16 Lean files in all). **Next time**: (a) a finalize judges
  every uncaptured `ours` row with the stored-term probe, and the §4.1 table says which probe was run; (b) files a slab PR carries
  by cherry-pick (fix tasks, verdict files) conflict at the merge-back when the next finalize marks the task `harvested:` —
  `postmerge.sh` resolves `tasks/port-slab-*-fix-*.yaml` and `dashboard/definitions/*.json` to the `port/cft` side; (c) the next
  slab PR overlays `main`'s versions of such files onto its finalize tip before the cut, or its diff would revert them.
- **Lessons audit (2026-10-02; operator, on Edison's question "are you sure all lessons have been recorded?").** Every
  `Lessons:` bullet of every completed task (198 tasks, 710 bullets, slabs 1–11) was checked against this file, bullet by
  bullet, by 20 parallel readers with an adversarial re-check of every proposal and of a sample of the "covered" claims
  (134 of 136 sampled claims held). Result: **519 recorded, 191 not** — 109 from tasks no finalize marked `harvested:`
  (slabs 1–5 predate the marker; the slab-8 finalize skipped `port-classformations-l18-1` and `port-cup-l22-1-1-2`, whose
  modules are in this PR), 36/24/3/19 from tasks the slab-6/7/8/9 finalizes did mark (their 120-line budget cut them), plus
  2 half-recorded. The missing lessons were consolidated (193 proposals → 182 entries, duplicates merged) and inserted at
  their sections in this PR and on `port/cft` (§F38). **Next time**: the audit is the check a finalize cannot do on itself —
  run it (the workflow is in the operator's notes) before each slab PR merges, and raise the finalize's harvest budget.

### P9. Port slab 9 — 59 modules; clean at slab level with no Lean change, every uncaptured row probed clean (2026-10-01)

- **Scope and result.** 20 chunk tasks (levels 16–19) landed all 59 listed modules (17.9 kloc; the task title said 61): 6
  were on `main`, 35 had landed in the slab-7/8 windows, 18 after slab 8's tip `b067fa2f7`. Slab-level run (`seamcheck.py
  --cache none --jobs 8 --timeout 5400` over the 59, then `port_gate_check.py seams` with `PORT_GATE_BASE=port/cft` and
  `=a42a65732`; `tasks/sources/slab-09-report.md` §1): 430 theorems, 0 `hb_timeout`, `hidden ours 0; declared ours 4` on both
  bases (two rows cite `api-lemma` verdicts, two cite `tateLayerRelabelIso`'s `difficult`); 116 verdicts naming slab-9 chunks
  (91 `tagged`, 24 `api-lemma`, 1 `restructured`); no map row, no reshaped module, no gate/tool commit in the window; 0 `erw`
  in the 59 files; 0 warnings over the PR's 190 files besides the licensed `CorLayerCoeffTransport` sorry.
- **The uncaptured rows, measured.** 5 rows `captured: false`, 2 naming `tateCup`; the four `Cup` rows had been listed by
  their chunks as "not judged by the gate" and never probed. Three module-wide irreducible compiles (probe sets = the
  semireducible `CFT/` defs in each proof term, §P7) cleared all five in < 100 s (report §4.1).
- **What the check found besides.** The window's six `difficult` verdicts describe non-seams (§F37); a declared seam cites a
  `difficult` verdict while its annotation names the cure (non-blocking follow-up `port-slab-09-followup-1`); a tactic-level
  marker is keyed by the dashboard on the tactic name (`…::simp`), so no annotation can name its theorem (§20).
- **Cost.** Slab seamcheck 7 min for 59 modules / 17.9 kloc at `--jobs 8`; probes < 2 min; full build replay ~1 min (4539 jobs,
  all cached). One finalize session.
- **What the chunks taught.** Grep for the *engine*, not just the names, before porting a sibling (four engines re-built
  inline, Part II §13); `simp only [rfl lemma]` and terminal `rfl`/`congr 1` keep producing seams, and two new cures came in:
  re-prove the `rfl` `_apply` lemma by `rw [f]` at the definition, and `eqToHom` along `_succ` for recursive defs (§20);
  generalise universe-0 lemmas and keep a tagged specialisation (§16); script insertion must walk over `… in` lines (Part I §9).
- **Where the lessons went.** Part I §9 trap 1; Part II §8 (`_spec` for `Classical.choose` defs, `ofDual (toDual V)` indices,
  `restriction_d`, hidden `groupHomology.functor` objects, `mapIso ≪≫` iso lemmas, `toLinearMap_apply`), §12 (`haveILetI` by
  script, `omit` on extracted lemmas), §13 (engines, `Fin (n + 1)`, family+step lemmas), §16 (universes), §20 (dead markers,
  probe scoping, marker onto one tactic, `SeamCheck.run` cost, `rw [f]` for `_apply`, recursion), §21 (`PreservesLimit` of
  `forget ProfiniteGrp`), §F37. Sources: the `Lessons:` blocks of slab 9's `port-classformations-l18-1` (merged while slab 8's finalize ran), `-l18-1-1`, `-l18-1-2`,
  `-l19-1`, `-l19-2`, `port-profinitecohomology-l16-1`, `-l16-1-1`, `-l17-1`, `-l18-1`, `-l19-1`, and of the window's
  later-slab tasks `port-classformations-l20-1`, `-l20-2`, `-l21-1`, `port-cup-l22-1`, `-l22-1-1`, `-l22-1-1-1`, `-l22-1-1-2`
  (merged while slab 8's finalize ran), `port-slab-10-fix-1`; slab 9's other chunks were harvested by slabs 7–8.
- **What cutting the slab-9 PR taught (PR #29, 2026-10-02; operator).** *A slab-10 module that landed early carried 29
  unmeasured rows into the slab-9 PR, and two of them were seams.* `Cup.TateExplicit` (17 007 lines, `port-cup-l22-1-1`)
  merged before the slab-9 finalize tip, so it is in this PR, and no finalize had judged it. The PR-level check (63 files,
  880 theorems, hidden 0, declared 3) listed its 29 uncaptured rows naming `ours` constants. The stored-term probe at 40M
  heartbeats, run twice per row (our constants blocked, then allowed; §20), gave a usable criterion: for 27 rows the two
  error texts are byte-identical — allowing our definitions changes nothing, so the strict failure is Mathlib's
  (`noConfusion_of_Nat` on numerals, `congrArg`/`funext` instance mismatches, `let`), not a seam of ours; for 2 rows the
  texts differ — with ours blocked the failure moves *earlier*, to `have h1 : oneHom 1 = 1 • tateFundamentalClass := rfl`
  (`tateCup_one_left`) and to `simp only [cyclesCup, …, cochainCupMap, cochainCupBilin]; rfl` (private `iCycles_cyclesCup'`);
  the leave-one-out named exactly `oneHom`, resp. all three cup definitions. Both are hidden `ours` seams masked by a later
  upstream failure in the same term — the reason no run ever captured them. Fix task `port-slab-10-fix-2` (one session,
  proof-only): `rw [oneHom_apply, one_smul]`; the private copy now *is* the public `iCycles_cyclesCup_cochainCup`
  (`TateNegCupCochainICycles`, proved through `cyclesCup_i`/`cochainCupMap_tmul`) — deleting a private lemma fails rule 5, so
  the copy stays as a one-line alias; the original private `HomComplexConnecting.iCycles_cyclesCup` had the same proof and
  got the same cure; a third copy (`TateConnectingCochain`, already on `main`, not in this PR) is `port-slab-10-fix-2-1`. The
  fix was cherry-picked onto the head, byte-identical to `port/cft`. *Mechanics that bit*: (1) the probe's name filter used
  backtick names and a private name's numeric component (`_private.….0.…`) broke the parse — string literals now; (2) the
  error-text probe was rooted at the previous PR's archive — `PROBE_ROOT` now; (3) the cut's trial merge hit an add/add
  conflict on a cherry-picked fix-task file (the slab-9 finalize had added its `harvested:` marker) — the cut script resolves
  `tasks/port-slab-*-fix-*.yaml` and `dashboard/definitions/*.json` to the branch side, as `postmerge.sh` does; (4) the head
  overlays `main`'s versions of the four files PRs #27/#28 carried by cherry-pick, and its TechDebt.md was rebuilt from the
  tip (the §P7/§P8 addenda, the audit's 182 entries, §F38) and checked byte-identical to `port/cft` before the cut. **Next
  time**: (a) the two-run probe with identical-text comparison is the verdict for an uncaptured row — `upstream-only: OK` or
  identical texts clear it; a failure that moves earlier when ours is blocked is a seam; (b) a module that lands ahead of its
  slab is checked by the PR that carries it, not left to its finalize; (c) private copies of a value lemma multiply a seam —
  one public lemma proved through the API, and aliases.

### P10. Port slab 10 — 57 modules; one `ours` seam behind an uncaptured row, fixed by the finalize (2026-10-02)

- **Scope and result.** 25 chunk tasks (levels 20–23; two ended empty) landed 57 of the 60 listed modules (42.6 kloc); the
  other 3 imported a part aggregator and were re-levelled to 43/48/49. 37 were already on `main` (PR #29 carried them), 20
  are new. Slab run (`seamcheck.py --cache none --jobs 8` over the 57, then `port_gate_check.py seams` with
  `PORT_GATE_BASE=port/cft` and `=49aeac6c8`; `tasks/sources/slab-10-report.md` §1): 945 theorems, 0 `hb_timeout`, `hidden ours
  0; declared ours 9` on both bases; every declared row's definitions hold a verdict (5 `difficult`: `corNorm`/`resInv`,
  `compatiblePairSubCoeffIso`, `corLayerBridgeCoeffIso`, `tateLayerRelabelIso`); 163 verdicts naming slab-10 chunks (89 tagged,
  60 api-lemma, 4 restructured, 10 difficult); no map row, no reshaped entry; the PR's 27 early-landed later-slab modules
  measured too (236 theorems, hidden ours 0).
- **The uncaptured rows, measured.** 74 `captured: false`; 37 hidden ones name an `ours` constant. Stored-term probe (§P9
  addendum criterion): 36 clean (30 `Cup.TateExplicit` rows byte-identical), **1 seam**:
  `FiniteLayerCompatSquare.finiteLayerCompatSquare_negOne` closed `have hzUval : zU.val = … := hbb` by unfolding
  `deflNegCyclesMap`. Fix: `(deflNegCyclesMap_apply_coe …).trans hbb` — the module's own API lemma, re-probed
  `upstream-only: OK`. The chunk (`port-duality-l23-1`) had removed both markers of this proof and never probed the row.
- **Cost.** Slab seamcheck and the PR-extra run in parallel, < 30 min wall; probes 1–2 min per light module, but rows of
  `CoeffNormCoindBridge`/`TateDeflationRestrictionCompat`/`TateNakayama.Duality` ran > 20 min (declared rows; killed once
  the hidden rows had printed — read the `.rows` file, it fills row by row). Full build replay 4586 jobs. Two finalize
  sessions (the first ran out of room before committing anything: commit the Lean fix the moment it is verified).
- **What the chunks taught.** `simp only [rfl lemma]` / `unfold` keep producing seams — `rw [f]` as a separate step (§17,
  §20); twins inherit verdicts, but a type-level tower comparison needs the twin *tagged* (§8); a verdict covers the
  definition, not a new consumer that `change`s past its API (§8); `sh` has no brace expansion (Part I §3 rule 6).
- **Where the lessons went.** Part I §3 rule 6; Part II §8 (`IntertwiningMap.ext` + `TensorProduct.ext'`, `reassoc_of%`
  parenthesised, verdict ≠ new consumer, twin towers, `mem_` iff for `AddInvLim`), §13 (`S.X₃` `rw [show …]`), §17 (`unfold` vs `rw [f]`), §20 (`simpa`, `dsimp only at h`), §21 (reshaped iso twins, sigdiff's `:=` cut). Most
  window bullets were already in the file from the 2026-10-02 audit (§F38); the rest were merged, none dropped. Sources: the
  `Lessons:` blocks of slab 10's `port-classformations-l22-1`, `-l23-1`, `-l23-2`, `port-cup-l23-1`, `port-duality-l21-1`,
  `-l22-1`, `-l23-1`, `port-profinitecohomology-l20-1`, `-l21-1`, `-l22-1`, `-l23-1`, `port-profinitecup-l23-1`; of the window's
  later-slab tasks `port-classformations-l24-1`, `-l24-2`, `-l25-1`, `-l26-1`, `-l26-2`, `port-cup-l24-1`, `port-duality-l24-1`,
  `-l25-1`, `-l26-1`, `port-profinitecup-l24-1`, `-l25-1`; and `port-slab-08-fix-1`, `port-slab-09-followup-1`,
  `port-slab-10-fix-2`, `-fix-2-1`, `sorry-cor-layer-coeff-transport`. Slab 10's other chunks were harvested by slabs 6–9 (two empty re-levelled ones had no lessons).
- **Next time**: §P8's probe rule now also triggers on a chunk that removes a proof's markers (this slab's one seam);
  `pkill -f` cost a session again (Part I §4).
- **Lessons-coverage check before PR #30 (operator, 2026-10-02; the §F38 rule).** The 21 `Lessons:` bullets of the five
  tasks that completed after the 06:50 audit (`port-profinitecohomology-l21-1`, `-l22-1`, `-l23-1`, `port-slab-10-fix-2`, this
  finalize) were checked bullet by bullet against this file: 18 recorded, 3 not (the harvest's budget): `-l21-1` #3 (sigdiff
  before privatising a named local instance → §21), `-l22-1` #5 (a `simp only [def, compr₂_apply]` cured by the def's `_apply`
  lemma → §8) and `port-slab-10-fix-2` #3 (per-row probe cost; probe the original and the replacement too → §20). All three
  inserted at those sections in PR #30 and on `port/cft`, identical text.

### P11. Port slab 11 — 31 modules; two `ours` seams behind `hb-timeout` rows the gate counts but does not judge, fixed by the finalize (2026-10-02)

- **Scope and result.** 19 chunk tasks (levels 24–26; four ended empty) and one child landed 31 of the 50 listed modules (13.1 kloc);
  the other 19 import a part aggregator and were re-levelled to 44–52. 15 were already on `main` (PR #30), 16 are new. Slab run
  (`seamcheck.py --cache none --jobs 8` over the 31, then `port_gate_check.py seams` with `PORT_GATE_BASE=port/cft` and
  `=092770054`; `tasks/sources/slab-11-report.md` §1): 235 theorems, `hidden ours 0; declared ours 1; hb-timeout 8` on both bases;
  the declared row cites `corLayerBridgeCoeffIso` and the new `corLayerBridgeCoeffLinInv` (`difficult`, the same missing
  coefficient-level composite lemma); 72 verdicts naming slab-11 tasks (54 tagged, 15 api-lemma, 1 restructured, 2 difficult); no map
  row; 3 reshaped entries added by chunks; the PR's 15 other Lean files measured too (106 theorems, hidden ours 0).
- **The rows the gate counts but does not judge.** seamcheck stores only the *count* of `hb-timeout` rows. A strict-only re-run
  (the template with `continue` after the first `.implicit` check; 18–19 s per row at the default budget) named the 8, and
  a strict-only check at 40M units judged them: 6 pass (no seam at all), **2 are seams** (`upstream-only-allowed: FAIL`,
  `all-s0-allowed: OK`): `TateCorestrictionNaturality.tateLayerCor_naturality_atoms_zero` closed on a terminal `rfl` through four
  `_coe`-lemma legs (fix: `conv … rw` with those lemmas) and `MixedTargetColimitIso.mixedTargetComparison_forget_eq_layerTransport`
  `simp only`-unfolded two verdict-less isos (fix: tag the `NatIso.ofComponents` and the `Iso.refl`). Both chunks closed with the rows
  unjudged although `-l24-1`'s lessons asked for the probe. The 3 hidden uncaptured rows were `upstream-only: OK`. **Next time**, a
  chunk or finalize with `hb-timeout ≠ 0` names the rows (seamcheck's JSON keeps only the count — it should keep the names) and runs
  the strict check at 40M on each: a pass closes the row, a failure goes to the two-run probe (§20).
- **What the check found besides.** A def-level `.types` marker without annotation (`transitionColumnNegOneSystem`, §P3's blind
  spot, a third time): load-bearing on Mathlib's `Rep.subrepresentation` carrier once our wrappers were tagged; annotated `upstream`.
- **Cost.** Slab seamcheck 24 min for 31 modules / 13.1 kloc at `--jobs 8`, the tail two modules (`HomRepProfiniteTopologyLC`, 21 min
  minimising 3 declared rows; `ProfiniteCup.Basic`, 17 min); extras in parallel, 17 min; naming the `hb-timeout` rows 20 s per module,
  the 40M strict checks 24–510 s per row, the two-run probes 2–25 min per module. One session.
- **What the chunks taught.** Reshaped consumers keep escaping the list (two more, §21); BUMP-era markers and port-source
  `Fintype.ofFinite` lines were dead again in four chunks (§20 batch deadness, §21) — delete-and-build first is now the default;
  `simp only [rfl lemma]` produced seams again (§20).
- **Where the lessons went.** Part II §8 (`Iso.trans_hom` failure in the body, induced-topology continuity and `@Continuous.comp`,
  tags at sight for `Rep.ofHom ⟨Submodule.inclusion …⟩` and local `Functor.mk` systems, `X_hom_app` for `NatIso.ofComponents`,
  `subgroupCongr`, `_coe` explicit arguments), §10 (`colimit.ι (F ⋙ G)` against a tagged alias), §20 (undecided `all-s0` probes,
  extracting a colimit leg), §21 (unlisted reshaped consumers, split > 500-line reshapes, `map_comp` fusion, merge-`have` spelling,
  `open Rep` and `resFunctor`, `Iso.refl` coefficients, sigdiff's 40-line window, `Fintype` drift on hoisting). Sources: the
  `Lessons:` blocks of slab 11's `port-profinitecohomology-l24-1`, `-l25-1`, `-l25-1-1`, `-l26-1`, `port-profinitecup-l26-1`; of the
  window's later-slab tasks `port-classformations-l27-1`, `-l28-1`, `-l28-2`, `port-profinitecup-l27-2`; and `port-slab-10-finalize`
  (already checked by the operator before PR #30, marked here). Slab 11's other chunks were harvested by slab 10.
- **Lessons-coverage check before PR #31 (operator, 2026-10-02; the §F38 rule).** The 34 `Lessons:` bullets of the nine
  slab-11 tasks this finalize harvested were checked bullet by bullet against this file: 30 recorded, 4 not (the harvest's
  budget): `port-profinitecohomology-l25-1-1` #5 (a mid-size module's seamcheck outruns the tool's default call timeout →
  §20), `port-profinitecup-l26-1` #3 (`simp only … at h ⊢; exact h` / closing `rfl` behind an uncaptured row: `rw` chains
  through API lemmas cleared 5 of 7 → §20), this finalize's #3 (two `probe7d` runs on one module clobber each other → §20)
  and #4 (`sh` has no `time` keyword → Part I §3). All four inserted at those sections in PR #31 and on `port/cft`,
  identical text.

### P12. Port slab 12 — 37 modules; two `ours` seams behind uncaptured rows the gate skips, fixed by the finalize (2026-10-03)

- **Scope and result.** 20 chunk tasks (levels 27–29; seven ended empty after re-levelling) landed 37 of the 71 listed modules
  (13.4 kloc); 27 of them already ride in PR #31 (landed early), 10 are new. Slab run (`seamcheck.py --cache none --jobs 10
  --hb-recheck-units 40000000` over the 37, then `port_gate_check.py seams` with `PORT_GATE_BASE` = `port/cft`, `092770054`,
  `github/port/slab-11`; `tasks/sources/slab-12-report.md` §1): 272 theorems, `hidden ours 0; declared ours 3`, **0 hb-timeout**
  (the slab-11-finalize-1 re-check had nothing to do); the PR window's 13 other Lean files: 117 theorems, hidden ours 0. Verdicts
  naming slab-12 tasks: 59 (46 tagged, 12 api-lemma, 1 difficult: `Cup.shiftDownPairingRight`, a `kernel.lift`); 5 map rows
  (`port-cup-l28-1`, whole-application keys, §C15), 1 reshaped entry (`ClosedSubgroupColimit`, `port-profinitecohomology-l31-1`).
- **The rows the gate skips.** 23 rows were `captured: false`; 9 hidden ones named `CFT.*` constants. The two-run probe (§20)
  failed both runs on 8 of 9 — undecided. Blocking every non-implicit `CFT.*` constant in a `.default` strict check
  (`seam_blockours_probe.py`, new) decided all 9 in 6–105 s each: 7 clean, **2 seams** in `Cup.FunctorialTate`, both
  `simp only [<our def>]` unfoldings (`invariantsCup`; `cupCoeff`/`conjCoeffIso` and an rfl lemma via simp). Fixed by `rw` with
  value lemmas (one new private rfl lemma, verdict `conjCoeffIso` api-lemma); seamcheck still reports the rows uncaptured, so the
  gate fix is `port-slab-12-finalize-1`. **Next time**, a chunk or finalize with uncaptured hidden rows naming `ours` constants
  runs `seam_blockours_probe.py` on each before closing (`port-profinitecup-l27-1` had already warned the gate skips them).
- **What the chunks taught.** A `haveI → have` linter fix silently added a binder to two landed defs (§F39); port-source's
  dead markers and `Fintype.ofFinite` lines again (§8, §21); tagging composites turned two 200-line calcs
  into 3-line `rw` chains (§8); domain engines replace hand-written Kőnig and continuity proofs (§13, slab-12 shrinks).
- **Cost.** Slab seamcheck 22 min wall (36 modules in 8, then unsliced `FunctorialTate` alone 21 min, 1 238 s of minimisation);
  extras 5 min in parallel; probes 6–105 s per row; FunctorialTate rebuilds 13 s each. One session.
- **Where the lessons went.** Part I §9 (`omit` above the marker); Part II §8 (Cone.mk tags, calcs as untagged composites, dead markers, simp's
  delta-unfold, `.inv` formulas, `res (A ⊗ B)` sides), §10 (bridge prefixes, `coconePointUniqueUpToIso`, `erw` in comments), §13
  (slab-12 shrinks, small traps), §16 (`groupCohomology.mapIso` at ℤ), §20
  (hb rows judged by the tool, scratch-olean probe, ours-blocked probe), §21 (qualified rows, `open NS (…)`, `↥H` reshaped
  consumers, reordered-argument keys, body universes, global `Fintype` → `omit` cascade). Sources: the `Lessons:` blocks of `port-classformations-l29-1`, `-l29-2`,
  `port-cup-l28-1`, `port-profinitecohomology-l27-1`, `-l28-1`, `-l29-1`, `port-profinitecup-l27-1`, `-l28-1`, `-l29-1`; of the
  window's later-slab tasks `port-classformations-l30-1`, `-l30-2`, `-l30-3`, `-l31-1`, `port-profinitecohomology-l30-1`,
  `-l31-1`; of `port-slab-11-finalize-1`; and `port-slab-11-finalize` (checked by the operator before PR #31, marked here).
  Slab 12's other chunks were harvested by slab 11 (`port-classformations-l27-1`, `-l28-1`, `-l28-2`, `port-profinitecup-l27-2`)
  or have no lessons (seven empty chunks).
- **Lessons-coverage check before PR #32 (operator, 2026-10-03; the §F38 rule).** The 63 `Lessons:` bullets of the 17 tasks
  this finalize harvested were checked bullet by bullet against this file: 58 recorded, 5 not (the harvest's budget):
  `port-classformations-l30-2` #2 (the cost of a routine chunk → §21), `port-profinitecohomology-l30-1` #2
  (`seam_allow_probe.py` on an uncaptured row; `simp [defs]` in place of a terminal `rfl` → §20), `port-slab-11-finalize-1`
  #1 (re-check an `HB-TIMEOUT` at 2M–40M first → §20), this finalize's #2 (`seam_blockours_probe.py` at 1M, one process per
  row → §20) and #4 (time one rebuild before planning fix rounds → §20). All five inserted at those sections in PR #32 and
  on `port/cft`, identical text.

### P13. Port slab 13 — 33 modules; one `ours` seam behind a `DEFAULT-FAIL` row the in-run check skips, fixed by the finalize (2026-10-03)

- **Scope and result.** 16 chunk tasks (levels 30–32; three Duality chunks ended empty after re-levelling) landed 33 of the 61
  listed modules (13.5 kloc); 17 were already on `main` (landed early, PR #32), 13 are new, 3 edited. Slab run (`seamcheck.py --cache
  none --jobs 12 --hb-recheck-units 40000000 --uncaptured-ours-check-units 1000000` over the 33, then `port_gate_check.py seams` with
  `PORT_GATE_BASE` = `port/cft`, `493183ecb`, `github/port/slab-12`; `tasks/sources/slab-13-report.md` §1): 280 theorems, `hidden ours 0;
  declared ours 0`, 0 hb-timeout; the PR window's 9 other files (`port-classformations-l33-2`, `-l34-3`, `-l31-2`): 94 theorems, hidden
  ours 0. Verdicts naming slab-13 tasks: 64 (57 tagged, 7 api-lemma); the window adds 1 `difficult` (`layerNormTransition`, whose reason
  names an untried restructure: follow-up `port-slab-13-followup-1`, §F37's rule). 0 map rows, 1 reshaped entry
  (`ContinuousInfResUSideColimit`).
- **The in-run check, first slab.** `port-slab-12-finalize-1`'s `--uncaptured-ours-check-units` judged 3 of the 5 undeclared uncaptured
  rows naming `ours` constants and timed out (~20 min each at 1M) on 2; at 6M `seam_blockours_probe.py` cleared `TateLES.
  tateProfiniteLES_exact₂` (1228 s) and left `TateLESAMiddleLimitCompact.unTateMiddleContα` undecided (> 70 min; the two-run probe timed
  out too; OK at 4M before two later tags; carried by `port-slab-13-followup-1`). It does not look at a heartbeat-`DEFAULT-FAIL` row whose
  (prefix) trace names no `ours` constant: of `TateLES.tateProfiniteLES_exact₁`/`_exact₃`, probed by hand, **`_exact₁` FAILED** —
  `simp only [tateProfiniteδNeg]` — fixed proof-only (§F41; tool task `port-slab-13-finalize-1`). A probe's error is cut at 4000
  characters, before the `≠` side: raise `.take` in a copy to read which def unfolds. Two declared `.types false` rows of `TateLES` with Mathlib-only needs had no annotation; the gate does not ask
  for one (`upstream` added here).
- **What the chunks taught.** API-lemma verdicts are used by `rw [X_apply …]` with explicit witnesses (four chunks, §8); extracting
  generically (over arbitrary Reps, or a `Linear k` category) removed markers and halved the longest proofs (§13); heartbeat bumps and
  `erw`s are tested in batch scratch copies (§20); two parallel chunks added the same API lemma to a landed module (§21).
- **Cost.** Slab seamcheck 32 min wall (TateLES alone for the last 12 min: 743 s of minimisation plus a 1175 s ours-blocked check);
  extras 8 min in parallel; 6M probes 11–20 min per row, one process each; the fix compiled on a scratch olean in 7 s. One session.
- **Where the lessons went.** §F41; Part II §8 (api-lemma `rw`, marker-free ≠ seam-free, term-mode reassociation, `↑0` paths, wrapper
  batches), §12 (multi-goal after `rw [_ _ x]`, `maxHeartbeats` comment placement), §13 (grep the defining module/sibling/twin; generic
  extraction), §17 (`invLimEval_apply` under `⊗ₜ`), §20 (heartbeat bumps in batch; `blockours` None/HB-TIMEOUT; Lean time vs wall;
  `difficult` from the failing tactic), §21 (duplicate API lemmas across chunks; `open … TopRep` spin). Sources: the `Lessons:` blocks of
  `port-classformations-l31-2`, `-l32-1`, `-l32-2`, `port-profinitecohomology-l32-1`, `port-profinitecup-l30-1`, `-l31-1`, `-l32-1`; of the
  window's later-slab tasks `port-classformations-l33-2`, `-l34-3`, `port-cup-l28-1-1`; of `port-slab-12-finalize-1`; and
  `port-slab-12-finalize` (checked before PR #32, marked here). All 45 bullets are recorded: 32 inserted at the sections above, 13
  already stated (Part I §3 Unicode `perl`, §4 `pgrep`, §6A `setsid nohup`; Part II §12 `Fintype.ofFinite`/`omit` cascade/fixed point,
  §20 `source_markers`, scratch copies, ours-blocked cost, rebuild timing, §21 dead private helpers; §P12). Slab 13's other chunks
  were harvested by slab 12 (`port-classformations-l30-1`, `-l30-2`, `-l30-3`, `-l31-1`, `port-profinitecohomology-l30-1`, `-l31-1`) or
  have no lessons (three empty chunks).
- **Lessons-coverage check before PR #33 (operator, 2026-10-03; the §F38 rule).** The 45 `Lessons:` bullets of the 12 tasks
  this finalize harvested were checked bullet by bullet against this file: 42 recorded, 3 not (the harvest's budget):
  `port-classformations-l31-2` #1 (a tactic-built def still has an equation lemma; extract its local `have`s as theorems;
  budget the dependent rebuild → §20) and #3 (the file-level 75 %-headroom compile for kept heartbeat bumps → §20), and
  `port-profinitecohomology-l32-1` #7 (`Functor.Final.colimitIso` in `needs`: state the `colimit.pre` square once as a lemma
  → §20). All three inserted at those sections in PR #33 and on `port/cft`, identical text.

### P14. Port slab 14 — 32 modules; clean with no Lean change, but the PR window is 127 files and the gate's two modes disagree (2026-10-05)

- **Scope and result.** 12 non-empty chunk tasks (levels 33–35; 21 listed modules were re-levelled) landed 32 modules (11.9 kloc):
  12 already on `main`, 19 new, 1 edited. Slab run (`seamcheck.py --cache none --jobs 16 --hb-recheck-units 40000000
  --uncaptured-ours-check-units 1000000`, then `port_gate_check.py seams` with `PORT_GATE_BASE` = `port/cft` and `0809f3009`;
  `tasks/sources/slab-14-report.md` §1): 260 theorems, `hidden ours 0; declared ours 8`, every declared definition with a verdict.
  Ledger: 76 verdicts name slab-14 chunks (73 tagged, 3 api-lemma). 1 map row (a port-internal homonym), 4 reshaped entries,
  17 reshaped statements printed for the reviewer.
- **The PR window is the story.** `git diff 0809f3009 HEAD -- CFT/` is 127 files: 51 later-slab modules that landed early and
  56 modules edited by the 30 idle-slot debt tasks of §F40 (`set_option … in` 273 → 207 and `erw` lines 150 → 87 in those files).
  Measured too (§P9 rule (b)), in the orchestrator's `superset-ours` mode: 1945 theorems; against `main` 2 hidden `ours` and one
  rule-3 miss — all three over-reports, clean under `min` (§F42). 5 ours-blocked FAILs and 8 HB-TIMEOUTs sit in *unchanged* theorems
  of debt-touched Foundations modules: inherited, not this PR's, listed for the next debt pass. Of the 8 undecided rows that are this
  PR's, 6M probes cleared 4 (18–36 min each); 4 ran > 55 min and went to `port-slab-14-followup-1` (report §4). A removed marker above an unchanged theorem is invisible to the inherited test: none hid a
  seam this window (`.lake/fin/lostmarker.py`), tool task `port-slab-14-finalize-1`.
- **What the window taught.** Debt reduction is mostly *re-testing*: the strip-all compile found dead flags in every module tried
  (Part II §20, now with the window's ratios); the honest residue is statement-level seams through Mathlib spellings, which only
  Part IV removes (§8, new bullet); `simp only` with rfl lemmas is still re-learned every window (§20 "Iterate fast"); the inherited test is
  textual and moves with inserted lemmas (§20); the two seamcheck modes need the same evidence (§F42).
- **Cost.** Slab seamcheck 40 min wall (`ContinuousInfResRecSES` last: three 1M ours-blocked checks of 650–780 s, then 40M rechecks);
  extras 32 min at `--jobs 24` in parallel; `min` re-run of three modules 13 min; 6M probes 18+ min per row, one process each.
- **Where the lessons went.** §F42; Part I §3.10 (`annotations.json` layers), §4.2 (`git stash`, `git status` before `git show >`);
  Part II §8 (statement-level seams, explicit `rw` arguments, degree dsimprocs), §13 (generic cores, long-proof splits,
  Mathlib finds), §20 (rfl-lemma simp, inherited test, superset rows and `maxRecDepth`, heartbeat batch bounds), §21 (rc3
  deprecations, `open` lists, private helpers). Sources: the `Lessons:` blocks of the 11 slab-14 chunks with lessons, of the window's later-slab
  chunks `port-classformations-l36-1` … `-l47-1` (20) and `port-profinitecup-l36-1` … `-l48-1-1` (14), of the 30 `port-debt-*`
  tasks, and of `port-slab-13-finalize`, `-finalize-1`, `-finalize-1-1`, `-followup-1` — 79 tasks, 213 bullets. About a third were
  already stated (Part I §4 `pkill`; Part II §20 strip-all, `.rows`, irreducible-compile candidates, heartbeat headroom; §12
  `unusedSectionVars`; §21 homonyms, `Set.mem_ofPred_eq`; §F31 doubled tags), the rest merged into the entries above within the
  budget; not recorded for budget: single-module API idioms (`Rep.subtype` has no simps lemma, `EquivLike.apply_eq_iff_eq` over
  `e.injective`, `Int.negOnePow_one` over `decide`), which stay in their task notes.

### P15. Port slab 15 — 22 modules, 19 already on `main`; one declared row's `upstream` annotation hid an `ours` need (2026-10-05)

- **Scope and result.** 15 non-empty chunk tasks (levels 36–40; 31 listed modules re-levelled to 57–59) landed 22 modules (11.7 kloc):
  19 already on `main` (slab 14's window), 3 new — the reshaped `ContinuousInfRes{Exact,RecColim,RecColimGeneric}` (40 reshaped
  statements printed for the reviewer). Slab run (`seamcheck.py --cache none --jobs 8 --timeout 3600 --hb-recheck-units 40000000
  --uncaptured-ours-check-units 1000000`, then `port_gate_check.py seams` against `port/cft` and `392e92e5c`; report §1): 215 theorems,
  `hidden ours 0; declared ours 0`. Window extras (30 debt/follow-up files, `superset-ours`): 1418 theorems, `rules 2-4 OK` against
  both bases, one superset row cleared by the gate's own `min` re-measure (`5c8aa57bc`). Ledger: 81 verdicts name slab-15 chunks
  (53 tagged); two `difficult` verdicts (`corNorm`, `resInv`) became `api-lemma` through debt tasks.
- **The one finding.** `ContinuousInfResRecColim.errorLayerLeftEpiNatTrans_codomain_square` was declared, uncaptured (`DEFAULT-FAIL`),
  and annotated `upstream`; its prefix `needs` named two verdict-less Foundations defs, which the gate does not judge on an uncaptured
  row. The ours-blocked probe (4M, 4 min) FAILED on `hnat`: `simp only [kerInfShiftLeftEpiNatTrans_app] at hnat` with an rfl `_app`
  lemma (§20 "Iterate fast", again). `rw` fixed it in this module and its generic twin; verdict `api-lemma`. Rule: a *declared*
  uncaptured row whose prefix names `ours` constants is probed like a hidden one before its `upstream` annotation is believed.
- **Cost.** Slab seamcheck 44 min wall (`ContinuousInfResExact` last: two 1M ours-blocked checks of ~17 min); extras 38 min at
  `--jobs 16` in parallel; gate `seams` on the extras < 1 min (`port/cft`) and 2 min (`392e92e5c`, one 77 s re-measure);
  6M probes of the two new undecided `Exact` rows > 56 min, stopped (`port-slab-15-followup-1`); the RecColim probe 4 min (FAIL) and 29 min (OK).
- **Where the lessons went.** Part I §3.10 (`annotations.json` not globally sorted), §9 trap 1 (multi-line `omit`); Part II §8
  (in place: statement-level seams from your own step; pattern-variable types in the goal-spelling bullet; `dsimp only`/rfl
  junction vs `rw (transparency := .implicit)` in the keyed-matching bullet), §10 (`.types` re-test, `erw [← Category.assoc]`
  other-side match), §12 (`defLemma` in reshaped modules), §13 (ported siblings, upstream duplicates), §15 (`conv_lhs` scoping,
  iso-composite def bodies), §20 (rfl-lemma re-learned, dead flag still declaring, undecided rows, stale-olean probes);
  §F42 (orchestrator timeouts). Sources: the `Lessons:` blocks of the
  22 debt tasks of §F40 batches 9–11, of `port-profinitecohomology-l36-1` … `-l40-1`, `port-slab-14-finalize`, `-finalize-1`,
  `-followup-1` — 30 tasks, ~130 bullets. Already stated and only cross-referenced: strip-all (§20), `with_implicit` absorber
  (Part I §13), `Trans Eq Eq` (§8), `unfold` vs `eq_1` (§20), `Functor.map_id` (§13), `pkill -f` (Part I §4), scratch-copy iteration
  (§13). Not recorded for budget: single-site idioms (`MulEquiv` coe in `Rep.liftHomOfSurj`, `-1` vs `Int.negSucc 0`,
  `Functor.Final.ι_colimitIso_inv`, `sweep_erw` `warnings-differ` = long line), which stay in their task notes; cut to the per-§
  budget in review round 1: morphism-level API lemmas (`port-debt-cup-functorial-1`), term-mode junction peeling
  (`port-debt-foundations-tategrouphomologydelta-1`), `Iso.refl` def bodies (`port-profinitecohomology-l38-1`), degree-spelling
  `congrArg`s and statement-text costs (`port-debt-cup-diagonalchain-1`), the dead-flag tally and the two-spelling motive cost
  (`port-slab-14-followup-1`, `port-profinitecohomology-l40-1`) — all in those tasks' notes.

### P16. Port slab 16 — 29 modules, 25 already on `main`; clean, but a debt-touched extra hides a decided `ours` seam (2026-10-06)

- **Scope and result.** 12 non-empty chunk tasks (levels 41–43; 25 listed modules re-levelled to 62–66, three chunks empty) landed 29
  modules (11.3 kloc): 25 on `main` since slab 14's window, 4 new — `TateNakayama.Theorem` (3.1 kloc), `Triviality.Sylow` and the
  reshaped `ContinuousInfRes{FixedRep,Stabilisation}` (6 reshaped statements for the reviewer). No Lean change in the finalize.
  Slab run (`seamcheck.py --cache none --jobs 16 --timeout 3600 --hb-recheck-units 40000000 --uncaptured-ours-check-units
  1000000`, then `port_gate_check.py seams` against `port/cft` and `392e92e5c`; report §1): 236 theorems, `hidden ours 0; declared
  ours 3; uncaptured ours-blocked OK 2`. Window extras (8 debt-touched files since slab 15's base `7a108fcbf`, `superset-ours`):
  170 theorems, `rules 2-4 OK` against both bases, one superset row cleared by the gate's `min` re-measure. Ledger: 53 verdicts
  name slab-16 chunks (32 tagged, 19 api-lemma, 2 difficult); 2086 ledger-wide (26 difficult, 0 deferred).
- **The one finding** (§F43): `CompleteResolutionComparisonExplicit.fNegMid_hom_single_mem`, inherited, uncaptured,
  `blockours: FAIL` — a hidden `ours` seam no gate judges, in a module a debt task had just closed with "hidden ours 0".
  Non-blocking `port-slab-16-followup-1`.
- **Cost.** Slab seamcheck 8 min wall (00:47–00:55 CEST; slab 15's took 44), extras < 2 min in parallel; `port_gate_check.py seams`
  on the extras 250 s per base (one 250 s `min` re-measure each), on the slab < 1 s; full `lake build` and `port-gate.sh` were
  already green from the merge (no rebuild needed, 15 s).
- **Where the lessons went.** Part II §8 (statement-level check on the untouched goal and the hypothesis-generalisation cure;
  tactic-level marker scoping), §20 (`#strict` probes; inert simp lemmas after a flag removal; a deleted marker between
  two theorems), §21 (line-broken
  sigdiff keys; `TopRep` coefficient isos via `discreteModelFunctor.mapIso`), §F40 and §F43 (baseline-relative "hidden ours 0").
  Sources: the `Lessons:` blocks of `port-profinitecohomology-l41-1`, `port-triviality-l42-1`, `port-tatenakayama-l43-1`,
  `port-slab-15-finalize` and the 8 debt tasks of §F40 batches 12–14 (`…-changecompat-1`, `-completeresolutiontatebridgecoind-1`,
  `-tatecorgroupiso-1`, `-completeresolutioncomparisonexplicit-1`, `-coindhomtensorindduality-1`, `-diagonalhomequivcomp-1`,
  `port-debt-profinitecup-layerevalpairingbridge-1`, `port-debt-classformations-restricteddeflationneg-1`) — 12 tasks, ~50 bullets.
  The other l41–l43 chunks were harvested by slab 14 (§P14). Already stated, cross-referenced only: strip-all first (§20; dead
  here: 4/7 flags in `ChangeCompat`, 11/12 `.types` in `TateNakayama.Theorem`, 3/3 in `CompleteResolutionTateBridgeCoind`), rfl
  lemmas and `simp only [def]` as dsimp (§20 "Iterate fast"), `Trans Eq Eq` (§8), `setsid nohup` (Part I §4), `sweep_erw` first
  (§10), the slab-15 finalize's probe/order lessons (§P15, §20). Not recorded for the per-§ budget (in the task notes): `toLinearMap_injective` as
  NOT-A-PI and deriving one iso direction from the other (`…-completeresolutioncomparisonexplicit-1`, `…-diagonalhomequivcomp-1`),
  module-copy probes (`…-tatecorgroupiso-1`), `IsZero.of_mono`,
  `QuotientGroup.ker_mk'` for `U ≤ K.comap (mk' U)`, `coinvariantsTensorMk_compr₂_apply`, `eqToHom_naturality` over `subst; simp`,
  `tateComplexIsoOfCompatiblePair_hom` API, twin-theorem diffing before the three-questions comment. Gate/tool commits in the
  window: none (`git log 7a108fcbf..HEAD -- scripts/ dashboard/tools/ PORT_STANDARD.md`).

### P17. Port slab 17 — 100 modules, 73 new; one `ours` seam behind a 1M-undecided row fixed by a tag, one inline-only verdict made real before closing (2026-10-06)

- **Scope and result.** 35 chunk tasks (levels 44–49) landed 100 modules (43.5 kloc): 73 new in the PR window (28.9 kloc; 5
  reshaped modules, 8 reshaped statements), `ResCupCompat` modified (last licensed sorry filled: census baseline empty), 26 on
  `main` since slab 14's window. Window extras: the later-slab `TateLESExactA'Unbounded` (`port-classformations-l50-3`) and
  `CompatEvalDeltaDivisibleSeamLC` (`port-profinitecup-l50-1`), 25 debt-touched files (`set_option … in` 89 → 50, `erw` 29 → 15).
  Slab run (`seamcheck.py --cache none --jobs 16 --timeout 3600 --hb-recheck-units 40000000 --uncaptured-ours-check-units
  1000000`, then `port_gate_check.py seams` against `port/cft` and `25bb240db`; report-17 §1): 812 theorems, `hidden ours 0;
  declared ours 11; uncaptured ours-blocked OK 22, HB-TIMEOUT 2`. Ledger: 182 verdicts name slab-17 chunks (135 tagged, 45
  api-lemma, 2 difficult); 2250 ledger-wide (28 difficult, 0 deferred). One Lean change: `@[implicit_reducible]` on `apexNatIso`.
- **The finding** (§F44): the ledger scan found `zmodToQModZ_invTop_eq`'s definition `invTop` with no verdict file, passed by the
  gate's inline-attempt fallback; the finalize blocked on the existing owner `port-debt-finitereciprocity-invtop-1` (raised to
  `high`), which removed the marker and wrote the verdicts; session 2 re-measured the 10 changed slab modules (`rules 2-4 OK`,
  report-17 §3a) and decided the last uncaptured row by an ours-blocked probe with an `assume` list (Part II §20). Of the two rows the in-run ours-blocked check left undecided at 1M, `seamLayerClass_eq_layerTateConnecting` is clean
  (allow probe, Mathlib-only `MIN`) and `TopologicalPairing.apexIso_hom_tateProfiniteι` was a seam: FAIL at 4M on the iso
  composite `apexNatIso` (a `simp only [apexNatIso]` delta step), tagged, allow probe OK after. An inherited decided hidden
  `ours` seam in the debt-touched `Corestriction` went to non-blocking `port-slab-17-followup-1` (§F43 again; report-17 §4).
- **Cost.** Slab seamcheck 24 min wall at `--jobs 16` (11:47–12:11 CEST), the tail dominated by two 20-minute ours-blocked
  checks; the extras run took longer than the slab (`ContinuousInfResExact`'s in-run ours-blocked checks, the rows
  `port-slab-15-followup-1` decided with the allow probe); `port_gate_check.py seams` on the slab < 1 s per base; build and gate
  already green from the merge.
- **Where the lessons went.** Part II §8 (who owns both spellings; the shapes that cross a mixed-spelling goal and only relocate;
  tag every wrapper in one pass), §20 (a one-term proof reads OK; ledger-only `GATE PASS`; `maxHeartbeats` as a declaring marker;
  `set … with` in replay), §21 (`_root_.` in verbatim moves; grep the landed helper before re-deriving), §22 (a fill unmasks
  linters), §F44. Sources: the `Lessons:` blocks of the 23 slab-17 chunks completed in the window, the two later-slab chunks above,
  `port-finitereciprocity-l47-1-1`, `-l48-1-1`, `port-slab-15-followup-1`, `port-slab-16-followup-1` and 24 debt tasks (§F40 batches
  15–20, the `ResCupCompat` fill) — 53 tasks. Already stated, cross-referenced only: strip-all first (§20; dead here: 5/5 `l48-2`, 5/5 `l49-3`, 3/3 `l50-1`,
  11/15 `finitereciprocity-l47-1`, both `maxRecDepth` in `HomologyCoindIsoCoinf`, 2/9 `profinitecup-l48-2`), statement-level seams
  (§8), `--uncaptured-ours-check-units` and `nohup` (§20, Part I §4), `pkill -f` (Part I §4), `annotations.json` order (Part I
  §3.10), `lake env lean` without `[leanOptions]`, the rename end guard, dead private helpers (§21), `open Classical in` (§12).
  Not recorded for the per-§ budget (in the task notes): `Shrink` double instance clash and `AdicCompletion` restatements
  (`…-universalnorms-1`), `CharacterModule` zsmul fields (`…-finitenakayamatatepontryaginnat-2`), `ComplexShape.up_Rel`, `convert
  using 2` for `ShortComplex.isoMk` swaps (`-l50-3`), `NatIso.naturality_2`, `#count_heartbeats` placement. Gate/tool commits in the
  window: `69ca7c865` (verbatim-move exemption for namespace-prefixed names), `999b49254` (PORT_STANDARD reference data),
  `a3933f7a7` (last licensed sorry discharged).

### P18. Port slab 18 — 98 modules, 75 new; clean ledger, one hidden `ours` seam behind a 1M-undecided row fixed in the proof (2026-10-07)

- **Scope and result.** 30 chunk tasks (levels 50–59) landed 98 modules (28.7 kloc): 75 new in the PR window (`a11f88e2f..`), 5
  modified, 18 on `main` since slab 17's window (11 early chunk commits); 0 reshaped statements, 0 map rows in the window (the slab's
  two `pSylowRetraction` `T2Space` rows merged with PR #37). 34 extras (chunk tags in defining modules, §F40 batches 21–28,
  `port-slab-17-followup-1`): `set_option … in` 79 → 43, `erw` 12 → 9 (`.lake/fin/static.py`, report-18 §2). Slab run (`seamcheck.py --cache none --jobs 16 --timeout 3600
  --hb-recheck-units 40000000 --uncaptured-ours-check-units 1000000`, then `port_gate_check.py seams` against `port/cft` and
  `a11f88e2f`; report-18 §1): 533 theorems, `hidden ours 0; declared ours 10; uncaptured ours-blocked OK 18, HB-TIMEOUT 2`.
  Ledger scan passes (17 declared `ours` rows, all verdicted). Ledger (`.lake/fin/ledger.py`, report-18 §2): 138 verdicts name slab-18
  chunks (96 tagged, 38 api-lemma, 3 restructured, 1 difficult); 2400 ledger-wide (29 difficult, 0 deferred).
- **The findings.** (1) Of the two 1M-undecided rows, `inv_top_naturality` is clean (allow probe, 124 Mathlib constants, OK) and
  `cofinalHomSidePosLayerReducedHomTransition_tateSquare` was a hidden `ours` seam: allow probe FAIL with the recorded constants,
  OK with `ALLCFT`; a copy of `seam_allow_probe.py` printing 12000 characters of the `ARG` (`.take 400` hides the culprit) named
  `tateSurjInflation` under its tagged alias, unfolded by a closing `simp only […, tateSurjInflation, …]`; `rw [alias, def]` then
  the same simp: allow probe OK with Mathlib constants only (report-18 §4). Next time a 1M row stays HB-TIMEOUT, read the full
  `ARG` before probing candidate sets. (2) Two `difficult` verdicts cite an instance-diamond error a later chunk's idiom gets past
  (§F45, `port-slab-18-followup-1`).
- **Cost.** Slab seamcheck 23 min wall at `--jobs 16` (02:58–03:21 CEST), tail = the two 15–18-minute in-run ours-blocked checks;
  each allow probe ~65–180 s per check, minimisation not needed for a decision (FAIL/OK on the candidate set decides); the extras
  run (34 files, superset-ours) outlasted the slab again.
- **Where the lessons went.** Part II §8 (`mem_range`/`forall.mpr` membership cure; inline `by simp only [d]` side proofs in a def
  body; `show … from` API lemmas), §16 (explicit-`hV2` `LinearMap.ext` on ihom carriers; cast-free rebuild of a
  `Subsingleton.elim` equiv), §20 (rfl-lemma sets in `simp only`; the symptom of rebuilding under a running seamcheck), §F45. Sources: the `Lessons:`
  blocks of 28 slab-18 chunks (19 completed since `port-slab-17-finalize`'s tip, e.g. `port-classformations-l52-2 … -l59-1`,
  `port-duality-l53-2 … -l57-2`, `port-finitereciprocity-l57-1`, `port-profinitecup-l57-1`; 9 that report-17 left for this finalize),
  `port-slab-17-finalize`, `port-slab-17-followup-1` and 23 §F40 debt tasks completed since report-17 — 53 tasks. Already
  stated, cross-referenced only: strip-all first (§20; dead again in `-l52-2` 3/5, `-l56-2`, `-l58-1` 3/4, `…-finitelayercupnegone-1`
  4/5, `…-seampsylowforward-1` 3/4), compiling is not removal (§F40, `…-explicit-1` 7/11), `rw [f]` not `unfold f` (§17/§20),
  instantiate the lemma's implicit objects (§8), spare universes (§8), the fast `.implicit` row probe (§20), `lake env lean`
  without `[leanOptions]`, `nohup` for long gates (Part I §4), `sh` brace expansion (Part I §3), `Rep.hV2` pins dead (§16),
  the rfl-API exemption regex (§20), `set_option` above `omit` (§9). Not recorded for the budget (in the task notes):
  `Additive.toMul` carrier statements (`-l54-1`), Mathlib `@[elementwise]` lemmas ill-typed at `.implicit` on `Rep.res`
  (`…-deflationcupprojection-1`), `Fin (n+1)` discrimination keys (`…-restrictedlift-1`), heartbeat budgets cumulative per
  declaration (`…-flexibilitynegonecompatsquare-1`). Gate/tool commits in the window: none.

### P19. Port slab 19 — 96 modules, 85 new; a known 4M-FAIL row the gate passed as undecided, fixed by one tag (2026-10-09)

- **Scope and result.** 35 chunk tasks (levels 60–81) landed 96 modules (33.2 kloc): 85 new in the PR window (`ea7e83f80..`), 7
  modified, 4 on `main`; 0 reshaped statements, 0 map rows, no gate/tool commit in the window. 98 extras (chunk tags in defining
  modules, §F40 debt batches, slab-20's `port-duality-l82-2` landed early): `set_option … in` 188 → 86, `erw` 54 → 22,
  `implicit_reducible` 185 → 209 (`.lake/fin/static.py`, report-19 §2). Slab run (`seamcheck.py --cache none --jobs 16 --timeout
  3600 --hb-recheck-units 40000000 --uncaptured-ours-check-units 1000000`, default `--upstream min`, then `port_gate_check.py seams`
  against `port/cft` and `ea7e83f80`; report-19 §1): 529 theorems, `hidden ours 0; declared ours 11; uncaptured ours-blocked OK 16,
  HB-TIMEOUT 5`. Ledger (`.lake/fin/ledger.py`): 146 verdicts name slab-19 chunks (88 tagged, 52 api-lemma, 5 restructured, 1
  difficult); 2585 ledger-wide.
- **The findings.** (1) Of the 5 rows the gate's 1M ours-blocked check left undecided, one had already been probed by a chunk at 4M and
  FAILED: `NakayamaTateNonposLayerNatural.cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationMul`, whose definitional
  `simp only [cofinalNonposEL, …] at happ ⊢` unfolds the one untagged def of its set, `cofinalNonposCoeffTransportTate` (a
  `mapIso` wrapper, no verdict; `port-classformations-l66-1` named it and handed it on). Tagged here: re-probe OK (1549 s at 4M),
  full build green. Next time, read the chunks' notes for probe FAILs on rows the gate lists as undecided: an `HB-TIMEOUT` at 1M
  can be a FAIL at 4M, and the gate passes it. (2) The min-mode slab run failed rule 3 on one row the orchestrator's `superset-ours` mode
  passes (`CoordinateAgreementNonpos.codomainDualBridge_thetaLeZeroCts_apply_layer`: min names verdict-less `ratCircleToRealCircle`,
  block-all-ours says Mathlib-only) — `port-duality-l71-1`'s non-monotone leave-one-out; the orchestrator's mode decides
  (report-19 §3). Next time, run the slab check in `superset-ours` as well, or at least re-measure the rows min fails on.
  (3) Two `difficult` verdicts of the window name seams a parallel task's idiom removed elsewhere (`port-slab-19-followup-1`).
  Next time, a stored-term allow probe that FAILs with `ALLCFT` is inconclusive, not evidence: go straight to the ours-blocked
  probe at ≥ 6M under `setsid nohup` at the start of the session.
- **Cost.** Slab seamcheck 28 min wall at `--jobs 16` (04:27–04:56 CEST), tail = in-run ours-blocked checks of 14–22 min each;
  `CofinalLayerF2DomainCoeff` minimisation alone 1305 s; extras run (98 files, superset-ours) 04:27–05:40. The tag's 76-dependent
  rebuild ~5 min; its 4M re-probe 26 min. Stored-term allow probes (110–200 s each) decided none of the three remaining undecided
  rows (all fail with `ALLCFT` on a Mathlib step missing from the unminimised recorded set); their 6M/20M ours-blocked probes
  outlasted the session (`port-slab-19-followup-1` item 3).
- **Where the lessons went.** Part II §8 (`rep_ihom_eq_ihom` first for `Rep.ihom`/`ihom` mixes), §13 (slab-19 reuse hits:
  `module_finite_fixedRep`/`module_free_fixedRep`, `_mk` relabel lemmas, `nsmul_apply` on `→+`/`→ₜ+`), §16 (named-argument
  `LinearMap.ext (M₃ := …)`, `CFT.Cup.tensorHom_apply_tmul`, `port-slab-18-followup-1`), §20 (an API lemma replacing a rfl step
  must not itself be `rfl`-proved under `simp`; marker-declared uncaptured rows are never ours-checked). Sources: the `Lessons:`
  blocks of 150 tasks — 35 slab-19 chunks and 2 children (`port-classformations-l60-1 … -l74-1`, `-l63-1-1`, `port-duality-l66-1 …
  -l81-2`, `-l71-1-1`), slab-20's `port-duality-l82-2`, `port-slab-18-finalize`, `port-slab-18-followup-1` and 110 §F40 debt tasks.
  Already stated, cross-referenced only: rfl-lemma sets in `simp only` (§20, re-learned by 11 tasks), statement-level seams are
  relocations with an `::upstream::` key (§8, ~15 debt tasks), strip-all first (§20; dead flags again in `-l73-1`, `-l79-1`,
  `-l80-1` 3/3, `-l81-2`, `…-deflationcupprojectiongenuinedecoupledrange-1` 4/4), compiling is not removal (§F40), `pkill -f`
  (Part I §3, hit again by `-l62-1`, `-l67-1`, `-l72-1`), `nohup`/`setsid` for gate runs (Part I §4, §20), the `omit`/`set_option`
  order (§9, §12), annotation edits by json round-trip (Part I §3), docstring keyword and comment-`erw` marker artefacts (§20).
  Not recorded for the budget: `generalize E = e` before a `maxRecDepth`-bound `exact` (`-l72-1`), `set` order (`-l60-1`).

### P20. Port slab 20 — 21 modules, clean with no Lean change; a cited verdict whose recorded fix was never applied (2026-10-09)

- **Scope and result.** 8 chunk tasks (`port-duality-l82-1 … -l87-1`, levels 82–87) landed the 21 `GeneralBijectivity*` modules
  (6.6 kloc): 14 new in slab 20's window (`5072405bb..`, the slab-19 finalize merge), 7 landed in slab 19's (`-l82-1`, `-l82-2`); 0
  reshaped statements, 0 map rows, no gate/tool commit. `main` still lacks slab 19 (`merge-base` `ea7e83f80`), so a PR cut now
  carries both windows (report-20 §7). Slab run (`seamcheck.py --cache none --jobs 16 --timeout 3600 --hb-recheck-units 40000000
  --uncaptured-ours-check-units 1000000`, then `port_gate_check.py seams` against `port/cft`, `ea7e83f80`, `5072405bb`): 108
  theorems, `hidden ours 0; declared ours 8; uncaptured ours-blocked OK 5`, identical in `superset-ours`. 15 extras: `hidden ours 0;
  declared ours 1`; `set_option … in` 21 → 8, `erw` 2 → 0 (§F40 batches 65–66). Ledger: 29 verdicts name slab-20 chunks (12
  tagged, 10 api-lemma, 7 restructured, 0 difficult); 2624 ledger-wide; `port-slab-19-followup-1` turned slab 19's two `difficult`
  records into `api-lemma` and decided report-19's undecided rows OK at 20M (2917 s / 3928 s).
- **The findings.** (1) The uncaptured declared row `GeneralBijectivityOneReduction.thetaOneCts_qStar_compat` cites `qStar`
  (`restructured`, `port-duality-l81-1`), whose `tried` entry is the consumer fix for this exact failure in a sibling proof (`rw
  [qStar, precompHomRep_eq_pre]` instead of `qStar` inside `simp only`); `-l83-1` cited it and kept the marker. A blocked-ours probe
  with an assume list (`seam_blockours_probe.py` rendered with `render_template(mod, <assume>, …)`; the script has no flag for it)
  decided in 15 s that `qStar` alone is load-bearing (FAIL without, OK with `` `CFT.Duality.qStar ``). Next time you cite a
  verdict, read its `tried`: a `restructured`/`api-lemma` record names a consumer fix to apply, not a licence to declare. (2)
  Four hidden captured `ours` rows in `CorestrictionTransfer`/`CorestrictionResolutionMap` pass the gate as `inherited`
  (text-unchanged since the merge base, not in `seam-baseline.json`) though a window debt task touched both files (§F43's
  pattern). Both → `port-slab-20-followup-1`. (3) Three `DEFAULT-FAIL` rows got an in-run ours-blocked verdict (OK): §F41's gap
  stays closed.
- **Cost.** Slab seamcheck 10 min wall at `--jobs 16` (09:05–09:15 CEST; the min tail is `…NonposPrimaryAssembly`'s 115 s
  minimisation); extras and the `superset-ours` slab run 16 min in parallel. `port_gate_check.py seams` over a `superset-ours`
  JSON re-measures superset rows: 5 s against `port/cft`, > 280 s against `ea7e83f80` under load. No rebuild.
- **Where the lessons went.** Part I §3 rule 10 (orphan keys; grep `needs` when a verdict flips to `tagged`); Part II §8 (eqToIso
  squares, `subst` casts, statement-level spellings, four `rw`-alternatives), §13 (the `_of_resolution` split,
  `range_eq_top_of_epi`, flag-free twins), §15 (perf flags over inlined `letI` proofs; `ext` into `Additive`), §20 (minimiser
  budget artefacts, superset rows, rfl-lemma re-learners). Sources: the `Lessons:` blocks of 22 tasks — the slab-20 chunks
  `port-duality-l82-1`, `-l83-1`, `-l83-2`, `-l84-1`, `-l85-1`, `-l86-1`, `-l87-1`; 13 §F40 debt tasks (batches 65–66 and six earlier ones merged after the slab-19 finalize started);
  `port-slab-19-finalize`, `port-slab-19-followup-1`. Already stated, cross-referenced only: compiling without a flag is not a
  removal (§F40; again `-l83-1`, `…-tatelesboundaryzerosnakesourcetopology-1`, `…-finitelayercuptnagreementpos-1`), rule-6
  relocations (§8), `IntertwiningMap.ext` (§8), `have _ := h` for unused statement hypotheses (§21), seamprobe scratch collisions
  (§20), `occurrences` vs top-level keys (Part I §3), the `toIntModule`/`hV2` `_toLinearMap` idiom (§16), grep before adding an
  API lemma (§8), report-19's own lessons (§P19). Not recorded for the budget: `Rep.resMap_hom_toLinearMap` over
  `resMap_hom_apply`, `CharacterModule.dual` rfl lemma, `simp [Embedding def]` → `rw [_f]`, 20M probe wall time.

---

### C25. Module-system migration — the mechanical `@[expose]` baseline (2026-10-10)

- **Scope and result.** Branch `modulesystem/mechanical-baseline`, cut from the upstream-ready reshape
  (PR #40, `af3d488ce`). The Modulize pass put every CFT module on Lean's module system to match Mathlib
  master: a `module` header, `public import` for every import, and a blanket `@[expose] public section`
  after the docstring, in 1266/1267 files (`CFT.lean` and the one Modulize-skipped file,
  `Cup/TateAssocShiftUpB`, finished by hand); `requiresModuleSystem = true` in `lakefile.toml`. Whole-tree
  `lake build` green (5260 jobs, 0 errors); census unchanged at `total 0 sorries, 0 axioms`; no statement
  weakened. 1270 files changed — 1053 mechanical-only, 217 hand-fixed (215 Lean + `lakefile.toml` +
  `dashboard/generate.py`). This is the *mechanical baseline only*: the private-import / `no_expose`
  narrowing is a separate deferred layer (roadmap `open_items`, below).
- **The one regression `@[expose]` causes, and why no blanket switch undoes it.** `@[expose] public section`
  changes elaboration order, which breaks fragile `eqToHom` casts whose target was being inferred from the
  *other* side of an equation (stuck metavariable; "tactic execution is stuck, goal contains metavariables").
  No file-level flag restores the old order — each site needs its statement pinned. Three minimum-footprint
  fixes: **(B)** give the `eqToHom` an explicit `show SRC = TGT by rw …` target copied verbatim from the
  stuck goal (note the `.X₁` form, not bare `X`) — 16 sites in 4 `Cup/TateAssoc*` files; **(C)** when pinning
  one side forces the equation's common codomain and breaks the other side's `.X₁`-shaped cast, append a
  default-transparency `; rfl` — 6 sites in 2 files; and the reindex/`map` argument pins (`(A' := …)`,
  `(A := …)`) — 5 sites in 3 files. Field notes in Part II §8.
- **The debt this baseline creates (deferred narrowing layer, roadmap `open_items`, invisible to
  `generate.py`).** The baseline is deliberately *maximally permissive* so it builds without per-decl
  module-boundary design:
  1. **Blanket `@[expose] public section` in 1053+ files.** Upstream idiom exposes only what downstream
     *bodies* need; most decls need only their signature public. The narrowing layer replaces the blanket
     with per-decl `@[expose]`/`public`.
  2. **269 de-privatisations across 199 files** (97 ordinary `theorem`/`def`/`abbrev`/`instance`; ~172
     `private … local instance instFintypeOfFinite*` helpers), of which ≥16 were *renamed* with a
     module-path suffix (e.g. `instFintypeOfFiniteLocal_…`; `coeffM → coeffMFiniteLayer`) because
     de-privatising a generic name risks a global collision. The empirical rule: an exposed *statement* or
     *def-body* cannot mention a `private`, but a *proof* still may — so the 266 proof-local privates were
     left private. The narrowing layer re-scopes these (private where the body need not be public; stable
     public names where it must).
  3. **The elaboration-order workarounds themselves** — the explicit-`show`/`; rfl` eqToHoms, the four
     `(n := r)` scalar pins, and the one `_proof_N` term-mode conversion — are brittle and should be
     revisited once the blanket `@[expose]` is gone.
- **New traps (Part II §8).** **(D)** an exposed statement or def-body cannot reference a `private`
  ("Unknown identifier"); interdependent private clusters must be de-privatised together. **(E)** a `by`-block
  in an *exposed type position* (a `variable`'s type, a theorem statement) generates a private `_proof_N`
  auxiliary that exposed consumers cannot see ("Unknown constant `…_proof_N`", plus a whnf/isDefEq heartbeat
  timeout) — write it term-mode (`sub_nonpos.mpr (le_refl 2)` for the one site, `GeneralBijectivityPosBoundaryRows`).
  **(F)** `zsmul_right_injective (by …) (by …)` leaves the implicit `{n : ℤ}` a stuck metavar under module
  elaboration on *some* sites (goal `(fun a ↦ ?m • a) x = …`) — pin `(n := r)`; harmless on the sites that
  already worked.
- **Dashboard.** `dashboard/generate.py`'s import regex matched only a bare `import`; after the migration
  every CFT import is `public import`, so it would have counted zero CFT importers. Fixed to accept
  `public`/`private`/`meta` modifiers, and `SUMMARY.md`/`index.html` regenerated (committed separately so the
  source migration and the generated artifacts stay distinct; the regen is stamped at the migration commit
  `c07576d74`).
- **Rebased onto the #41 dashboard refresh.** The branch was originally cut from the #40 reshape merge
  (`af3d488ce`), but `main` then landed PR #41 (`6dbe28c60`, *Refresh the debt dashboard after the reshape*),
  which added `scripts/reshape/remap_annotations.py` and used it to remap `annotations.json`'s 225
  `occurrences` keys onto the reshaped module paths. This branch is rebased on top of #41, so the regenerated
  dashboard inherits the remapped `occurrences` and reports **33 resolved** — the *same* 33 `main` itself
  reports (verified: regenerating `dashboard/generate.py` on a clean `origin/main` checkout yields the
  identical `594 unannotated, 33 resolved`). Those 33 are #41's own honest residual — `occurrences` whose
  old module `remap_annotations.py` found no rename for, which it deliberately leaves as-is. **The migration
  adds 0 new resolved.** (Regenerating from the pre-#41 tree with its stale, un-remapped `occurrences` would
  instead have shown 225 false "resolved"; the rebase is what avoids that regression.) The 1029 top-level
  annotation keys are matched by decl/basename, which survived the rename, so they needed no remap.
- **Tracked-debt impact: +3 `erw` rewrites across 2 files, else neutral.** Measured over the 1268 touched
  files, HEAD vs the pre-migration tree (`6dbe28c60`; #41 and #40 touch no CFT source): `set_option` and
  `change` net **0**; the whole-tree `erw`-rewrite count (`dashboard/generate.py` counts per rewrite, not per
  call) goes **232 → 235**, i.e. **+3**, from two `@[expose]`-forced sites:
  - `TotalComplexAssembly.lean` (+1): `erw [kernelBiprodFstIso_hom]` in the `private` lemma
    `augmentedTotalSES_X₁_extendComponentIso_succ_comp_extendXIso`. Under `@[expose]` the instance arguments
    synthesised inside the now-exposed surrounding defs differ from the `@[simps!]` lemma's canonical
    instances, so the folded LHS no longer unifies at `rw`'s reducible transparency; `simp only
    [kernelBiprodFstIso_hom]` was tried and made no progress, so the `erw` (default transparency) is genuinely
    required.
  - `HomologyRestrictionShapiroDesc.lean` (+2): two `zero =>` branches each went from `erw [LinearMap.map_zero]`
    to `erw [LinearMap.map_zero, LinearMap.map_zero]` (one extra rewrite apiece). Once the surrounding defs are
    exposed the goal no longer folds the two nested `map_zero`s into one application, so the single rewrite
    leaves a residual `map_zero` and the lemma must fire twice.

  Both are elaboration-order workarounds the deferred narrowing layer retires; the regenerated dashboard
  counts all three rewrites.

---

## G. Post-port debt sweep — manual upstream-prep PRs (2026-10-11 →)

The port is finished and merged (`main`); the tree is in the upstream-ready reshape. So §F40's "debt
reduction in the port's **idle slots**" framing is retired — there are no idle port slots. Clearing the
`backward.isDefEq.respectTransparency` flags, `erw`, and `maxHeartbeats` *is* the upstream-ready goal
(Mathlib will not accept them), so debt reduction is now **first-class, critical-path work**.

**Delivery (Edison, confirmed 2026-10-11):** targeted **manual** debt PRs, top-down by the ranked debt
table, one coherent module-group per PR; `dashboard/` + `TechDebt.md` move with each PR. NOT a swarm, NOT
slab-riding (§F40's slab-bundling is retired post-port). Honest reductions only, strictly per §F40's
"what counts / what is hiding"; `change` soft-debt must not rise; `sigdiff` must print `rule 5 OK`. Per-PR
gate (Edison): `lake build` green **+** census `0 sorries, 0 axioms` **+** `sigdiff rule 5 OK` **+** Mathlib
linters (`warnings` rule 5 + `global-options` rule 1). Completeness bar: reduce every honestly-reducible
site, annotate the load-bearing remainder — and a module can be N→N when every site is a genuine upstream
diamond (§G1), in which case the deliverable is the annotated ledger, not a count. A reduction counts only if
it survives the §F40 honesty test; a green build after dropping a flag is *not* proof the debt is gone.

**Measured baseline on `origin/main` @ `6dbe28c60` (2026-10-11):** hard debt = **790 sites / 289 modules**
(583 `respectTransparency` + 161 `erw` + 46 `maxHeartbeats`); soft `change` = 1262. Ranked targets after
the pilot: `TateCohomology/Tate.lean` (46), Cup/Compat (38), `HomologyRestrictionShapiroDesc` (31),
`TateCohomology/InflationRestriction` (24).

**Cross-cutting finding — annotation orphaning from the #40 reshape.** The reshape renamed modules
(`CFT.ProfiniteCohomology.*` → `CFT.RepresentationTheory.Homological.ContCohomology.*`) but their
`occurrences` annotations kept the old module path, so the dashboard counted their flags as *unannotated*
and their measured `needs` lists sat inert in the flat legacy section. Each debt PR re-homes its module's
entries to the live path; a tree-wide `remap_annotations.py`-style pass would clear the rest in one shot
(candidate follow-up).

### G1. `HomologyBarResolutionBridge` — pilot: no honest reduction (one candidate was *hiding*), 6 flags annotated + re-homed (PR #43, 2026-10-11)

- **Why this module first.** Deliberately small (6 flags + 1 `erw` + 4 `change`), to validate the post-port
  manual-PR pipeline end-to-end before the 46-site `Tate.lean`. Base = `25fd7691d` (the #42 merge).
- **Outcome: zero honest hard-debt reductions.** Every one of the 6 `respectTransparency` flags is
  load-bearing; the one candidate "reduction" was caught as **hiding** (below) and reverted. `.lean` is
  byte-identical to base. **Measured before → after** (this module): `respectTransparency` **6 → 6**;
  `erw` 1 → 1; `change` 4 → 4; `maxHeartbeats` 0 → 0. The PR's real content is **ledger**: 6 flag annotations
  re-homed from the reshape-orphaned legacy path onto the live module path, and this §G section opened.
- **The hiding trap (the core finding — Edison caught the first draft of this entry claiming a 7→6
  reduction).** `H0Iso_hom_eq_groupHomologyIso` was `set_option backward.isDefEq.respectTransparency false in
  … rw [groupHomologyIso_barResolution_hom, H0Iso_hom_eq]`; the trailing `rw`'s terminal auto-`rfl` closes
  only with the flag relaxing transparency across the Action/Rep `.hom` diamond. Rewriting it as
  `rw [groupHomologyIso_barResolution_hom]; exact H0Iso_hom_eq A` **drops the flag and builds green** — which
  *looks* like a reduction. It is not. A 4-variant build (this module only) isolates the mechanism:

  | variant | flag | how the goal is closed | result |
  |---|---|---|---|
  | A (original) | yes | merged `rw […, H0Iso_hom_eq]` (terminal auto-`rfl`) | **PASS** |
  | B | no | merged `rw […, H0Iso_hom_eq]` | FAIL — unsolved goals |
  | C | no | `rw […]; with_reducible exact H0Iso_hom_eq A` | FAIL — type mismatch |
  | D | no | `rw […]; exact H0Iso_hom_eq A` | **PASS** |

  B shows the flag cannot be merged into a flag-free `rw`; C shows the residual is **not** defeq at
  *reducible* transparency; D passes only because a plain `exact` runs at **default** transparency and crosses
  the *identical* diamond the flag enabled — through `exact`'s unifier instead of the flag. That is relocating
  the same defeq crossing into an **untracked mechanism**, so the debt scan reports a false win: hiding, per
  §F40. Reverted; flag restored and annotated `upstream` (its `occurrences.tried` field records this test).
- **The honesty test (promoted to §F40 and Part II §8).** A `rw → exact` restructure is a *real* reduction
  only if the residual `exact` holds at `with_reducible` (reducible/near-syntactic) **or** merges into a
  flag-free `rw`. A default-only `exact` (passes plain `exact`, fails `with_reducible exact`) is a
  flag-in-disguise. **Run the 4-variant probe — merged ±flag, `with_reducible exact`, plain `exact` — before
  claiming any `rw→exact` reduction.** A mechanical "deadtest" (blank the marker, keep the proof) cannot catch
  this, because the proof shape changed; and the green build alone cannot, because `exact` silently supplies
  the transparency the flag used to.
- **All 6 flags are load-bearing upstream diamonds — kept and annotated.** Re-confirmed per-flag (removing
  each breaks the *existing* proof at a specific line): `H0Iso_hom_eq_groupHomologyIso` (the trap above — the
  `.hom` diamond is defeq only above reducible), `groupHomologyIso_barResolution_hom` (simp normal-form lemmas
  do not fire on Rep `.hom` projections at strict transparency), `..._inv` (the `← cancel_epi` type carries
  `barResolution.complex` vs `barComplex`), `groupHomologyIso_hom_comp_aug₀` (inner `≪≫` + `coinvariantsTensorObj`
  defeq), `diagonalSuccIsoFree_inv_hval` (the `linearize` carrier `erw` step — the surviving `erw` is the
  documented minimal bridge, §10), `aug₀_barResolution_eq_aug₀_bar` (twice-crossed `Coinvariants` diamond).
  Each got an `occurrences` annotation on the **live** module path, `cause: upstream`, naming the exact
  diamond, the upstream `@[simp]`/reducible seam that would retire it, and the reduction tried. Re-homed from
  the orphaned `CFT.ProfiniteCohomology.HomologyBarResolutionBridge` legacy entries (reusing their measured `needs`).
- **Dashboard:** `occurrences` 225 → **231** (+6 re-homed); this module now reads **0 unannotated** (11
  occurrences scanned: 6 flags annotated `upstream`, 1 `erw` + 4 `change` auto-annotated); tree-wide
  unannotated 594 → **588**.
- **Gate:** the `.lean` is unchanged from base `25fd7691d`, so build / census / `sigdiff` are inherited from
  the already-merged #42 (`lake build` green, `total 0 sorries, 0 axioms`, statements preserved). This is a
  **ledger-only** PR (`annotations.json` + dashboard + this entry); there are no changed Lean files for the
  per-change gate rules to act on.
- **Pilot verdict.** The pipeline works — but the pilot's lesson is a *method*, not a count: the module was
  chosen as "easy debt" and turned out to be six genuine upstream diamonds. The next targets should be sized
  by *where an honest reducible seam plausibly exists*, not by raw site count.

### G2. `Cup/Compat` — first honest reduction: one *dead* `respectTransparency` flag deleted (2026-10-13)

- **Why / what.** The sweep's first *honest hard-debt reduction* (contrast §G1, which was ledger-only). Base =
  `origin/main` @ `9ceab2e7a` (the #43 merge). Target chosen from a reducibility-ranked seam scan
  (`scan_flag_seams.py`) over the Compat flags: the one site whose flag is **dead** — removable with the proof
  byte-identical, elaborating at **default** transparency.
- **The reduction.** `profiniteCup_compat_cor`'s `set_option backward.isDefEq.respectTransparency false in` (and its
  now-false annotation comment) deleted; the proof body is **byte-for-byte identical** (`git numstat` 0 insertions /
  5 deletions). **Measured before → after** (this module): base-variant `respectTransparency` **17 → 16**. Tree-wide:
  `respectTransparency` 576 → **575**, total (strict) 1006 → **1005**, medium 414 → **413**; `change` soft
  **unchanged** (1696); census stays `0 sorries, 0 axioms`.
- **Why it is not hiding — the safest class.** This is a pure **deadtest** reduction: the *only* change is deleting a
  `set_option … in` line. With **zero proof edits** there is no alternative mechanism into which a defeq crossing
  could be relocated, so the §G1 `rw→exact` flag-in-disguise is **structurally impossible** here. The flag was
  over-cautious: `respectTransparency false` relaxes defeq transparency, but the proof's `rw`-tail closes at default
  transparency on its own.
- **Verification (triangulated — not a lone green build):**
  - **Ground truth:** `lake build CFT.…Cup.Compat` → *Build completed successfully* (4357 jobs) with the flag gone.
    This is the authoritative test — it uses the real file's `omit … in` binders, which the restate harness may not
    reproduce.
  - **Documented gate:** `check_debt_honesty.py --base origin/main --head HEAD` → **HONEST**, exit 0 (*"the base
    proof closes WITHOUT the flag (flag was dead)"*).
  - **Strictness anchor:** the same gate re-run on §G1's hiding (`25fd7691d..0d03779b6`) still reports **HIDING**,
    exit 1 — the gate is strict, not rubber-stamping the reduction.
- **Stricter-review findings (two, both recorded):**
  1. **The prior annotation was wrong.** This flag carried a `cause: construction` annotation (2026-10-04,
     `port-profinitecup-l46-1`) whose note concluded *"the marker stays"* — it predicted a load-bearing finite-layer
     defeq boundary. The empirical deadtest + build + gate prove the flag was dead; annotation removed, the
     over-caution is the correction. A tree-wide `sweep_set_options.py run` pass would surface more such dead
     `construction` flags (candidate follow-up).
  2. **The scanner's deadtest conflates the two flag variants.** `scan_flag_seams.py` keys `flags_by_decl` on the
     shared prefix `respectTransparency` but its deadtest removes only the **base** `respectTransparency false`. For a
     decl whose source flag is the `.types` variant it spuriously adds-then-removes a base flag that was never there →
     a **false DEAD**. Of Compat's 3 scan-reported DEAD, only `profiniteCup_compat_cor` sits under a base flag;
     `groupCohomology_map_comp_tateCast` and `tateProfiniteι_comp_δPos` are `.types`-flagged false DEADs and were
     **not** taken. (Scanner caveat logged; the real gate on the in-tree diff is unaffected — it probes the actual
     removed marker.)
- **Follow-up (same decl, same PR branch, commit `084653d76`) — review asked "can the proof be simplified? are the
  comments necessary?".** Two further cleanups, applied *after* the flag removal:
  1. **Simplification.** Deleted two unused `have : … := inferInstance` bindings (`IsTopologicalGroup H`,
     `TotallyDisconnectedSpace H`). They are plain `have`s (not `haveI`), and the first is immediately shadowed, so
     neither enters typeclass resolution; the module builds green (4357 jobs) without them. Removing unused hypotheses
     cannot relocate a defeq crossing.
  2. **Comment restructure.** Removed porting-era meta that documents *our refactor history*, not the math — the
     "Length (~140 lines) … Not circular" justification block, and the "Finite refactor (FACT-1)" /
     "p15-finite-refactor-6-2-1" pin-saga blocks — and **one block that was actively wrong**: it prescribed closing
     with `convert` + `Subsingleton.elim` and cited an `hVfin` pin, both already deleted, while the live terminal
     tactic is `exact (reassoc_of% hsq) …`. A reader trusting that comment would have been sent down a dead path.
     Kept the `/-- … -/` API doc and the genuine strategy markers (`split1` / `core` / `=== LHS/RHS ===` / cofinal /
     `hfact`). Net on the decl: diff vs base is now **4 insertions / 49 deletions**, and **every insertion is a
     comment line** (zero code added).
  - **Honesty re-established empirically.** The proof is **no longer byte-identical**, so §G2's "byte-identical ⇒
    hiding impossible" argument above no longer covers this commit. Re-checked: `check_debt_honesty.py --base
    origin/main --head HEAD` → **HONEST**, exit 0; full-tree `lake build` → *Build completed successfully* (5260
    jobs); census `0 sorries, 0 axioms`; the strictness anchor still reports **HIDING** on §G1 (`25fd7691d..0d03779b6`).
    The structural reason hiding is *still* impossible: HEAD carries **no** transparency-relaxing mechanism (the only
    flag was deleted and none added — all diff additions are comments), so there is nothing at relaxed transparency to
    hide a crossing behind. "No relaxation present" replaces "byte-identical" as the argument.
  - **No debt-count change** from this follow-up: dead `have`s and comments are not tracked markers, so the §G2 counts
    above (`respectTransparency` 575, total-strict 1005) stand unchanged; dashboard untouched.
  - **Second follow-up (2026-10-13, commit `beeecb7b8`), answering the review question "do we really need that many
    haves?".** Empirically build-tested and removed **five** more non-load-bearing bindings from
    `profiniteCup_compat_cor`:
    - three anonymous `have : (·).Normal := ·.isNormal'` (core `U`, cofinal `U` and `W`): `this` is never named, and
      the global instance `TateProfiniteZeroInvLim.lean:207` `(V : OpenNormalSubgroup G) : (V : Subgroup G).Normal :=
      V.isNormal'` supplies the same defeq-aligned instance, so the `reassoc_of%`/`exact` chains close without the
      local pins. (The `ResCupCompat.lean:1401` pin precedent predicted these *might* be load-bearing; the build-test
      showed they are not — in this proof the global instance is in scope and aligned.)
    - two unused `with hVdef` / `with hWdef` equation names on `set` (never referenced; `set` keeps substitution
      without them).
    Net on the decl vs base is now **6 insertions / 54 deletions** (every insertion still a comment line). Re-verified:
    module `lake build` 4357 jobs green; `check_debt_honesty.py --base origin/main --head HEAD` → **HONEST**, exit 0;
    full-tree build 5260 jobs; census `0 sorries, 0 axioms`. Removing unused bindings adds no transparency-relaxing
    mechanism, so the "no relaxation present" argument still holds. Still **no debt-count change** (no tracked marker
    touched); dashboard untouched. **Finding:** of ~20 bindings in this proof, only these 5 were removable — the rest
    are structural (`split1`/`hm'`/`hq'`/`core`/`hcup`/`hsq`/`W₀`/`hfact` etc. are all referenced). So "too many haves"
    did not hold up here; the obviously-dead ones (the two `inferInstance` `have`s of the first follow-up + these 5)
    are now gone, and the remainder carry the proof.

### G3. `ShortComplex/ModuleCat` — first bottom-up Level-0 target; **GENUINE 2-flag reduction** via a declared `[local implicit_reducible]` seam (Edison's fix): both `respectTransparency` flags retired by merging the terminal lemma into `rw` under a local Lean-stdlib transparency attribute — gate-confirmed HONEST, `respectTransparency` 575→573 on the merged tree (PR #45 for `debt/shortcomplex-modulecat`, merged forward onto `origin/main`/#44, 2026-10-13)

> **This entry was rewritten TWICE on 2026-10-13.** (1) An early draft (commit `f42e52ad5`) claimed "one honest
> Level-0 reduction — a dead flag deleted"; that was **hiding** (byte-identical deletion over a surviving
> default-only crossing) and was reverted. (2) A second draft then concluded the flag was **"clean-removal
> impossible — statement-intrinsic default typing, ships as-is"** after a 6-family adversarial workflow. **That was
> also wrong**: the workflow never tried an `attribute [local implicit_reducible]` seam. Edison supplied the actual
> fix — tag `moduleCatLeftHomologyData` `[local implicit_reducible]` (a **Lean-stdlib** transparency attribute) for
> the one declaration and fold the terminal lemma into the `rw` chain — which retires **both** flags honestly. The
> record below is the corrected, final account. Both earlier wrong claims survive only in branch history, never in a
> count. Lesson carried forward: "no reducible fix exists" is not provable by *failing to find one*; the seam ladder
> has a rung (`implicit_reducible`) between `reducible` and `default` that an `exact`/`rw`-only search skips.

- **Why this module — the ordering pivot (Edison, 2026-10-13).** §G2 (`Cup/Compat`, PR #44) was a *poor start*:
  it sits at dependency **level 18**, atop much unreduced debt. Edison: "that is really not a good place to start
  because it depends on so much debt already — can we follow the levels on the dashboard?" So the sweep pivots to
  **bottom-up by dependency level** (`SUMMARY.md` → "Fix order — set_option debt, bottom-up by dependency level",
  from `generate.py compute_graph()`). Justification: **classification finality** + **Mathlib submission order**,
  *not* a free root-cause cascade. **Within-level pick = seam-scan yield** (Edison: "seam-scan L0 first, pick by
  yield"): all 16 Level-0 modules scanned with `scan_flag_seams.py`; `ShortComplex/ModuleCat` won (2 scan-DEAD
  flags, blast 973). Branch base = `9ceab2e7a` (`ModuleCat.lean` untouched by #42/#43); after #44 (§G2) merged, this branch was **merged forward onto `origin/main` @ `701a479b7`** via a merge commit (the only overlap was the shared ledger files; `ModuleCat.lean`/`Compat.lean` are disjoint), so the tree counts below are **post-merge** and stack on §G2.
- **Outcome: a genuine 2-flag reduction.** Both flags on this module are retired honestly:
  `backward.isDefEq.respectTransparency false` on `homologyMap_comp_moduleCatHomologyIso_hom` **and** its sibling
  `backward.isDefEq.respectTransparency.types false` on `moduleCatHomologyIso_hom_homologyMap_mkQ`. Each is replaced
  by **one** declaration-scoped `attribute [local implicit_reducible] moduleCatLeftHomologyData in` (same def both
  times). For the first lemma the terminal `exact (moduleCatLeftHomologyMapData φ).homologyMap_comm` is **folded
  into the `rw` chain** as its last rewrite `LeftHomologyMapData.homologyMap_comm`; for the second the existing `rw`
  chain is unchanged under the seam. On the merged tree (stacking on §G2/#44's 576→575): `respectTransparency` 575→573, total `set_options` 770→768. **Getting here took
  two reversed drafts** — a byte-identical deletion (hiding) and a "clean-removal impossible" conclusion — both
  described below for the record, because the path to the honest fix is the lesson.
- **Why it is HIDING — Edison's rw-merge rule + the transparency matrix (2026-10-13).** Edison: *"apply it and
  investigate the implicit failure, only remove it when it could be merged into `rw`."* The transparency matrix
  settles it (in-repo builds; "merge" = fold the terminal lemma back into the `rw` chain, a flag-free pure-`rw`
  proof):

  | variant | flag | result |
  |---|---|---|
  | base `rw […]; exact H` | off | **PASS** (default) |
  | rw-merge `rw […, H]` | off | **FAIL** — unsolved goals |
  | rw-merge `rw […, H]` | on | PASS |
  | `with_reducible exact H` | off | **FAIL** — Type mismatch on `S₂.moduleCatLeftHomologyData.H` |
  | `with_implicit exact H` | off | **FAIL** — Type mismatch (types pp-**identical**) |
  | base `rw […]; exact H` | on | PASS |

  The flag-free proof closes **only** at **default** transparency (floor = default). `backward.isDefEq.respectTransparency
  false` is a reducible→default **escape hatch**; the bare `exact` elaborates at default, so deleting the flag
  merely moves the identical diamond crossing from the flag into the default-transparency `exact` — an **untracked
  mechanism**. The crossing is not eliminated; the `respectTransparency` count drops while the site still needs
  non-reducible defeq. That under-reports the debt — the definition of hiding. (This refines §F40: hiding is not
  only *restructuring* `rw[…,L]→rw[…];exact L`; **deleting a marker on a site whose crossing survives at default**
  is the same offence even when the proof is byte-identical.)
- **Investigating the implicit failure (Edison's explicit ask).** A `set_option pp.all true` probe isolates the
  single differing node: after the `rw`s the goal's codomain is the **concrete** `ModuleCat.of (ker ⧸ range)`,
  while `homologyMap_comm` supplies it as the **abstract** `@CategoryTheory.ShortComplex.LeftHomologyData.H
  (moduleCatLeftHomologyData S₂)` — the `.H` field of Mathlib's plain `def` `moduleCatLeftHomologyData`.
  `with_implicit` unfolds `[reducible]` + instance defs but **not** plain `def`s, so it cannot reduce `.H` to the
  concrete carrier — hence the Type mismatch whose `has`/`expected` types **pretty-print byte-identically** (the
  gap is below the printer, at the reducibility-gated `.H` unfold). Only `.default` transparency unfolds the plain
  def. So `with_implicit`/`with_reducible` cannot close it and it is **not mergeable into `rw`** (rw matches and
  closes at reducible). This is *why* the flag is load-bearing for upstream-cleanliness: the site genuinely leans
  on a default-only crossing.
- **The genuine fix — DONE (Edison's `[local implicit_reducible]` seam).** The matrix above fails because the only
  rungs it tries are `reducible`, `implicit` (on an `exact`), and the full `rw`-merge at `reducible`. Edison's fix
  supplies the missing rung: tag the *definition* whose `.H`/`.K` carriers block the match —
  `attribute [local implicit_reducible] moduleCatLeftHomologyData in` — so that `moduleCatLeftHomologyData.H`
  (and `.K`) unfold at **implicit** transparency *for that one declaration*, and then the terminal lemma folds into
  the `rw`:

  ```
  attribute [local implicit_reducible] moduleCatLeftHomologyData in
  @[reassoc]
  lemma homologyMap_comp_moduleCatHomologyIso_hom : … := by
    rw [← moduleCatLeftHomologyMapData_φH, moduleCatHomologyIso, moduleCatHomologyIso,
      LeftHomologyMapData.homologyMap_comm]
  ```

  With the seam the `rw`-merge row flips **FAIL → PASS**: the chain's final rewrite now matches and closes, with no
  `set_option` and no trailing `exact`. Why this is **honest, not a relabel**:
  - `implicit_reducible` is a **Lean standard-library** attribute (used across `Std.Data.*`, `Std.Time`, `Std.Do`,
    `Std.Sat.AIG`, and Mathlib's `PFunctor`), not a CFT invention and not a Mathlib-rejected `backward.*` flag. It
    is the forward-compatible, upstream-accepted way to grant extra unfolding.
  - It is **strictly weaker** than the flag it replaces. `backward.isDefEq.respectTransparency false` is a *global*
    isDefEq override that relaxes the whole elaboration to default; `[local implicit_reducible] <def>` grants only
    **implicit** transparency (reducible + instances) on **one named def** for **one declaration**. It therefore
    *cannot* mask a default-only crossing — if the site genuinely needed `default`, the seam would still fail. It
    closing proves the only obstruction was the reducibility-gated `.H`/`.K` unfold, exactly the node the `pp.all`
    probe isolated.
  - The assist is **visible and scoped** (a declarative attribute on the exact def, decl-local via `in`), which is
    the shape upstream wants — versus a hidden default crossing buried in an `exact`.
  - **Honesty caveat, not papered over:** this does *not* close at bare `reducible`; it needs the seam, i.e. it
    closes at *reducible+implicit given one declared `implicit_reducible` def*. That is still above the strictest
    bar but far below the flag's global default override, and it is declared in the source for any reviewer to see.
  One seam on `moduleCatLeftHomologyData` retires **both** flags, because both lemmas are blocked by the same
  `.H`/`.K` carrier of that one def. (This supersedes the earlier "6-family workflow proved clean removal
  impossible" note: that search tried `rw`/`simp`/`conv`/`▸`/`convert`/`cancel_epi`/`ext` and an upstream
  `@[simp] rfl` bridge lemma, but never an `implicit_reducible` tag on the carrier def — the one thing that works.)
- **The `.types` sibling was a scanner false-DEAD, now also retired by the same seam.**
  `moduleCatHomologyIso_hom_homologyMap_mkQ` carried `backward.isDefEq.respectTransparency.types false`; removing it
  *alone* reds the build (confirmed — a genuine **scanner false-DEAD**; `scan_flag_seams.py` strips only the base
  variant, never `.types`; **second recording**, first §G2). But the *same* `[local implicit_reducible]
  moduleCatLeftHomologyData in` seam makes its existing `rw` chain close flag-free — so it is retired honestly too,
  not kept. Both flags' stale annotation keys (orphaned on the pre-reshape `CFT.ForMathlib.…ModuleCat` flat-legacy
  path — never on the live `occurrences` overlay) are therefore **deleted from the flat legacy section** (the markers
  no longer exist), not re-homed; `occurrences` is unaffected.
- **Honesty gate — confirms both sites HONEST (2026-10-13).** `check_debt_honesty.py --base 9ceab2e7a --head HEAD`
  on the sealed branch, and re-run `--base origin/main` (`701a479b7`) on the post-merge commit → **2 HONEST, exit 0**, each with floor *"reducible (+ local implicit seam)"* and the reason:
  the flag-free proof closes with a reducible-native `rw` terminal **given the declared
  `attribute [local implicit_reducible] moduleCatLeftHomologyData in`**. The gate was first hardened earlier the
  same day (the bug that had blessed the draft-1 deletion): a **byte-identical short-circuit** where variant B ran
  the base proof at *default* and returned HONEST without the `with_reducible` test — fixed so the bar is a
  **reducible** close and every verdict **reports the transparency floor**. Two further fixes made it read this PR
  correctly: (i) it now carries HEAD's declaration-scoped prefix (`set_option … in` **and** `attribute […] in`)
  into the restated snippet, so the seam is present when it probes; (ii) its `terminal_tac` now rejoins a
  **line-wrapped** `rw [...]` terminal (the first lemma's `rw` spans two lines) instead of reading the continuation
  line as the terminal — without this it falsely routed a genuine `rw` close to NEEDS-MANUAL. Regression controls
  after these fixes still separate honest from hiding: the **draft-1 deletion** (`9ceab2e7a..f42e52ad5`) →
  **HIDING/floor=default** (bare `exact`), and **§G2/#44** (`…Cup/Compat`, reducible-native `rw [core W hWH]`) →
  **HONEST/floor=reducible**.
- **Verification.** `lake build CFT.Algebra.Homology.ShortComplex.ModuleCat` → **green, zero warnings** with both
  flags gone and both seams in place (1593 jobs); the transparency matrix above is the per-variant ground truth;
  `sorry_check.py --list` → `total 0 sorries, 0 axioms`.
- **Dashboard + ledger moved with the PR** (post-merge, `generate.py`-authoritative). **Genuine reduction, #45's
  isolated contribution = −2 tree flags:** `respectTransparency` **575 → 573**, total `set_options` **770 → 768**
  (both flags decl-scoped `… in`, so file-level stays 0); merged-tree absolutes are `set_options` **768**,
  `respectTransparency` **573**, `unannotated` **585**, `resolved` 33, census **0 sorries**. The two stale ModuleCat
  annotation keys are removed from the **inert flat legacy section** (tree-wide flat `::` keys 1028 → 1026) — they
  were **never** in the `occurrences` overlay that `generate.py` reads (which is steady at **231**), so their removal
  is pure hygiene with **zero** count effect; the reduction comes entirely from the two `set_option` lines deleted
  from the tree. (Earlier drafts of this entry mis-stated this as "occurrences 233→231"; corrected after direct
  measurement — occurrences never changed.) The two replacement `attribute [local implicit_reducible] … in` lines
  add **zero** census — `generate.py`'s `SET_OPTION_RE` matches only lines beginning `set_option`, and `attribute …
  in` is skipped as a decl prefix (generate.py:205) — so the reduction is real, not a relabel. `change`/`erw`/sorry
  unchanged.
- **Deferred (tracked, not in this PR).** The honesty gate `dashboard/tools/check_debt_honesty.py` (with the
  byte-identical fix, floor reporting, decl-prefix carry, and the multi-line-terminal fix) and the seam scanner
  `dashboard/tools/scan_flag_seams.py` are still **local-only** (untracked). Committing the gate **and** hardening
  the scanner to deadtest each decl's *actual* flag variant (base vs `.types`) belong in a **dedicated tooling PR**.
- **Lessons.** (1) A green build after deleting a `backward.*` flag is not honesty — the draft-1 byte-identical
  deletion under-reported a default-only crossing relocated into an `exact`; the honest bar is a **reducible** close
  (Edison's "mergeable into `rw`"), now gate-enforced. (2) *"No reducible fix exists"* cannot be concluded from a
  search that failed to find one: the draft-2 "impossible" verdict missed the `implicit_reducible` rung between
  `reducible` and `default`. For a flag blocked by a plain-`def` carrier (`.H`/`.K`/…), **try tagging that def
  `[local implicit_reducible]` and folding the terminal lemma into `rw`** before declaring the site irreducibly
  default — it is a reusable honest seam for the whole sweep. See [[verify-debt-reduction-before-claiming]].

### G4. Three more Level-0 modules — the `[local implicit_reducible]` seam **generalizes**: 3 seams + 1 dead flag across 3 modules / 4 carriers, all gate-confirmed HONEST, `respectTransparency` 573→569 (**MERGED PR #46**, 2026-10-13)

- **Why these modules — continuing bottom-up Level-0 (§G3's ordering pivot).** After §G3 retired
  `ShortComplex/ModuleCat`, the next Level-0 `respectTransparency` seams by `scan_flag_seams.py` yield:
  `Algebra.Homology.ShortComplex.HomologicalComplex` (1 flag), `TateCohomology.CorestrictionBar` (2),
  `TateCohomology.ShapiroGlueHomology` (3, one targeted). All are Level-0 (`SUMMARY.md` fix-order), so retiring
  them is forward progress with no dependency on unreduced debt above.
- **Outcome: 4 honest reductions, 3 modules, 4 distinct carriers.** The §G3 fix is **not a one-off** — the same
  `attribute [local implicit_reducible] <plain-def-carrier> in <decl>` + fold-terminal-into-`rw` pattern retires
  three more flags, and a fourth was a genuinely dead flag:
  1. `HomologicalComplex::homologyIsoSc'_hom_naturality` — seam on `HomologicalComplex.shortComplexFunctor'` (the
     `@[simps] def` whose `.obj`/`.map` projections gate `(K.sc' i j k).X₂ ≡ K.X j`); terminal `simp` closes
     reducible-native under the seam.
  2. `CorestrictionBar::barResolution_π_f_zero_single` — **genuinely DEAD flag, plain deletion** (no seam): the
     proof closes reducible-native once the inner `hgen` `simp only` is trimmed 19→3 args
     (`[Action.tensorObj_V, tensor_V, tensor_ρ]`) — the other 16 fired *only* under the flag's default transparency
     and became `unusedSimpArgs` warnings after removal, so trimming them is part of the honest reduction.
  3. `CorestrictionBar::corBarComponent_zero_comp_π` — seam on `Rep.barResolution` (the statement typechecks only
     by unfolding that plain def: `(barResolution k H).complex.X 0 ≡ free k H (Fin 0 → H)`, and
     `res (trivial k G k) ≡ trivial k H k`); terminal `rw` chain closes reducible-native under the seam.
  4. `ShapiroGlueHomology::groupHomologyIso_inv_eq_barResolution` — seam on `HomologicalComplex.single`; the
     **load-bearing use is an interior `(by simpa using comm)`**, not the main terminal, and its obstruction is a
     `Decidable (0 = 0)`-instance `if`-reduction inside `single₀_obj_zero`, not a plain name-unfold (next bullet).
     (Its two sibling flags at the top of the file — on `groupHomologyIso_barResolution_hom` and
     `barResolution_homologyπ_comp_groupHomologyIso_inv_H0Iso` — are untouched: separate `erw`/`torIso`-cancel
     crossings, not this carrier.)
- **Two new rungs the §G3 case didn't exercise.** (i) **The "+instances" half does real work.** `implicit`
  transparency = reducible **+ instances**; candidate 4's obstruction is a `Decidable`-instance `if 0 = 0`
  reduction inside `HomologicalComplex.single`'s structure field (the `rfl` of `single₀_obj_zero`), which a
  bare-`reducible` seam could not close but the implicit (instance-aware) seam does — so the seam retires a
  *broader* class than plain-def name-unfolds. (ii) **The load-bearing use can be an interior tactic.** The
  decl-local `attribute […] in` covers the whole declaration including interior blocks, so a `(by simpa …)` buried
  mid-proof is grantable, not just the final terminal.
- **Carrier-tracing gotcha (cost two first-attempt failures).** `@[reducible]`/`abbrev` defs **cannot** take
  `[local implicit_reducible]` (error: "already `[reducible]` … expected") *and* are not the gate anyway (they
  already unfold) — trace to the **semireducible plain `def`** they delegate to: `ChainComplex.single₀` / `single₀`
  (abbrevs) → `HomologicalComplex.single`. (`Rep.diagonal` is likewise reducible — see §G5.)
- **Minimize the seam empirically.** `seamcheck`'s kernel `needs` set **over-reports** for the elaborator:
  candidate 3 measured a 3-def need (`Rep.barResolution`, `HomologicalComplex.single`, `Representation.trivial`)
  but **one** def (`Rep.barResolution`) sufficed on build. Smaller seam + one line is also what the gate can carry.
- **Honesty gate — 4 HONEST, exit 0 (2026-10-13).** `check_debt_honesty.py --base 6d0abde7a --head 3553a4175 -v`
  → **4 HONEST, 0 not-HONEST**, each floor reducible-native: `barResolution_π_f_zero_single` closes with a
  reducible `simp` **with no seam** (genuinely dead); the other three close with a reducible `simp`/`rw` terminal
  **given one declared `attribute [local implicit_reducible] … in`** (`shortComplexFunctor'`, `Rep.barResolution`,
  `HomologicalComplex.single` respectively). Each seam is strictly weaker than the global `respectTransparency
  false` default override — it grants only implicit transparency on one named def for one decl, so it **cannot
  mask a default-only crossing**; the close proves the sole obstruction was that reducibility-gated unfold/instance
  step. (Gate-harness note: its single-decl restate carries a **single-line** `attribute […] in` prefix but not a
  multi-line one — candidate 3's first 3-def two-line form false-BLOCKED on a green build until minimized to one
  line; multi-line carry is deferred gate tooling.)
- **Verification.** Each module builds green (`CorestrictionBar` 2432 jobs; the `hgen` `unusedSimpArgs` warnings are
  now gone after the 19→3 trim); **full-tree build green, 5260 jobs, 0 errors** (no downstream breakage from the
  Level-0 edits); `sorry_check.py --list` → `total 0 sorries, 0 axioms`.
- **Dashboard + ledger moved with the PR** (`generate.py`-authoritative). **Genuine reduction, −4 flags:**
  `respectTransparency` **573 → 569**, total `set_options` **768 → 764**, strict total **1003 → 999**,
  medium-severity **412 → 408** (all four flags decl-scoped `… in`, so file-level stays 0). **Exact attribution,
  zero drift:** a whole-tree `git grep` of the flag string cross-checks **611 → 607 (−4)**, and the per-file diff
  moves **only** the three touched files — `HomologicalComplex` 1→0, `CorestrictionBar` 2→0, `ShapiroGlueHomology`
  3→2 — no other file in the tree changes its count; the only other SUMMARY rows that move are the totals/severity
  that follow from −4 (every other class — `change`, `erw`, `linter`, `maxHeartbeats`, … — is byte-identical).
  `annotations.json`: the **3 live `occurrences`** entries for the retired flags are removed (the overlay
  `generate.py` reads, 231→228), plus **4 stale flat-legacy** entries on the pre-reshape `Foundations.*`/
  `ForMathlib.*` paths (top-level `::` keys 1031→1027) whose "flag KEPT/load-bearing" notes are now false — zero
  count effect (generate.py reads only `occurrences`), pure hygiene. The four replacement
  `attribute [local implicit_reducible] … in` lines add **zero** census (generate.py's `SET_OPTION_RE` matches only
  lines beginning `set_option`; `attribute … in` is skipped as a decl prefix).
- **Deferred (tracked, not in this PR).** (1) The honesty gate `check_debt_honesty.py` and seam scanner
  `scan_flag_seams.py` remain **local-only** (untracked); committing them + the multi-line-attribute carry fix
  belong in the dedicated tooling PR (§G3 deferral, still open). (2) **§G5 candidates (next bottom-up Level-0
  pass):** `Tate::{cokernelMapIso_tateSC0_naturality, tateH0ToTateZero_comp_homologyι, tateH0ToTateZero_naturality,
  tateW0}`, `DiagonalHomEquivComp::diagonalSuccIsoFree_hom_hom_single`. **SKIP**
  `HomLayerFinGenRep::layerHomFixedRepIso_compat_apply` — its terminal is a DEAD `exact`-tail (the §G1 hiding
  trap), keep the flag. `DiagonalHomEquivComp::diagonalSuccIsoFree_hom_hom_single` was attempted this round and
  **reverted**: its carrier `Rep.diagonal` is `[reducible]` (not the gate) and the proof crosses multiple
  flag-dependent `erw` diamonds — genuinely multi-obstruction, deferred to §G5 under bounded effort.
- **Upstream-status triage — the strongest honesty proof is that Mathlib *master* already grants the carrier
  `implicit_reducible` (Edison, post-merge 2026-10-13).** Edison flagged that `HomologicalComplex.shortComplexFunctor'`
  is **already `@[simps, implicit_reducible]` on Mathlib master**, while CFT_clean's pinned Mathlib still carries the
  plain `@[simps] def` (verified: pinned `Mathlib/Algebra/Homology/ShortComplex/HomologicalComplex.lean` line 37 has
  only `@[simps]`). So candidate 1's local seam re-grants *exactly* the transparency upstream independently adopted —
  the strongest possible honesty signal (Mathlib itself chose that rung), and it makes that seam **temporary**:
  deletable to a seam-free native proof once the Mathlib pin bumps past that commit. This makes
  `shortComplexFunctor' → @[simps, implicit_reducible]` a **template** — upstream is actively converting these
  `respectTransparency`-flag obstructions into `implicit_reducible` carrier attributes, so the seam technique **is**
  the upstream direction, not a CFT workaround. **Triage every seam carrier against master**
  (`raw.githubusercontent.com/leanprover-community/mathlib4/master/…`):
  - **already `implicit_reducible` upstream** → maximally-honest **+ temporary**; track as rebase-cleanup debt (drop
    the local `attribute … in` on the next pin bump). Confirmed: `shortComplexFunctor'` (candidate 1).
  - **NOT marked upstream** → CFT-specific **+ permanent**. Confirmed on master: `Rep.barResolution`
    (`@[simps complex]` only, candidate 3) and `HomologicalComplex.single` (plain `noncomputable def`, candidate 4)
    are both unmarked. The genuinely upstream-ready follow-up for these is to **propose** `@[implicit_reducible]` on
    the carrier to Mathlib, mirroring the `shortComplexFunctor'` precedent — if the obstruction is a pure
    reducibility-gated unfold (which the gate established), upstream should accept it and CFT's seam dissolves too.
- **Lessons.** (1) §G3's seam **generalizes** — proven across 4 carriers in one pass; it is the sweep's default
  first move on any `respectTransparency` flag blocked by a plain-def carrier or a Decidable-instance reduction,
  tried **before** any "irreducibly default" verdict. (2) A **DEAD** flag (deletion compiles) still earns the
  reducible-close check and may carry collateral (candidate 2's 16 default-only `simp` args): deletion alone is not
  the reduction; trimming the args it was masking is. (3) Trace `abbrev`/`@[reducible]` carriers to their
  semireducible plain `def` before tagging. (4) **Triage the carrier against Mathlib master first** — a carrier
  already marked `implicit_reducible` upstream makes the seam temporary (rebase-cleanup) and maximally honest; an
  unmarked one is a candidate to upstream the attribute itself. See [[implicit-reducible-honest-seam]],
  [[verify-debt-reduction-before-claiming]].

### G5. `Tate.lean` — the seam retires 2 more, and **genuine-default becomes a first-class honest outcome**: 2 honest reductions + 2 proven-genuine-default kept flags, `respectTransparency` 569→567 (branch `debt/g5-l0-seams`, **HELD for review**, 2026-10-13)

- **Why these decls — the §G4-deferred Level-0 `Tate.lean` candidates.** §G4 named five §G5 follow-up seam
  candidates; this pass works the four `Tate::` ones (`tateW0`, `cokernelMapIso_tateSC0_naturality`,
  `tateH0ToTateZero_naturality`, `tateH0ToTateZero_comp_homologyι`) and defers the fifth
  (`DiagonalHomEquivComp::diagonalSuccIsoFree_hom_hom_single`, §G4-reverted: carrier `Rep.diagonal` is
  `[reducible]`/not-the-gate + the proof crosses multiple flag-dependent `erw` diamonds — genuinely
  multi-obstruction, still deferred under bounded effort). `Tate` is Level-0 (`SUMMARY.md` fix-order), so this is
  forward progress with no dependency on unreduced debt above.
- **Outcome — the batch SPLITS 2 retire + 2 keep, and the split is itself the finding.** Two flags retire to honest
  seams; two resist the seam and are KEPT as *proven* genuine-default. The split is not a partial failure — the
  seam's refusal to close is the honesty property telling you which flags genuinely need `default` transparency:
  1. **`tateW0` — RETIRED, 3-carrier seam.** The statement's defeq `tateSC0.X₁ ≡ (inhomogeneousChains).X 0`
     crosses three plain-def carriers: `HomologicalComplex.shortComplexFunctor'` +
     `CochainComplex.ConnectData.cochainComplex` + `CochainComplex.ConnectData.X`. One
     `attribute [local implicit_reducible] … in` over all three (**multi-line**, each line ≤100 for the linter)
     closes the terminal reducible-native.
  2. **`cokernelMapIso_tateSC0_naturality` — RETIRED, same 3-carrier seam.** Same `ConnectData`/`shortComplexFunctor'`
     crossing; same multi-line seam.
  3. **`tateH0ToTateZero_naturality` — KEPT, genuine-default (`rw`-keying).** Flag removal breaks
     `rw [Iso.inv_comp_eq, …]` and `rw [tateH0ToTateZero, …]` ("did not find pattern"); the `implicit_reducible`
     seam over-unfolds `ConnectData` and changes the goal syntax so the folded-lemma `rw` patterns *still* don't
     match — but differently. The flag-removed-only build shows the SAME `rw` failures → the flag is load-bearing
     for `rw`-keying (needs `default`, not a reducible seam). Flag RESTORED + annotated genuine-default.
  4. **`tateH0ToTateZero_comp_homologyι` — KEPT, genuine-default (functor-`.obj` `(by rfl)` bridges).** Flag removal
     fails at `(by rfl : (inhomogeneousCochains A).pOpcycles 0 = ((cochainsFunctor k G).obj A).pOpcycles 0)` — a
     functor-`.obj` defeq bridge (a different carrier family), one of several such `(by rfl)`/`(by simp)` bridges in
     the proof, none cleanly seamable or gate-auto-decidable. Flag RESTORED + annotated genuine-default; manual
     seamcheck deferred.
  - **SKIP `HomLayerFinGenRep::layerHomFixedRepIso_compat_apply`** — its terminal is a DEAD `exact`-tail (the §G1
    hiding trap); keep the flag (unchanged from §G4).
- **The new rung — "genuine-default, proven" is an honest classification, not a non-result.** §G3/§G4 established the
  seam as the default first move; §G5 establishes its **converse**. A flag whose removal breaks `rw`-keying or a
  functor-`.obj` `(by rfl)` bridge — *and* whose `implicit_reducible` seam over-unfolds and breaks the patterns a
  **different** way — has a measured floor of `default`. KEEP-and-annotate is then the honest outcome, and the
  annotation records *which* `rw` pattern / *which* `(by rfl)` bridge fails. This is the mirror image of the §G1
  hiding trap: there a green build **hid** a crossing (false reduction); here the seam's **failure** proves the
  crossing is real (certified non-reduction). Both are the same honesty discipline — one rejects a false reduction,
  the other certifies a true one as unremovable.
- **Gate hardening — multi-line `attribute … in` carry (the §G4-deferred tooling debt, now DONE locally).** §G4
  flagged that the honesty gate's single-decl restate carried only a *single-line* `attribute […] in` prefix
  (candidate 3's two-line form false-BLOCKED on a green build). §G5's 3-carrier seams are **4-line** attribute
  blocks, so `check_debt_honesty.py`'s `decl_prefix_stack` was hardened to capture a multi-line column-0
  `attribute [ … ] <names> in` block (from an `in`-terminated line, walk back to its column-0 `attribute [` opener;
  bail at a blank line or any other column-0 command). **Regression-validated:** the §G4 single-line seams still
  probe 4 HONEST, and the §G5 multi-line blocks now carry → 2 HONEST. The gate + scanner stay **local-only
  (untracked)**; committing them + this carry fix is still the dedicated tooling PR (§G3/§G4 deferral, open).
- **Honesty gate — 2 HONEST, exit 0 (2026-10-13).** `check_debt_honesty.py --base 03a8136fe --head HEAD` →
  **2 HONEST, 0 not-HONEST**: `tateW0` and `cokernelMapIso_tateSC0_naturality` each close with a reducible-native
  terminal given the declared 3-carrier `attribute [local implicit_reducible] … in`. The two kept genuine-default
  flags are not probed (not removed). Each seam is strictly weaker than the global `respectTransparency false`
  default override, so it cannot mask a default crossing — the close proves the sole obstruction was the
  reducibility-gated `ConnectData`/`shortComplexFunctor'` unfold.
- **Verification.** `Tate.lean` builds green; full-tree build green (no downstream breakage from the Level-0 edits);
  `sorry_check.py --list` → `total 0 sorries, 0 axioms`.
- **Dashboard + ledger moved with the PR** (`generate.py`-authoritative). **Genuine reduction, −2 flags:**
  `respectTransparency` **569 → 567**, total `set_options` **764 → 762**, strict total **999 → 997**,
  medium-severity **408 → 406** (both retired flags were decl-scoped `… in`, so file-level stays 0). **Exact
  attribution, zero drift:** a whole-tree `git grep` of the flag string cross-checks **607 → 605 (−2)**, and the
  per-file diff moves **only** `Tate.lean` (its `respectTransparency` flags **34 → 32**) — no other file in the tree
  changes its count; the only other SUMMARY rows that move are the totals/severity that follow from −2. The 2
  replacement 4-line `attribute [local implicit_reducible] … in` blocks and the 2 restored-and-annotated
  genuine-default flags add **zero net census** beyond the −2 (`generate.py`'s `SET_OPTION_RE` matches only lines
  beginning `set_option`; the 2 kept flags were already counted, the 2 attribute blocks are skipped as decl
  prefixes). SHA stamp `e8362bbfb`.
- **Upstream-status triage — the 3-carrier seam is one temporary + two propose-upstream.** Applying the §G4 triage
  rule (check each carrier against Mathlib master):
  - `HomologicalComplex.shortComplexFunctor'` — **already `@[simps, implicit_reducible]` upstream** →
    maximally-honest **+ temporary** (deletable on the next pin bump; rebase-cleanup debt). Same carrier as §G4
    candidate 1.
  - `CochainComplex.ConnectData.cochainComplex` and `CochainComplex.ConnectData.X` — **NOT marked upstream** →
    CFT-specific **+ permanent**. The upstream-ready follow-up is to **propose** `@[implicit_reducible]` on both
    `ConnectData` carriers to Mathlib, mirroring the `shortComplexFunctor'` precedent (and the §G4
    `Rep.barResolution` / `HomologicalComplex.single` proposals).
- **Lessons.** (1) The seam has a **measured converse** — when flag removal breaks `rw`-keying or a functor-`.obj`
  `(by rfl)` bridge *and* the `implicit_reducible` seam over-unfolds and breaks the patterns differently, the floor
  is genuinely `default`; KEEP-and-annotate (naming the failing `rw`/`(by rfl)`) is the honest outcome, tried only
  *after* the seam is attempted. (2) A batch that splits 2-retire / 2-keep is a **success**, not a partial one: the
  discipline certifies true non-reductions as rigorously as it retires true reductions — the keep is proven, not
  assumed. (3) The multi-line `attribute … in` gate carry (open since §G3) is now implemented and regression-safe,
  so multi-carrier seams are gate-decidable. See [[implicit-reducible-honest-seam]],
  [[verify-debt-reduction-before-claiming]].

### G6. Master-bump frontier re-scan — **1 genuine reduction** (one L1 rw-tail), **2 scanner-DEAD exact-tails gate-caught as HIDING**, `respectTransparency` 567→566 (branch `debt/g6-deadflag-sweep`, **HELD for review**, 2026-10-15)

- **Why this pass — a post-pin-bump re-scan of the frontier.** The master-HEAD bump (§B6, PR #48, pin
  `56a005855e`→`b5d0cc06b3`) can change carrier reducibility, so a flag that was load-bearing on the old pin can go
  genuinely dead on the new one. This pass re-ran the reducibility-ranked seam scanner over the **complete Level-0
  `respectTransparency` frontier** (13 modules, excluding `Tate` and `HomologyBarResolutionBridge` per standing
  policy) and the **top-10 Level-1** modules. Yield: **3 scanner-DEAD candidates** (1 L0 + 2 L1); everything else
  LOAD-BEARING, a known hiding trap (`DiagonalHomEquivComp`, §G4/§G5-deferred), or anchor-unclassifiable (entangled
  `private` siblings).
- **The split is the finding — the honesty gate turned 3 scanner-DEAD into 1 retire + 2 keep.** The scanner's DEAD tag
  is the *old variant-B deadtest* ("builds without the flag at default") — a **filter, not a verdict**. The gate's
  `with_reducible exact` probe (the Edison 2026-10-13 honesty bar) is the arbiter, and the shape-tags predicted the
  outcome exactly: the lone **rw-tail** was HONEST; both **exact-tails** were HIDING.
  1. **`CompleteStandardComplexContractible::completeCoseam_eq_standardAug` (L1) — RETIRED, rw-tail.** Flag-free proof
     closes with a reducible-native terminal `rw [MonoidalClosed.uncurry_pre_app, uncurry_unitIsoSelf_inv]`; gate
     verdict **HONEST, floor = reducible** (`rw`/`simp` match + close at reducible, so the flag was genuinely dead on
     the new pin). The one real reduction this pass.
  2. **`HomLayerFinGenRep::layerHomFixedRepIso_compat_apply` (L0) — KEPT, HIDING (re-confirms §G5's skip).** Terminal
     `exact layerHomFwd_apply M C V hVfix φ m` closes **only at DEFAULT** (fails `with_reducible` C). Dropping the flag
     merely relocates the *same* diamond crossing into the default-transparency `exact`, even though the proof is
     byte-identical — the §G1 hiding trap. §G5 skipped this decl on the old pin as "a DEAD `exact`-tail (the §G1
     hiding trap)"; the bump did **not** free it. Flag + its load-bearing comment restored (annotation `upstream`).
  3. **`DiagonalDifferential::termIso_d_seam` (L1) — KEPT, HIDING.** A declared `upstream` seam
     (PORT_STANDARD rule 4, task `port-slab-02-fix-3`): terminal
     `exact Rep.inv_hom_apply (e := Rep.ofMulActionDualIso …) (x := V)` closes **only at DEFAULT** (fails
     `with_reducible` C). The scanner flagged it DEAD (green build) but the gate certifies the crossing is real. Flag
     retained; already annotated `upstream` in-code + `dashboard/annotations.json`.
- **L0 `respectTransparency` free-reduction yield is now EXHAUSTED.** This pass closed the complete L0 scan: the sole
  scanner-DEAD L0 flag is a certified hiding trap, and every other L0 flag is a documented-upstream / Mathlib-grade
  seam (e.g. `TateCohomology Zero`'s `moduleCatLeftHomologyData` crossings, `cause: upstream`) or a §G5
  proven-genuine-default. Further `respectTransparency` reduction now moves **up a dependency level** (this PR banks
  the one L1 free win) or **waits on the upstream `@[implicit_reducible]` proposals** (§G4/§G5 carrier list).
- **Honesty gate — 1 HONEST, 2 HIDING, then exit 0 on the finalized tree.** `check_debt_honesty.py --base 6315cfbb2`
  over the 3-candidate probe → **1 HONEST (`completeCoseam_eq_standardAug`), 2 HIDING**, exit 1 (BLOCK). The two HIDING
  flags were restored; the finalized single-removal tree re-gates to **1 HONEST, 0 not-HONEST, exit 0**. A green build
  on the 2 HIDING removals is exactly the false signal the gate exists to catch — [[verify-debt-reduction-before-claiming]].
- **Verification.** Full-tree `lake build` green (**5281 jobs**, baseline unchanged); `sorry_check.py --list` →
  `total 0 sorries, 0 axioms`.
- **Dashboard + ledger moved with the PR** (`generate.py`-authoritative). **Genuine reduction, −1 flag:**
  `respectTransparency` **567 → 566**, total `set_options` **762 → 761**, strict total **997 → 996**, medium-severity
  **406 → 405** (the retired flag was decl-scoped `… in`, file-level stays 0). The two HIDING flags are unchanged
  (restored), so they add zero net census. SHA stamp recorded on the dashboard commit.
- **Lessons.** (1) A post-pin-bump re-scan **is** worth running — the bump genuinely freed one flag — but the free-win
  rate is low and dominated by **false DEADs**: 2 of 3 scanner-DEAD candidates were hiding. (2) **exact-tail DEAD ≈
  hiding** until the gate's `with_reducible exact` says otherwise; **rw-tail DEAD is the trustworthy free win**. The
  scanner's shape tag is the triage signal, the gate is the verdict. (3) A certified hiding trap **stays hiding across
  a pin bump** — §G5's old-pin skip of `HomLayerFinGenRep` survived the master bump unchanged. See
  [[implicit-reducible-honest-seam]], [[verify-debt-reduction-before-claiming]].

### G7. L1-tail + L2 DEAD-flag sweep — **1 genuine reduction** (an L2 simp-tail), L1 now fully scanned, `respectTransparency` 566→565 (branch `debt/g7-l1l2-deadflag`, stacked on §G6, **HELD for review**, 2026-10-15)

- **Why this pass — climbing the sweep one level up.** §G6 drained the L0 `respectTransparency` frontier and banked the
  one free L1 win among the top-10 L1 modules. This pass continues the same DEAD-flag sweep over the **remaining
  unscanned frontier**: the **L1 tail** (4 modules: `HomologyIndIsoBaseCoinvariants`, `NormSnake`,
  `LongExactSequence`, `TotalComplexQuasiIso`) and **all of L2** (6 modules: `TateCohomologyZeroNat`,
  `CompleteResolutionTateBridge`, `CompleteStandardComplexRelabelIso`, `DimensionShift`, `ShapiroGlue`,
  `TateConnectingReprNegTwo`). The scanner deadtested **29 `respectTransparency` flags** (144 s).
- **Yield: 1 DEAD, gate-confirmed HONEST.** `CompleteResolutionTateBridge::diagonalSuccIsoFree_hom_single` (L2,
  **simp-tail**) — RETIRED. The flag-free proof closes with a reducible-native terminal `simp`; gate verdict
  **HONEST, floor = reducible** ("`rw`/`simp` match + close at reducible, so the flag was genuinely dead"). This is
  the degree-0 `single`-computation for `Rep.diagonalSuccIsoFree`; the flag line sat above a retired-`maxHeartbeats`
  comment + `omit [Fintype H] in`, both kept. **simp-tail joins rw-tail as a trustworthy free-win shape** (both
  reducible-native), confirmed HONEST on the first probe — exactly as the shape tag predicted.
- **The other 28 flags: load-bearing, seam-candidate, or unclassifiable — none free.**
  - **23 LOAD-BEARING.** Among them **5 rw-tail SEAM CANDIDATES** where a reducible seam *might* be manually
    introducible (NOT a free removal — needs a hand-built `with_reducible`-closing rewrite):
    `CompleteResolutionTateBridge::tateComplexStandardXIso_comm_seam`,
    `TotalComplexQuasiIso::{outerTruncStepTotalSES_δ_eq_homologyMap_φ, singleColumnKerIncl_comp_truncLEProj}`,
    `ShapiroGlue::{groupCohomologyIso_inv_naturality_general, map_eq_groupCohomologyIso}`. These are the tracked
    next **manual** lever, not part of this PR.
  - **5 anchor/extraction-failed** (scanner could not isolate the decl/proof — `single`-notation ambiguity or a
    multi-decl flag): `CompleteResolutionTateBridge::tateComplexStandardHomIso_naturality_f_ofNat`,
    `TotalComplexQuasiIso::singleColumnKerIncl`, `ShapiroGlue::{barChangeOfGroupComp_comm,
    barResolution_augmentation_single}`, `DimensionShift::exact`. Left for manual classification.
- **L1 is now fully scanned** (top-10 in §G6 + this 4-module tail = all 14 L1 flagged modules); **L2 is fully
  scanned** (all 6). Combined free yield climbing the frontier: **L0 = 0, L1 = 1, L2 = 1** — the mechanical
  free-removal seam is genuinely draining as we climb. The next lever is either the **5 rw-tail seam candidates**
  (manual `with_reducible`-seam introduction) or the untouched **`erw` track** (235).
- **Honesty gate.** `check_debt_honesty.py --base 6102ec746 --head <probe>` → **1 HONEST, 0 not-HONEST, exit 0**
  ("flag-free proof closes with a reducible-native terminal (`simp`)"). [[verify-debt-reduction-before-claiming]].
- **Verification.** Full-tree `lake build` green (**5281 jobs**, baseline unchanged); `sorry_check.py --list` →
  `total 0 sorries, 0 axioms`.
- **Dashboard + ledger moved with the PR** (`generate.py`-authoritative). **Genuine reduction, −1 flag:**
  `respectTransparency` **566 → 565**, total `set_options` **761 → 760**, strict total **996 → 995**, medium-severity
  **405 → 404** (the retired flag was decl-scoped `… in`). SHA stamp recorded on the dashboard commit.
- **Lessons.** (1) **simp-tail DEAD is as trustworthy as rw-tail** — both are reducible-native terminals; the gate
  confirmed it HONEST first try. (2) The free-win rate falls as the sweep climbs dependency levels (0→1→1), so the
  remaining `respectTransparency` reduction is now dominated by **manual seam-introduction**, not mechanical removal.
  (3) Pass exact repo-relative `.lean` paths to the scanner — a dotted module name like `…ContCohomology.NormSnake`
  substring-matches siblings (`NormSnakeSeamMorphism`, …) and the resolver aborts the batch. See
  [[implicit-reducible-honest-seam]], [[verify-debt-reduction-before-claiming]].

### G8. L3 DEAD-flag sweep — **5 genuine reductions** (the L3 `AcyclicResolution` cluster bucks the draining trend), `respectTransparency` 565→560 (branch `debt/g8-l3-deadflag`, stacked on §G7, **HELD for review**, 2026-10-20)

- **Why this pass — climbing the sweep to L3.** §G6 drained L0, §G7 drained L1+L2 (both fully scanned). This pass
  takes the next frontier level, **L3 (11 flagged modules)**, deadtesting **44 `respectTransparency` flags** (216 s)
  across `HomologyRestrictionShapiroDesc`, `AcyclicResolution`, `CompleteResolutionComparisonExplicit`,
  `CompleteResolutionTateBridgeGroupIsoRelabel`, `CompleteResolutionTateBridgeNegOne`,
  `CompleteStandardHomologyIsoGroupHomologyNaturality`, `CorestrictionResolutionMap`,
  `HomologyRestrictionShapiroStandardBridge`, `ShapiroUnitBridge`, `SubtypeBarComparison`, `TateNegModel`.
- **Yield: 5 gate-confirmed HONEST, retired.** The scanner flagged 10 DEAD; one (`stepCLhsComm`) was a **scanner
  mis-anchor** (see below), leaving **9 cleanly-anchored candidates**. The honesty gate adjudicated all 9 →
  **5 HONEST / 4 NEEDS-MANUAL**. Retired the 5:

  | decl | module | tail | gate verdict |
  |---|---|---|---|
  | `fixedPointsToTotal` | AcyclicResolution (L3) | exact-tail | `exact hcomb` closes `with_reducible` — diamond genuinely gone |
  | `homologyπ_augHomologyZeroIso_hom_aug` | AcyclicResolution (L3) | exact-tail | `exact …cyclesIsoSc'_hom_iCycles` closes `with_reducible` |
  | `homologyπ_fixedPointsHomologyZeroIso_hom_aug` | AcyclicResolution (L3) | exact-tail | `exact …cyclesIsoSc'_hom_iCycles` closes `with_reducible` |
  | `barMapψ_chainNaturality` | HomologyRestrictionShapiroDesc (L3) | rw-tail | reducible-native `rw` |
  | `standardHomEvalNegOneEquiv_symm_apply` | CompleteResolutionTateBridgeNegOne (L3) | simp | reducible-native `simp` |

- **The 4 NEEDS-MANUAL — flags RESTORED, deferred to a manual-seam pass.** The gate confirmed each flag-free proof
  builds at **default** but could **not** auto-prove it closes at **reducible** (so they are NOT clean removals — keeping
  them would be the §G1 hiding trap): `AcyclicResolution::{augMapF_x_R0, interiorSeamMapF_x_R}` (terminal
  `exact ⟨a, ha⟩` — anonymous-constructor, not a bare named `exact`), `AcyclicResolution::fixedPointsToRow` and
  `HomologyRestrictionShapiroDesc::changeOfGroupNormalFormWitness` (both **`def` bodies**, `ModuleCat.ofHom {…}` /
  `coinvariantsTensor` terms — no single terminal tactic to reduce). These join the §G7 rw-tail seam candidates as the
  tracked **manual** lever (`seamcheck.py` at `.implicit`), NOT part of this PR.
- **One scanner mis-anchor caught (`HomologyRestrictionShapiroDesc::stepCLhsComm`).** The scanner tagged it DEAD
  "other", but its **governing flag is `respectTransparency.types false`** (a distinct variant the plain-flag metric
  does not count), and the nearest plain flag governs `barPi_f0_muStep`, not `stepCLhsComm`. Independent re-anchoring
  (nearest plain flag with no intervening decl) rejected it; the scanner's own `[A]` baseline had failed with an
  "Unknown identifier" extraction error. **Left untouched.** Lesson: re-anchor every scanner DEAD to the *plain* flag
  independently before deleting; `.types`-governed decls are out of scope.
- **L3 now fully scanned.** Combined free yield climbing the frontier: **L0 = 0, L1 = 1, L2 = 1, L3 = 5** — the yield
  is **not** monotone-draining: a single module (`AcyclicResolution`) carried a cluster of 6 scanner-DEAD flags, 3 of
  them gate-HONEST. Cluster modules, not levels, are where the mechanical wins concentrate.
- **Honesty gate.** `check_debt_honesty.py --base c7a92312a --head <probe>` → **5 HONEST, 4 not-HONEST (NEEDS-MANUAL),
  exit 1 on the probe**; after restoring the 4, the retired set is **5 HONEST / 0 not-HONEST**. Three of the five are
  **exact-tails that close under `with_reducible`** — exact-tail is NOT uniformly hiding (contrast §G6's two HIDING
  exact-tails): the gate distinguishes a `exact <named>`/`exact hcomb` that closes reducibly from the
  reducible→default escape hatch. [[verify-debt-reduction-before-claiming]].
- **Verification.** Full-tree `lake build` green (**5281 jobs**, baseline unchanged); `sorry_check.py --list` →
  `total 0 sorries, 0 axioms`.
- **Dashboard + ledger moved with the PR** (`generate.py`-authoritative). **Genuine reduction, −5 flags:**
  `respectTransparency` **565 → 560**, total `set_options` **760 → 755**, strict total **995 → 990**, medium-severity
  **404 → 399** (all five retired flags were decl-scoped `… in`). SHA stamp recorded on the dashboard commit.
- **Lessons.** (1) **exact-tail DEAD is not uniformly hiding** — 3 of the 5 honest wins here were exact-tails closing
  under `with_reducible`; the honesty gate, not the terminal-shape tag, is the arbiter. (2) **Level yield is not
  monotone** — the `AcyclicResolution` cluster (6 DEAD / 3 honest in one module) outweighs L1+L2 combined; scan by
  cluster density, not just by level. (3) **Re-anchor every scanner DEAD to the plain flag independently** — a
  `.types`-governed decl (`stepCLhsComm`) was mis-tagged DEAD; the plain-flag metric and this sweep exclude `.types`.
  See [[implicit-reducible-honest-seam]], [[verify-debt-reduction-before-claiming]].

### G9. L4 DEAD-flag sweep — **1 genuine reduction** (simp-tail; one `exact`-tail FALSE POSITIVE caught by `seamcheck.py` and reverted), `respectTransparency` 560→559 (branch `debt/g9-l4-deadflag`, off `main` post-§G8, **HELD for review**, 2026-10-20)

- **Why this pass — climbing the sweep to L4.** §G6 drained L0, §G7 L1+L2, §G8 L3 (all now merged to `main`). This
  pass takes the next frontier level, **L4 (13 flagged modules)**, deadtesting **52 `respectTransparency` flags**
  (324 s) across `Deflation`, `LayerAgreementDelta`, `MixedTargetCocone`, `CorestrictionResolution`, `HMinusTwo`,
  `HomologyIsoOpRestrictedStandardDuality`, `InflationRestriction`, `ResBarComparisonLift`, `Shapiro`,
  `ShapiroStdChangeOfGroup`, `TateConnectingReprNegGeneralClass`, `TateCorGroupIso`, `TateNegHomology`.
- **Yield: 1 genuine reduction after the seamcheck audit (the gate initially blessed 2).** The scanner flagged
  **6 DEAD** (41 load-bearing incl. 5 rw-tail seam candidates; 5 extraction-errors). All 6 DEAD **cleanly anchored to
  plain flags** — no mis-anchor this time (contrast §G8's `stepCLhsComm`). The honesty gate adjudicated the 6 →
  **2 HONEST / 1 HIDING / 3 NEEDS-MANUAL**, and the first probe retired the 2. A post-hoc challenge on the `exact`-tail
  one forced a `seamcheck.py` audit at `.implicit` (below) that **overturned** one of the two "HONEST" verdicts. Final
  retired set is **1**:

  | decl | module | tail | status |
  |---|---|---|---|
  | `tateCyclesSeamTarget_target_pres` | Deflation (L4) | simp | **RETIRED** — reducible-native `simp`; `seamcheck.py` confirms OK at `.implicit` |
  | `deflation_thirdIso_naturality_negOne` | Deflation (L4) | exact-tail | **REVERTED** — gate's `with_reducible exact` was FOOLED; `seamcheck.py` FAILs it at `.implicit` (floor = DEFAULT). Flag restored. |

- **The `exact`-tail false positive — gate probe fooled, caught by `seamcheck.py`, flag restored (no hiding).**
  The gate ruled `deflation_thirdIso_naturality_negOne` HONEST because `exact normToInvariants_thirdIso_single A V U W
  hVU hUW x` closes under `with_reducible`. That probe is **unsound for this shape**: the terminal carries proof-valued
  args (`hVU`, `hUW`) and diamond-heavy implicit type args (nested `quotientToInvariants` coefficient identifications),
  and — per `seamcheck.py`'s own docstring — *"`with_implicit t` only constrains the outermost unification; the
  elaborator raises transparency for application ARGUMENTS … a seam hidden inside an argument escapes."* The gate's
  `HOLE_RE` only routes literal `rfl`/`⟨`/`by`/`?` to NEEDS-MANUAL, so a bare named `exact` with proof-valued args slips
  through. The term-level oracle settles it: `seamcheck.py --repo . CFT.…ContCohomology.Deflation` re-typechecks the
  **stored .olean proof term** at `.implicit` (every application node, nested or not) and **FAILs** this decl —
  `default: DEFAULT-FAIL` (the `.default` re-check itself times out at the 400000-heartbeat budget at `isDefEq`),
  `needs_ours = {compatibleNormKerMap, coeffNormNormKer}` (CFT-local plain `def`s) plus a large upstream set. **Floor =
  DEFAULT, not reducible**: dropping the flag merely relocates the same diamond crossing into the default-transparency
  `exact` — the exact `reducible→default` escape hatch the gate is meant to forbid. **Flag restored** (byte-identical to
  `main`); net `respectTransparency` for §G9 is **−1**, not −2. The sibling `tateCyclesSeamTarget_target_pres` (simp-tail)
  is **confirmed OK at `.implicit`** by the same run — reducible-native `simp`/`rw` terminals are not exposed to the
  argument-transparency escape, so that retirement stands.
- **The 4 rejected — flags RESTORED (no hiding, clean removal only).** 1 HIDING + 3 NEEDS-MANUAL:
  - `CorestrictionResolution::standardNormCohomologyMap_comm_δ` — **HIDING**: only a plain
    `exact hhead.trans (hmid.trans htail)` closes at **default**; it FAILS at `with_reducible` (the reducible→default
    escape hatch). Dropping the flag merely relocates the same diamond crossing into the default-transparency `exact`
    — flag-in-disguise even though the proof text is unchanged. Restore + manual seam.
  - `Deflation::deflation_thirdIso_naturality_profinite_negOne` — NEEDS-MANUAL (terminal
    `exact (normToInvariants_layer_shift_prof…)`, neither a bare named `exact` nor reducible-native `rw`/`simp`).
  - `MixedTargetCocone::mixedLayerInflationMap_comp_mixedTargetGroupTransport` — NEEDS-MANUAL (terminal
    `exact (congrArg _ …)`).
  - `MixedTargetCocone::mixedLayerRes_comp_mixedTargetLeg` — NEEDS-MANUAL (terminal `exact (DFunLike.congr_fun …)`).
  These join the §G7/§G8 manual-seam backlog (`seamcheck.py` at `.implicit`), NOT part of this PR.
- **5 not-classified (extraction errors), deferred — NOT DEAD evidence.** The scanner could not anchor/extract 5 flags:
  `Deflation::modHomIso_tateNegOneToH0_H0Iso_mk` (Unknown identifier `chainsIso₀`),
  `Deflation::tateδ_comp_deflation_negTwo` (Unknown identifier `deflCoeff_naturality`),
  `TateConnectingReprNegGeneralClass::tateδ_tateNegClass_canon`,
  `TateCorGroupIso::{tateCohomologyCoindIso_relabel_naturality, tateComplexCoindHomIso_relabel_compat}`
  (the last three fail `Fintype` instance synthesis in the scanner's standalone harness). A failed baseline is not a
  DEAD result — left untouched, flagged for a manual look.
- **Free yield climbing the frontier: L0 = 0, L1 = 1, L2 = 1, L3 = 5, L4 = 1** (was recorded 2; −1 after the seamcheck
  revert). Confirms §G8's finding — yield tracks **cluster density, not level**: the L4 win came from the `Deflation`
  cluster; the other 12 L4 modules yielded nothing clean. The dense `InflationRestriction` (15 flags) was **entirely
  load-bearing** (0 DEAD) — density alone doesn't guarantee wins, only that wins concentrate where it exists.
- **Honesty gate + seamcheck corroboration.** `check_debt_honesty.py --base 504bb8b4b --head <probe>` → **2 HONEST,
  4 not-HONEST (1 HIDING, 3 NEEDS-MANUAL), exit 1** on the 6-flag probe; the HIDING catch
  (`standardNormCohomologyMap_comm_δ`) is one live value of the gate. But the gate's `with_reducible exact <named>`
  probe is **not sufficient on its own for `exact`-tail removals** — it is fooled by proof-valued/implicit arguments
  (above). `seamcheck.py` at `.implicit` is the authoritative term-level oracle and **overturned** one of the two
  "HONEST" verdicts (`deflation_thirdIso_naturality_negOne`). Final retired set (seamcheck-corroborated): **1 HONEST**
  (`tateCyclesSeamTarget_target_pres`, simp-tail, OK at `.implicit`). [[verify-debt-reduction-before-claiming]].
- **Verification.** Full-tree `lake build` green (**5281 jobs**, baseline unchanged, both before the revert and after
  the flag restore); `sorry_check.py --list` → `total 0 sorries, 0 axioms`; `seamcheck.py` on `Deflation` =
  the audit of record (`/tmp/g9-seamcheck-deflation.json`).
- **Dashboard + ledger moved with the PR** (`generate.py`-authoritative). **Genuine reduction, −1 flag:**
  `respectTransparency` **560 → 559**, total `set_options` **755 → 754**, `erw` **235** (unchanged), strict total
  **990 → 989**, medium-severity **399 → 398** (the one retired flag was decl-scoped `… in`). SHA stamp on the dashboard
  commit.
- **Lessons.** (1) **The `with_reducible exact <named>` gate probe is FOOLABLE — corroborate every `exact`-tail removal
  with `seamcheck.py` at `.implicit`.** A bare named `exact` whose arguments carry a diamond (proof-valued args,
  heavy implicit type args) passes `with_reducible` because the elaborator raises transparency on application arguments
  — the outermost-unification-only limitation documented in `seamcheck.py`'s docstring. The gate's `HOLE_RE` catches
  `rfl`/`⟨`/`by`/`?` but not this. `deflation_thirdIso_naturality_negOne` is the worked example: gate HONEST, seamcheck
  FAIL (floor = DEFAULT). **New discipline: an `exact`-tail retirement is not HONEST until `seamcheck.py` says OK at
  `.implicit`**; `simp`/`rw` reducible-native terminals are not exposed to this escape and need no seamcheck pass.
  (2) **Cluster density beats level again** — `Deflation` carried the L4 yield; `InflationRestriction`'s 15 flags were
  all load-bearing. (3) **The gate's HIDING verdict still earns its keep** — the exact-`.trans` chain in
  `standardNormCohomologyMap_comm_δ` is exactly the reducible→default escape hatch; clean removal means restoring it.
  (4) **Extraction-error flags are not DEAD** — Fintype-synthesis failures in the standalone harness are harness limits,
  not reducibility evidence; defer. See [[implicit-reducible-honest-seam]], [[verify-debt-reduction-before-claiming]].

---

### G18. ConnectData local-seal harvest — **15 genuine reductions** on `Tate.lean` (13 honest seals + 2 dead flags), `respectTransparency` 559→544, strict total 989→974 (branch `debt/g17-rebase`, off `main` post-§G9, **HELD for review**, 2026-10-21)

- **This pass reverses §G14's "seal once, clear many — REFUTED" verdict.** The exploratory §G12–§G14 passes (never
  merged, ledger unchanged) concluded the light `attribute [local implicit_reducible] ConnectData.cochainComplex
  ConnectData.X in <decl>` lever could **not** honestly clear the Tate↔ConnectData flags — a conclusion that rested on
  a **`seamcheck.py` blind spot**: seamcheck re-typechecks the stored term at `.implicit` *without* applying the
  decl-local `… in` attribute, so an honestly-sealed proof fails the seal-free re-check and reads as `declared:false`.
  That is a tool limitation, not a hiding signature. A `[local implicit_reducible] <def> in <decl>` seal grants only
  implicit transparency on one named def for one decl — strictly weaker than the global `respectTransparency false`
  flag — so **a green build with the seal and no flag certifies the crossing is ≤ implicit** and `simp`/`rw` close
  there. For a *sealed* retirement the **build is the arbiter, not seamcheck**. (The §G3/§G4/§G5 local seals are
  honest on the same grounds; the §G13 "all hiding → restore 6" verdict is itself reversed, PR #55 closed.) Full
  argument: [[implicit-reducible-honest-seam]].

- **Build-arbiter re-pilot (the approved method).** All 32 plain `respectTransparency false in` flags in `Tate.lean`
  were partitioned by BUILD, reverting the working tree between each test: (1) bare-remove the flag → `lake build` the
  Tate module; green ⇒ **DEAD** (flag redundant). (2) else apply the light ConnectData seal → build; green ⇒ **SEAL**
  (honest seal-retirement); else **STUCK**. A tier-2 probe then broadened the seal with `ConnectData.d` on all STUCK —
  **0 additional cleared**, confirming the 17 are blocked by object/type-level crossings (§G15/§G16) that value-level
  reducibility cannot reach. Result: **SEAL 13 · DEAD 2 · STUCK 17**.

  | verdict | n | disposition |
  |---|---:|---|
  | **DEAD** | 2 | delete the flag — `kernelLift_tateSC0_naturality`, `pOpcycles_tateOpcyclesIsoNegOne` (the §G11 build-green harvests, now landed) |
  | **SEAL** | 13 | retire via `[local implicit_reducible] ConnectData.cochainComplex ConnectData.X in` — `tateKer0Iso_hom_subtype`, `tateCoker0Iso_pi`, `tateKer0Iso_naturality`, `tateCoker0Iso_naturality`, `tateCyclesIsoPosOne_inv_naturality`, `tateCyclesIsoPosOne_inv_iCycles`, `tateKer0Iso_inv_kernelι`, `tateCyclesIsoNegOne_hom_ι`, `pOpcycles_tateOpcyclesIsoZero`, `tateCyclesIsoZero_hom_subtype`, `tateSnakeSeam_opcyclesToCycles_negOne`, `tateOpcyclesIsoNegOne_naturality`, `tateCyclesIsoZero_naturality` |
  | **STUCK** | 17 | keep flag as counted debt — 16 upstream-mirrored (reclassified below) + 1 CFT-local construction `cokernelTateH0NormTrivialIsoZMod_apply` (kept removable, `cause:construction`) |

- **Harvest landed + verified.** The 13 seals applied (+2 pre-existing §G5 seals → 15 seals in the file) and the 2 dead
  flags deleted. `Tate.lean` plain `respectTransparency` flags **32→17**. **Honesty gate GREEN:** whole-tree
  `lake build` = *Build completed successfully (5281 jobs)*; census `total 0 sorries, 0 axioms`; the Tate module builds
  green with all 15 changes combined (no seal interaction). Ledger: group `respectTransparency` **559→544** (−15),
  strict total **989→974** (−15).

- **§G17 recomputed on the honest post-harvest base (accounting, not hiding — flags stay VISIBLE in source).** Of the
  17 STUCK, the **16 upstream-mirrored** flags are marked `removable:false` + `cause:upstream-mirrored` + a `mirror`
  citation in `annotations.json`; `generate.py` splits the dashboard count. **Premise refutation:** Mathlib itself
  guards the identical gating carriers with `set_option backward.isDefEq.respectTransparency false in` — **4184 such
  flags across 1469 Mathlib files** (+2212 `.types`), including the carriers' own defining files
  (`Embedding/{Connect,Restriction}.lean`, `ShortComplex/RightHomology.lean`, `Category/ModuleCat/*`, GroupCohomology &
  GroupHomology `Functoriality`/`LowDegree`). The flag is standard Mathlib idiom for this crossing, not removable CFT
  debt. The 1 CFT-local construction `cokernelTateH0NormTrivialIsoZMod_apply` is **kept removable** (`cause:construction`,
  fix = CFT-local def-body reshape) — marking it non-removable would be the forbidden opposite lie. Dashboard split:
  `respectTransparency` 544 strict total → **16 upstream-mirrored / 528 removable**. `.types` (170) /
  `.instanceSearchTypes` (2) not yet per-flag audited (category-wide carrier audit is the recommended follow-on).

- **Disposition.** This is the largest honest reduction the L0 sweep has produced. The seal lever is now proven to
  work where the gating carrier is reached at implicit transparency; the remaining 17 STUCK have no value-level lever
  (object/type-level, §G15/§G16) and 16 are correctly out of the removable count. See [[implicit-reducible-honest-seam]],
  [[l0-actual-removal-landscape]], [[verify-debt-reduction-before-claiming]].

---

### G20. Build-certifiable debt reduction — cycles 1–7: **62 `erw→rw` demotions (13 files) + 4 `set_option` removals + 1 `respectTransparency` seal (Cycle 6: `hApp_nsmul`, FIRST genuine RT reduction, via a local `implicit_reducible` seal on upstream `Rep.ihom`) + Cycle 7 debt-neutral golf of the §G3 `ShortComplex/ModuleCat` ForMathlib file (Edison's refinement)** (cycles 1–5 self-certified by committed-bytes recompile + baseline warning diff; Cycle 6 by V0/V1/V2 compile + `seamcheck --assume`; Cycle 7 by standalone Mathlib-only recompile, green + zero warnings), `erw` 235→173 / set_options 739→735 / `respectTransparency` 544→543 / strict total 974→907 (Cycle 7 count-neutral) (branch `debt/g20-build-certifiable`, off `main` @ `fe0e77a1b`, **unmerged PR #58 — held until BOTH repos bump to Lean v4.36.0**, 2026-10-30 to 2026-11-02)

- **Why this track — the pivot off deletion.** §G14–§G19 proved the 528 removable `respectTransparency`
  flags are exhausted *for deletion*: their green builds hide intrinsic `.implicit` seams, so removing a
  flag = hiding (see [[l0-actual-removal-landscape]]). Edison's §G19 decision: stop the deletion approach,
  do **not** swarm the 528, and redirect idle capacity to **build-certifiable** debt — `erw→rw` demotion
  and non-`respectTransparency` `set_option` removal — where a green build genuinely *is* the honesty proof.
  `rw` is strictly stronger defeq than `erw`, so a proof that re-closes under `rw` had no `erw`-only
  unification to hide; there is no stored-term seam to leak (unlike a `respectTransparency` deletion).
- **Method (`sweep_erw.py`, self-certifying).** For every `erw` call the sweep greedily tries each lemma as
  `rw`, recompiles the **whole file** via `lake env lean` (LAKE_OPTS mirror of the lakefile `leanOptions`)
  against warm oleans, and accepts a demotion only if the file compiles AND the warning multiset is
  byte-identical to baseline. Non-proof decls (term-affecting) are gated `needs-downstream-check` and
  skipped (no `--include-defs`). A per-file "combined" recompile confirms all accepted demotions coexist.
- **Result — `ContCohomology/Cup` (22 calls, 29 rewrites tested): 5 demotable → `rw`, 24 genuinely need `erw`.**
  - `Cup/Basic.lean` `tateH0ToTateZero_comp_tateCohomologyZeroIso_hom` — `reassoc_of% hP` (1/1, whole call).
  - `Cup/DeflationTateNegBridge.lean` `homNormTruncClass_groupHomology` — `ShortComplex.cyclesMap_i` and
    `HomologicalComplex.cyclesIsoSc'_hom_iCycles` (2 whole calls), plus a partial demotion of a 3-lemma
    `erw` (2 of 3 → `rw`, keeping the genuine `ModuleCat.hom_comp` that still needs `erw`).
  - Non-demotable: `TatePosLayerCoproj` 0/2, `Compat` 0/19 — the `Compat` block is the §G19 intrinsic-seam
    cluster (`ResCupCompat` neighbourhood); its `erw` is load-bearing, not demotable, and correctly kept.
- **Honesty verification (green build IS the proof here, but checked on the committed bytes).** All 5 edits
  are in `theorem` bodies — proof-irrelevant, no signature or stored-term change. Both edited files were
  recompiled from the **committed** worktree bytes against the warm `main` oleans: green, zero errors, no
  new warnings. Dashboard regenerated by `generate.py` (scan-only): `erw` 235→230, 55→54 files; strict
  total 974→969. `respectTransparency` untouched at 544. No hand-edited counts.
- **Cycle 2 — full-tree sweep (37 files, 101 calls, 155 rewrites tested): 57 further demotions across 11 files.**
  After cycle 1 the whole `ContCohomology` layer was swept to exhaustion (5 wins; the other 13 files 0/29 —
  all genuinely need `erw`). Cycle 2 ran the remaining tree; the yield concentrates in `TateCohomology`:
  `Tate` 19/22, `Transfer` 16/22, `InflationRestriction` 6/7, `TateResCorBridge` 4/8, `TateConnectingReprNeg`
  3/7, `TateGroupIso` 3/4, `ShapiroGlueHomology` 2/2, `ShapiroResidual` 1/1, and singles in
  `TateProfiniteZeroPadicBridge` / `DiagonalHomEquivComp` / `ResBarComparisonTranspose`. Everything else 0/n
  (incl. `ShapiroGlue` 0/6, `CoindHomTensorIndDuality` 0/6, `TateComparison` 0/6, all `ClassFormations`
  Cofinal/Deflation files — genuinely load-bearing, correctly kept).
- **Cycle 2 honesty verification.** All 57 are in `lemma`/`theorem` bodies (`needs_downstream_check=false`
  for every one; `combined_ok=True` per file; zero comment-in-span). Each of the 11 edited files was then
  recompiled from its **committed** worktree bytes against the warm `main` oleans — **11/11 green, zero
  errors**. Dashboard regenerated: `erw` 230→173 (54→52 files), strict total 969→912; `respectTransparency`
  still 544. No `--include-defs`, so no stored-term/downstream risk. Cumulative over cycles 1–2: `erw`
  235→173 (**−62**), strict 974→912.
- **Cycle 3 — resource-limit `set_option` removal (`sweep_set_options.py`, 51 flags / 38 files swept): 2 removable, 49 load-bearing.**
  New lever: the 739 scoped `set_option`s split into 544 `respectTransparency`-family (OUT OF SCOPE — the
  `.implicit` hiding trap, §G14–§G19) and 195 non-`respectTransparency`. This cycle targets the
  **resource-limit** subset — `maxHeartbeats` 34 + `maxRecDepth` 15 + `synthInstance.maxHeartbeats` 2 = 51 —
  which is *deterministically* build-certifiable: `lake env lean` enforces the heartbeat/recursion budget
  exactly as `lake build`, so removal either compiles under the default budget (genuinely unneeded) or hits a
  deterministic timeout (rejected). No stored-term seam, no linter-config dependency. The sweep ran from
  `/tmp/reshape-proof` against warm oleans with a **pre-filtered inventory** (non-RT only — so `apply()`,
  which has no RT exclusion of its own, is structurally unable to accept a `respectTransparency` flag).
  - **2 removable** (both verified GREEN from committed worktree bytes vs warm `main` oleans, 0 errors / 0 warnings):
    `CofinalLayerHomTNPosResidualNTNatural.lean` `cofinalHomSidePosLayerResidualNTEquiv_naturality`
    (`maxHeartbeats 400000` — proof fits in the default 200000) and `TruncHomRelabel.lean`
    `infTransShifted_f_apply` (`maxRecDepth 8000` — default 512 suffices).
  - **49 load-bearing**, all rejected on a deterministic timeout/error (the bump is genuinely needed) —
    correctly kept, the honest outcome (most resource bumps exist because the proof needs them).
  - Dashboard regenerated: set_options 739→737, `maxHeartbeats` 34→33, `maxRecDepth` 15→14, strict total
    912→910 (316→314 modules). `respectTransparency` untouched at 544.
- **Linter-disables are build-certifiable too (confirmed).** The other 143 non-RT flags are
  mathlib linter-disables (`linter.unusedDecidableInType` 72, `linter.unusedVariables` 42,
  `linter.unusedSectionVars` 13, `linter.defProp` 11, `linter.unusedFintypeInType` 3, `linter.unusedSimpArgs` 2).
  These are certifiable by the sweep's no-NEW-warning gate **because its LAKE_OPTS mirror the lakefile
  `[leanOptions]` and `-Dweak.linter.mathlibStandardSet=true` activates these linters** — empirically
  confirmed 2026-10-30 (both `unusedVariables` and `unusedDecidableInType` fired under LAKE_OPTS, the latter
  on a real flag: *"does not use the following hypothesis in its type: [DecidableEq G]"*). So a removal that
  surfaces no new warning was suppressing nothing (dead), and a load-bearing one is rejected. (`autoImplicit`,
  1 flag, is excluded — removing `autoImplicit false` re-enables a *more permissive* mode, wrong-direction.)
- **Cycle 4 — linter-disable `set_option` removal (143 flags / 63 files swept): 2 removable, 141 load-bearing.**
  Same pre-filtered-inventory discipline as cycle 3 (dedicated `SWEEP_DIR`, run from `/tmp/reshape-proof`
  against warm oleans, apply from the worktree on sha-match). The 141 load-bearing rejections are the gate
  working as designed — removing the flag surfaces the linter warning it was suppressing, so it is a genuine
  (if upstream-inherited) disable and correctly kept.
  - **2 removable** (both `linter.unusedDecidableInType`, verified by **baseline warning diff** — compile
    `git show HEAD:path` with the flag present vs. the edited bytes with it removed; honest iff NO NEW warning):
    `FiniteNakayamaTatePontryaginNatDeflGenuineNat.lean` (0 warnings either way — truly dead) and
    `CompleteResolutionTateBridgeGroupIsoRelabel.lean` `completeStandardHomComplex_d_apply` (the flag at line
    142 is **mis-scoped** relative to the generated `_apply` lemma — the `unusedDecidableInType` warning
    *already* fires in baseline at L151 with the flag present, so the flag suppresses nothing and removal
    introduces no new warning; a per-file "any warning present = FAIL" check false-alarmed here, the
    baseline-diff oracle cleared it).
  - **Verification lesson.** For linter-flag removal the honest oracle is the **baseline diff**, not per-file
    warning presence: a pre-existing (flag-present) warning that a mis-scoped `in` never covered must not count
    against the removal. Recorded in [[g20-build-certifiable-track]].
  - Dashboard regenerated: set_options 737→735, strict total 910→908 (314 modules). `respectTransparency`
    untouched at 544.
- **RT sealing probe (post-cycle-4, 2026-10-30): the respectTransparency sealing avenue has no yield —
  strict build-certifiable track is COMPLETE.** With `erw` + non-RT `set_option` drained, the only
  remaining strict debt is the 544 `respectTransparency` flags. §G19 scoped these *out for deletion*
  (intrinsic `.implicit` seams); the one untried honest avenue was §G18-style build-arbiter **sealed
  retirement** (`local implicit_reducible … in`, which landed 13 ConnectData flags in PR #57). A bounded
  probe (`scan_flag_seams.py`, build-deadtest + `.implicit` oracle) over **7 small modules**
  (`ShapiroIndIsoFold`, `TateDeltaNegOneSeam`, `CorestrictionTransferShapiro`, `DiagonalDifferentialPos`,
  `CompleteStandardHomologyIsoGroupHomologyNaturality`, `GroupHomologyIsoComparison`, `HomologyGroupIsoBase`)
  measured **0 DEAD / 0 sealable**: every classifiable flag is **LOAD-BEARING** (the proof fails to build
  flag-free — it cannot even be sealed, unlike §G19's ResCupCompat which built flag-free but hid a seam),
  and 3 are entangled harness blind spots (`Fintype (G ⧸ H)`/`Fintype Γ` instance synthesis) which skew
  load-bearing. This broadens §G19's judgment: the **CFT-local** `respectTransparency` family is
  intrinsically load-bearing; the ConnectData pocket (§G18, upstream-mirrored carriers) was the exception.
  **Conclusion:** do not re-pilot RT sealing; the 544 are counted intrinsic debt kept in source for
  upstream-polish. The strict build-certifiable deletion track ends here at **974→908**.
- **Disposition — unmerged, substrate frozen.** Cycles 1–4 of a continuing track. The branch is cut off `main`
  @ `fe0e77a1b` in an isolated worktree and stays an **unmerged PR (#58)** precisely so the local-cft swarm's
  dependency substrate (`main`) stays frozen — a commit to `main` would force the swarm a ~5000-job `cft`
  rebuild. Levers status: `erw` drained (0/n residual); resource-limit `set_option` drained (2/51); linter-disable
  `set_option` drained (2/143). The non-RT `set_option` family is now essentially exhausted (4/194 removable —
  the rest genuinely load-bearing); `respectTransparency` (544) stays out of scope (deletion = hiding). The merge
  decision is deferred until the swarm clears NSW node-4. See [[idle-slots-debt-reduction]],
  [[debt-sidebranch-track]], [[verify-debt-reduction-before-claiming]], [[g20-build-certifiable-track]].
- **Cycle 5 (2026-10-31) ATTEMPTED then REVERTED — a terminal `rfl` is hiding, not removal (Edison's call).**
  A reshape of `ShapiroGlue.map_eq_groupCohomologyIso` dropped its `respectTransparency` flag and closed the
  proof with an explicit terminal `rfl`, on the theory that a default-transparency `rfl` is "strictly stronger"
  than the flag's sub-reducible relaxation (claimed 544→543). **This is debt-hiding, not reduction:** the stored
  term is unchanged and still not defeq-clean at the *reducible* transparency downstream `rw`/`simp` use; the
  terminal `rfl` merely relocates the same permissive defeq check onto a default-transparency tactic, so the
  literal flag string vanishes from the count while the underlying debt remains. Same failure mode as the earlier
  `rw→exact` hide ([[verify-debt-reduction-before-claiming]]). **Reverted (this commit reverts `615e1086d`);
  count restored 543→544 / strict 907→908**; the flag-present ShapiroGlue recompiled green vs warm oleans.
  **Binding rule for genuine `respectTransparency` removal:** reshape the *construction / stored term* so the
  defeq holds flag-free under an *ordinary* tactic (plain `rw`/`simp`/`rfl` with no `set_option` and no
  transparency crutch) — e.g. mark a carrier `@[reducible]` where sound, or restructure a def so its normal form
  matches the target — and certify by a flag-free build where the ordinary tactic closes it. A tactic swap that
  only moves the permissive check to a more-unfolding tactic is NOT removal and must not be counted.
- **Cycle 6 (2026-11-02) — FIRST GENUINE `respectTransparency` REDUCTION; reopens the RT track for the
  upstream-carrier class.** `hApp_nsmul` (`…/TateCohomology/Duality/HomRepPrimeToPTorsion.lean`) carried a
  `respectTransparency.types false` flag because its `.implicit` seam `↑(homRep X Y) ≠ hLM X Y` needs the single
  **upstream** carrier `Rep.ihom` unfolded. A **local seal** `attribute [local implicit_reducible] Rep.ihom in`
  above the theorem retires the flag — the §G18 build-arbiter route, now applied to a non-ConnectData seam.
  Build-certified on the frozen-safe `/tmp/g20scratch` symlink-mirror (warm oleans, v4.35.0): **V0** flag-present
  GREEN; **V1** flag-removed + seal GREEN (4 s); **V2** flag-removed + NO seal **RED** (`n • f : ↑(homRep X Y)`
  not defeq `hLM X Y` at `.implicit`) — so the seal is **load-bearing** and the terminal `rfl` is NOT a
  default-transparency escape (the cycle-5 hiding mode would leave V2 green). `seamcheck.py --assume Rep.ihom`:
  `fail_declared 1→0`, `hApp_nsmul` cleared, **no new FAIL rows** (no relocation). The applied worktree file
  recompiles GREEN. Dashboard regenerated mechanically (source-scan): `respectTransparency` **544→543**, strict
  total **908→907** (240 RT modules). **HONEST** per [[implicit-reducible-honest-seam]] (the build is the arbiter
  for a sealed retirement) + [[verify-debt-reduction-before-claiming]] (seamcheck-corroborated, not just green).
- **Reconciling with the post-cycle-4 "RT sealing has no yield" conclusion above — the reversal is SCOPED, not
  total.** That probe tested 7 **CFT-local** small modules whose flags fail to build flag-free *at all* (not even
  sealable). `hApp_nsmul` differs on the axis that matters: its carrier `Rep.ihom` is an **upstream Mathlib** def,
  so it sits in the same class as the §G18 ConnectData pocket (upstream-mirrored carriers) — the stated exception —
  not the CFT-local intrinsic family. "The CFT-local `respectTransparency` family is intrinsically load-bearing"
  **stands**; what reopens is the **upstream-carrier-dependent declared-seam class**: declared RT seams whose
  minimised `needs` is a single (or few) upstream carrier that `implicit_reducible` can seal. The earlier "strict
  build-certifiable track ends at 974→908 / do not re-pilot RT sealing" verdict is **superseded for this class**
  (Edison GO, 2026-11-02). `seamcheck --assume Rep.ihom` shows `Rep.ihom` is the sole blocker for 6 decls in this
  one module (1 declared + 5 latent) — the class is non-empty; a build-certified **sweep** of the Rep.ihom-dependent
  declared seams across CFT is authorized and in progress (size being measured, per [[measure-dont-guess-estimates]]).
  See [[l0-actual-removal-landscape]] (its "genuine reduction = 0" is now corrected), [[g20-build-certifiable-track]].
- **Cycle 7 (2026-11-02) — debt-NEUTRAL concision golf of the §G3 `ShortComplex/ModuleCat` ForMathlib staged file
  (Edison's refinement; not a debt-reduction cycle — the file was already flag-free).** The §G3 file
  (`CFT/Algebra/Homology/ShortComplex/ModuleCat.lean`, staged for a Mathlib PR) is tightened: `moduleCatCyclesMap`,
  `moduleCatCyclesMap_comp_moduleCatToCycles` and `moduleCatToCycles_range_le_comap` collapse to term-mode /
  one-line `simpa`/`ext` proofs; a new helper `moduleCatCyclesMap_comp_moduleCatToCycles_apply` is extracted;
  `moduleCatLeftHomologyMapData` gains `@[implicit_reducible]` and drops its now-redundant `commi := rfl` /
  `commπ := rfl` fields (autoParam-discharged to the same proofs); the `…_mkQ` element-wise proof compresses
  four `have` ladders into one simp-driven `rw` + `simp` (net −20 lines, 19 ins / 39 del). **Invariants preserved:**
  the file stays **flag-free** (no `respectTransparency`); both `attribute [local implicit_reducible]
  moduleCatLeftHomologyData in` seals (the §G3 honest-seam idiom) are retained; the π restatement
  `moduleCatHomologyIso_hom_homologyMap_π` is **KEPT** (Edison reversed an in-flight deletion — its 4 consumer sites
  in `FlexibilityLayerCompact` / `ConcreteLayerTransition` / `PresentationBridgeNegOne` are untouched). Public
  interface preserved + extended (decl name-set diff: **0 dropped, 1 added**), so no importer can break.
  **Certified** by standalone recompile against the frozen-safe `/tmp/g20scratch` warm oleans (the file imports only
  `Mathlib.Algebra.Homology.ShortComplex.ModuleCat`): `lake env lean` **rc=0, zero warnings** — the two style-linter
  nits in the raw golf (`:133` longLine, a mkQ `rw` continuation-whitespace nit) were fixed by reflowing the `rw`
  block + trailing-whitespace strip. **No count move:** `respectTransparency` 543 / strict total 907 unchanged.
  Pushed to PR #58 (push ≠ merge; the merge-hold to Lean v4.36.0 on both repos stands). See
  [[decl-scoped-instance-conversion]], [[implicit-reducible-honest-seam]].

---

### Consolidation (2026-11-04) — §G20 (PR #58) + §G21 catalogue (PR #59) + §G21 `quotientToInvariantsFunctor` seals (PR #60) merged onto one branch

Per Edison's 2026-11-04 instruction ("merge #60 with #58, close #59 since #60 depends on it"),
PR #60 (`debt/g21-qtif-seal`) and the §G21 catalogue commit (`debt/g20-l0-catalogue` = PR #59) were
merged onto `debt/g20-build-certifiable` (PR #58). #59 and #60 are now **closed**; their content rides
on #58, which **stays HELD unmerged to `main`** until the Lean v4.36.0 bump on both CFT_clean and
local-cft (the §G20 hold is unchanged — this merge does not touch `main`). **Each entry below records
the delta its own branch measured independently off `main` @ `fe0e77a1b`**, so the §G20 and §G21
headers are per-branch records, not sequential state. On the consolidated branch the combined
mechanical recount (`generate.py`, source scan only, no build) is **`respectTransparency` 544→528**
(16 upstream-mirrored / **512 removable**) and **strict total 974→892** — the authoritative current
state is `dashboard/SUMMARY.md`. (Arithmetic: §G20's single `Rep.ihom` seal 544→543, then §G21's 15
`Rep.quotientToInvariantsFunctor` seals 543→528; §G20's 62 `erw→rw` + 4 `set_option` reductions take
strict 974→907, then the 15 seals −15 → 892.) ([[verify-debt-reduction-before-claiming]])

---

### G21. L0 lever-candidate catalogue — first per-carrier reshape: `Rep.quotientToInvariantsFunctor` sole-blocker family — **15 honest seals**, `respectTransparency` 544→529, strict total 974→959 (branch `debt/g21-qtif-seal`, stacked on `debt/g20-l0-catalogue` = PR #59, **HELD for v4.36.0**, 2026-11-04)

- **The catalogue (PR #59, the map).** `dashboard/g20-l0-catalogue.md` (the §G21 deliverable) screens all **245**
  RT-flagged modules at `.implicit` (`seamcheck.py --repo /tmp/g20scratch`, min-mode): **407 flag-guarded,
  load-bearing, default-ok `respectTransparency` lever candidates** (428 declared&default-ok seam rows; 407 carry a
  removable flag), **clustered on a small recurring carrier set** — overturning the prior "nearly dry" verdict. (The
  earlier §G19 scout-pilot found the *deletion* approach over-counts — scout-DEAD rows are default-build-green, not
  `.implicit`-dead — and was abandoned; the §G20 build-certifiable track established the V2-first gate on an isolated
  worktree; both are folded into the §G21 catalogue.) The single highest-leverage carrier is
  `Rep.quotientToInvariantsFunctor` — **15 sole-blocker rows / 58 total** — which the OLD screening wrongly wrote off
  as an un-taggable *structure projection*. This PR is the first per-carrier reduction derived from that map.

- **Build-certification (the V2-FIRST gate).** Each of the 15 sole-blocker sites passed, on the frozen-safe
  `/tmp/g20scratch` symlink-mirror (warm oleans, operator-run, never on the frozen `/tmp/reshape-proof` substrate),
  reverting between tests: **V0** (flag present) → green baseline; **V2** (flag removed, NO seal) → **RED** = genuinely
  load-bearing (a green here would be a DEAD easy-removal, out of scope); **V1** (flag removed + `attribute [local
  implicit_reducible] Rep.quotientToInvariantsFunctor in` above the decl) → **GREEN** = honest seal; harness positive
  control (`theorem _ : False := by trivial` → RED) proves the toolchain re-elaborates (not a cache hit); and
  `seamcheck --assume Rep.quotientToInvariantsFunctor` clears the site with **no relocation** (no new FAIL rows). What
  this certifies: the `implicit_reducible` lever reaches upstream **named defs** broadly — `Rep.quotientToInvariantsFunctor`
  is a plain functor `def`, not a structure projection, so Lean accepts the attribute and the seal holds. This reverses
  the prior "ours-thin-wrapper-only / `quotientToInvariantsFunctor` blocked" thesis ([[implicit-reducible-lever-reach]]).

- **The 15 sites (12 modules; decl line, seal is the `… in` attribute guarding it).**

  | module | decl | line |
  |---|---|---:|
  | `ClassFormations/IhomDimShiftDeflationDelta` | `genuineDeflationTransport_tateδ_naturality` | 227 |
  | `ClassFormations/TateProfiniteSeamZeroDeltaLayerIndep` | `tateProfiniteTransition_comp_δPSeamFixedLayer` | 103 |
  | `ContCohomology/ContinuousInfResDimShiftSES` | `layerInfResSESaX1CohMap_refl` | 1832 |
  | `ContCohomology/ContinuousInfResDimShiftSES` | `layerInfResSESaX1CohMap_comp` | 1842 |
  | `ContCohomology/Cup/CompatDeflLayerBothProfinite` | `deflLayer_chainLeibniz_both_profinite` | 496 |
  | `ContCohomology/Cup/CompatDeflLayerBothProfiniteNegOne` | `deflLayer_chainLeibniz_both_profinite_negOne` | 335 |
  | `ContCohomology/Cup/TatePosDeltaReconcile` | `tateProfiniteι_comp_δPosDisc_layer` (lemma) | 155 |
  | `ContCohomology/TateConnecting` | `tateProfiniteNormGen_delta_layer_res_naturality` | 1331 |
  | `ContCohomology/TateConnecting` | `tateProfinitePadicLES_comp_zero₃_seamZero` | 1811 |
  | `ContCohomology/TateLES` | `tateProfinitePadicLES_comp_zero₃` | 959 |
  | `ContCohomology/TateSeamH1System` | `tateδ_tateInflationMapH1_range_eq_layerδ` | 492 |
  | `ContCohomology/TateSeamH1System` | `seamConnectingNatTrans_app_range_eq_layerδ` | 511 |
  | `TateCohomology/Duality/GeneralBijectivityOnePrimaryLowerExactRows` | `tateProfiniteMap_g_comp_π_comp_layerδ` | 270 |
  | `TateCohomology/InflationRestriction` | `transgressionHigher_succ` | 2324 |
  | `ContCohomology/TateDeltaDeflationZeroOne` | `tateδ_comp_deflationTateZero_inflation` (crux) | 119 |

- **Honesty gate + ledger.** All 15 are **Prop-valued** `theorem`/`lemma`s. A decl-scoped `[local implicit_reducible]
  <def> in <decl>` seal grants implicit transparency on one upstream def for one decl — strictly weaker than the global
  `respectTransparency false` flag — and affects **only that decl's proof elaboration**; by proof-irrelevance the
  exported statement is unchanged, so there is **no downstream blast radius** beyond the 12 edited modules. Each module
  builds green with its seal(s); the 3 multi-site modules (`ContinuousInfResDimShiftSES`, `TateConnecting`,
  `TateSeamH1System`) build green with both seals combined. For a sealed retirement the **build is the arbiter, not
  seamcheck** ([[implicit-reducible-honest-seam]]). Mechanical gate: `generate.py` (which counts `respectTransparency`
  by scanning source) recomputes the dashboard **544→529** (−15 exactly), removable **528→513**, strict total
  **974→959** — the honest count ([[verify-debt-reduction-before-claiming]]). Flags are *sealed*, never deleted or
  `rfl`-cast; deletion of a CFT-local flag remains hiding and out of scope.

- **Disposition.** First of the per-carrier reshape PRs the §G21 catalogue recommends, ranked by leverage (next:
  `CharacterModule`, `CategoryTheory.ihom`). **HELD** unmerged until the Lean v4.36.0 bump on both CFT_clean and
  local-cft, stacked on `debt/g20-l0-catalogue` (#59). See [[implicit-reducible-lever-reach]],
  [[implicit-reducible-honest-seam]], [[l0-actual-removal-landscape]], [[verify-debt-reduction-before-claiming]].

### G22. L0 per-carrier reshape #2: `CharacterModule` sole-blocker family — **5 honest seals**, `respectTransparency` 528→523, strict total 892→887 (on `debt/g20-build-certifiable` = PR #58, **HELD for v4.36.0**, 2026-11-04)

- **The carrier (catalogue §5).** `CharacterModule` (Mathlib's Pontryagin-dual functor `A ↦ (A →+ ℚ/ℤ)` — a
  plain `def`, not a structure projection) is the second-ranked per-carrier lever: **5 sole-blocker rows / 11
  total**. All 5 sole sites are `nakayamaTateDualIso_*_naturality` naturality lemmas in
  `CFT/NumberTheory/ClassFieldTheory/ClassFormations/`, each guarded by a `respectTransparency.types false in` flag.

- **The 5 sites (decl line in the merged tree; the seal is the `… in` attribute replacing the flag that guarded it).**

  | module | decl | line |
  |---|---|---:|
  | `ClassFormations/DeflationForwardMorphismNTNat` | `nakayamaTateDualIso_deflMor_naturality` | 193 |
  | `ClassFormations/FiniteNakayamaTatePontryaginNatDefl` | `nakayamaTateDualIso_deflation_naturality` | 325 |
  | `ClassFormations/FiniteNakayamaTatePontryaginNatDeflGenuineNat` | `nakayamaTateDualIso_deflationGenuine_naturality` | 340 |
  | `ClassFormations/FiniteNakayamaTatePontryaginNatInfl` | `nakayamaTateDualIso_inflation_naturality` | 168 |
  | `ClassFormations/InflationForwardMorphismNTNat` | `nakayamaTateDualIso_infMor_naturality` | 270 |

- **Build-certification (V2-FIRST gate, operator-run on `/tmp/g20scratch`, frozen substrate never mutated).** For
  every site: **V0** (flag present) green; **V2** (flag removed, no seal) → **RED** (load-bearing, not a DEAD
  easy-removal); **V1** (`attribute [local implicit_reducible] CharacterModule in` above the decl) → **GREEN**
  (3864–3877 jobs). Positive control: `theorem _ : False := by trivial` injected into site 1 → **RED** (`Tactic
  assumption failed, ⊢ False`), proving the toolchain genuinely re-elaborates (GREEN is not a cache hit). The exact
  committed worktree bytes were then re-built green against warm oleans (3864–3877 jobs each; site 3 differs from the
  frozen base by the §G20 Cycle-4 dead-flag deletion, so its bytes were certified directly). V0 restored green after
  each.

- **Seamcheck corroboration (`--repo /tmp/g20scratch`, min-mode).** Baseline (no `--assume`): all 5 FAIL at
  `.implicit` with **`needs = ['CharacterModule']` exactly**, `declared = True`, `needs_ours = []` — CharacterModule
  is the sole upstream carrier, no CFT-local lever involved; `top_unfolded_consts` ranks `CharacterModule` #1.
  What-if `--assume CharacterModule`: all 5 **PASS** with **no relocation** (`fail_declared` 4→0; the residual
  `fail_hidden` rows are pre-existing intrinsic seams in sibling decls — `LinearMap.toAddMonoidHom`,
  `AddMonoidHom.toMultiplicative` — untouched by this seal).

- **Honesty + ledger.** All 5 are **Prop-valued**; a decl-scoped `[local implicit_reducible] CharacterModule in`
  seal is strictly weaker than the global flag and affects only that decl's proof elaboration → **no downstream blast
  radius** beyond the 5 edited modules (proof-irrelevance). Flags are *sealed*, never deleted or `rfl`-cast. Mechanical
  gate: `generate.py` source-scan recomputes the dashboard **`respectTransparency` 528→523** (−5 exactly), removable
  **512→507**, upstream-mirrored held 16, **strict total 892→887** ([[verify-debt-reduction-before-claiming]]). For a
  sealed retirement the **build is the arbiter** ([[implicit-reducible-honest-seam]]).

- **Disposition.** Second per-carrier reshape, committed directly onto `debt/g20-build-certifiable` (PR #58) on top
  of the 2026-11-04 consolidation. Cumulative genuine L0 reduction now **21** (1 `Rep.ihom` §G20 Cycle 6 + 15 qtif
  §G21 + 5 CharacterModule §G22). The other 6 `CharacterModule` rows (in≤3 / multi-carrier, not sole-blocker) remain
  counted debt. **HELD** unmerged to `main` until the Lean v4.36.0 bump on both repos. Next catalogue target
  landed as §G23 below. See [[implicit-reducible-lever-reach]],
  [[implicit-reducible-honest-seam]], [[l0-actual-removal-landscape]].

### G23. L0 per-carrier reshape #3: `CategoryTheory.ihom` — **3 honest seals (of 5 catalogue "sole" rows; 2 were DEAD)**, `respectTransparency` 523→520, strict total 887→884 (on `debt/g20-build-certifiable` = PR #58, **HELD for v4.36.0**, 2026-11-04)

- **The carrier (catalogue §5, rank-3).** `CategoryTheory.ihom` (Mathlib's internal-hom functor `def`, not a
  structure projection) — catalogue listed **5 sole-blocker / 41 total**. All 5 "sole" rows are in the
  `TateCohomology.Duality` / `TateCohomology.Nakayama.Duality` cluster.

- **V2-FIRST gate found 2 of the 5 are DEAD, not lever-wins — a materially important re-measurement.** Full
  per-site certification on `/tmp/g20scratch` (operator-run, frozen substrate never mutated):

  | module | decl | line | V2 (no seal) | V1 (seal) | verdict |
  |---|---|---:|---|---|---|
  | `Duality/TateLESDeltaRungOneSquare` | `thetaOneDeltaLadderRung_lc` | 244 | **RED** | GREEN 4606j | **LEVER-WIN → sealed** |
  | `Duality/TateLESDeltaRungOneSquare` | `thetaOneDeltaLadderRung` | 149 | **RED** | GREEN 4606j | **LEVER-WIN → sealed** |
  | `Nakayama/Duality` | `evalPairing_map` | 135 | **RED** | GREEN 3009j | **LEVER-WIN → sealed** |
  | `Duality/FiniteLayerCupTNAgreementPos` | `profiniteLayerCup_evalPairing_swapped_eq_nakayamaPairing` | 196 | **GREEN** | — | **DEAD (easy-removal) → skipped, out of scope** |
  | `Nakayama/Duality` | `tateCup_delta_both_eval_step_shiftUp` (private) | 3458 | **GREEN** | — | **DEAD (easy-removal) → skipped, out of scope** |

  The 2 DEAD rows build green with the flag simply removed (no seal needed): their `respectTransparency` flag is
  **not load-bearing**. Per the binding rule "leave the easy removals", they are **neither sealed nor deleted** — the
  flag stays in source as counted debt, surfaced here as a DEAD-easy-removal candidate. This reconfirms
  [[freewin-build-is-arbiter]]: a `seamcheck .implicit` FAIL (the catalogue's "sole-blocker" signal) is **necessary
  but not sufficient** for load-bearingness; the **V2 build is the arbiter**. The catalogue's per-carrier "sole"
  counts are upper bounds on lever-wins until V2-certified.

- **Corroboration (the 3 LEVER-WINs).** `seamcheck` baseline: all 3 FAIL at `.implicit` with
  `needs=['CategoryTheory.ihom']` exactly, `declared=True`, `needs_ours=[]`. `--assume CategoryTheory.ihom`:
  `fail_declared 12→7`, none of the 3 reappear → all PASS, **no relocation**. Positive control for the toolchain's
  re-elaboration was established the same session (§G22) and each site's V2-RED independently demonstrates it.

- **Honesty + ledger.** All 3 are **Prop-valued**; decl-scoped `[local implicit_reducible] CategoryTheory.ihom in`
  seals → no downstream blast radius beyond the 2 edited modules (proof-irrelevance). Committed worktree bytes
  re-built green against warm oleans (TateLESDeltaRungOneSquare 4606j with both seals; Nakayama/Duality 3009j).
  Mechanical gate (`generate.py` source scan): `respectTransparency` **523→520** (−3 exactly), removable 507→504,
  upstream-mirrored held 16, **strict total 887→884**. Build is the arbiter ([[implicit-reducible-honest-seam]]).

- **Disposition.** Third per-carrier reshape, committed directly onto `debt/g20-build-certifiable` (PR #58).
  Cumulative genuine L0 reduction now **24** (1 `Rep.ihom` + 15 qtif + 5 CharacterModule + 3 ihom). **HELD**
  unmerged to `main` until v4.36.0 on both repos. See [[implicit-reducible-lever-reach]],
  [[implicit-reducible-honest-seam]], [[freewin-build-is-arbiter]], [[l0-actual-removal-landscape]].

### G24. L0 per-carrier reshape #4: `groupCohomology.shortComplexH0` — **2 honest seals (both catalogue "sole" rows LEVER-WIN, no DEAD)**, `respectTransparency` 520→518, strict total 884→882 (on `debt/g20-build-certifiable` = PR #58, **HELD for v4.36.0**, 2026-11-04)

- **The carrier (catalogue §5, rank-6).** `groupCohomology.shortComplexH0` (Mathlib's degree-`0` short-complex
  `def`, not a structure projection) — catalogue listed **2 sole-blocker / 16 total**. Both sole rows certified
  LEVER-WIN; unlike §G23, neither was DEAD.

- **V2-FIRST gate (operator-run on `/tmp/g20scratch`, frozen substrate never mutated).**

  | module | decl | line | V2 (no seal) | V1 (seal) | verdict |
  |---|---|---:|---|---|---|
  | `FiniteReciprocity/Inflation` | `inf_zero_eq` | 173 | **RED** | GREEN 3620j | **LEVER-WIN → sealed** |
  | `ContCohomology/ContinuousInfResDimShiftSES` | `H0Iso_inv_comp_map` | 1457 | **RED** | GREEN 2628j | **LEVER-WIN → sealed** |

  Both V2 (flag removed, no seal) go **RED** → load-bearing (not DEAD easy-removals). V1
  (`attribute [local implicit_reducible] groupCohomology.shortComplexH0 in` above the decl) → **GREEN**. Positive
  control for the toolchain's re-elaboration was established §G22; each V2-RED independently demonstrates it.
  **Committed worktree bytes certified:** site 1's bytes are byte-identical to the frozen V1 (no divergence); site 2
  diverges from frozen only at L1828/L1838 (two §G20 `quotientToInvariantsFunctor` seals, downstream-independent of
  the L1452 seal), so its exact committed bytes — all three seals composed — were re-built **GREEN (2628 jobs)**
  against warm oleans, V0 restored.

- **Seamcheck corroboration (`--repo /tmp/g20scratch`).** Baseline (no `--assume`): both decls FAIL at `.implicit`
  with **`needs=['groupCohomology.shortComplexH0']` exactly**, `declared=True`, `needs_ours=[]` — sole upstream
  carrier, no CFT-local lever. What-if `--assume groupCohomology.shortComplexH0`: **`fail_declared` 7→5**, both
  decls PASS, **no relocation** (the residual declared fail `layerInfResSESbGApp_naturality_H0` is a pre-existing
  ~85-carrier intrinsic seam present identically in both runs — assuming one of its 85 carriers does not clear it).

- **Honesty + ledger.** Both are **Prop-valued**; decl-scoped `[local implicit_reducible]
  groupCohomology.shortComplexH0 in` seals → **no downstream blast radius** beyond the 2 edited modules
  (proof-irrelevance). Flags are *sealed*, never deleted or `rfl`-cast. Mechanical gate (`generate.py` source scan):
  `respectTransparency` **520→518** (−2 exactly), removable **504→502**, upstream-mirrored held 16, **strict total
  884→882** ([[verify-debt-reduction-before-claiming]]). Build is the arbiter ([[implicit-reducible-honest-seam]]).

- **Disposition.** Fourth per-carrier reshape, committed directly onto `debt/g20-build-certifiable` (PR #58).
  Cumulative genuine L0 reduction now **26** (1 `Rep.ihom` + 15 qtif + 5 CharacterModule + 3 ihom +
  2 shortComplexH0). The other 14 `groupCohomology.shortComplexH0` rows (multi-carrier, not sole-blocker) remain
  counted debt. **HELD** unmerged to `main` until v4.36.0 on both repos. Next catalogue targets: `FiniteGrp.of`
  (2 sole) and `groupCohomology` (2 sole / 8 in≤3) — each re-certified before sealing. See
  [[implicit-reducible-lever-reach]], [[implicit-reducible-honest-seam]], [[freewin-build-is-arbiter]],
  [[l0-actual-removal-landscape]].

### G25. L0 per-carrier reshape #5: `FiniteGrp.of` — **2 honest seals (both catalogue "sole" rows LEVER-WIN, no DEAD)**, `respectTransparency` 518→516, strict total 882→880 (on `debt/g20-build-certifiable` = PR #58, **HELD for v4.36.0**, 2026-11-04)

- **The carrier (catalogue §5).** `FiniteGrp.of` (Mathlib's bundled-object constructor for the category of
  finite groups — a plain `def`, not a structure projection) — catalogue listed **2 sole-blocker / 2 declared /
  8 total**. Both sole rows certified LEVER-WIN; neither was DEAD. Confirms the [[implicit-reducible-lever-reach]]
  plain-`def` reach once more, this time on a bundled-category constructor.

- **V2-FIRST gate (operator-run on `/tmp/g20scratch`, frozen substrate never mutated).** Both sites are the A-side
  layer-dual *functor-form* naturality lemmas in the cofinal / per-`U` positive-layer Nakayama–Tate cluster; both
  guarding flags are the **`.types`** variant; both files **byte-identical to the frozen substrate** (so the
  frozen cert == worktree cert).

  | module | decl | line | flag@ | V2 (no seal) | V1 (seal) | verdict |
  |---|---|---:|---:|---|---|---|
  | `ClassFormations/CofinalLayerHomTNPos` | `cofinalHomSidePosLayerASideEquiv_naturality_aSide` | 491 | 485 | **RED** | GREEN 3894j | **LEVER-WIN → sealed** |
  | `ClassFormations/LayerHomTNPosPerU` | `homSidePosLayerASideEquiv_naturality_aSide` | 469 | 462 | **RED** | GREEN 3887j | **LEVER-WIN → sealed** |

  Both V2 (flag removed, no seal) go **RED** → load-bearing (not DEAD easy-removals). V1
  (`attribute [local implicit_reducible] FiniteGrp.of in` above the decl) → **GREEN**. Positive control for the
  toolchain's re-elaboration was established §G22; each V2-RED independently demonstrates it. **Committed worktree
  bytes certified:** `CofinalLayerHomTNPos` `public import`s `LayerHomTNPosPerU`, so the exact committed bytes —
  **both seals composed** — were re-built by compiling the downstream module **GREEN (3894 jobs)** against warm
  oleans, V0 symlinks + oleans restored after.

- **Seamcheck corroboration (`--repo /tmp/g20scratch`, `--cache none`).** Baseline (no `--assume`): each decl FAILs
  at `.implicit` with **`needs=['FiniteGrp.of']` exactly**, `declared=True`, `default-ok` — sole upstream carrier,
  no CFT-local lever. What-if `--assume FiniteGrp.of`: each decl PASSes, `fail_declared` for its module **1→0**,
  **no relocation**. *(Note: the first combined two-module run under `--jobs 2` gave `CofinalLayerHomTNPos`
  `checked=0` — a dependency-ordering artifact, the downstream module's import olean not ready when its concurrent
  check fired; re-running that module **alone under `--jobs 1`** measured it correctly: declared-fail
  `needs=['FiniteGrp.of']` → cleared, no relocation. Not a refutation — a non-measurement. Run import-dependent
  module pairs serially for clean seamcheck corroboration.)*

- **Honesty + ledger.** Both are **Prop-valued**; decl-scoped `[local implicit_reducible] FiniteGrp.of in` seals →
  **no downstream blast radius** beyond the 2 edited modules (proof-irrelevance). Flags are *sealed*, never deleted
  or `rfl`-cast. Mechanical gate (`generate.py` source scan): `respectTransparency` **518→516** (−2 exactly, set_options
  709→707), removable **502→500**, upstream-mirrored held 16, **strict total 882→880**
  ([[verify-debt-reduction-before-claiming]]). Build is the arbiter ([[implicit-reducible-honest-seam]]).

- **Disposition.** Fifth per-carrier reshape, committed directly onto `debt/g20-build-certifiable` (PR #58).
  Cumulative genuine L0 reduction now **28** (1 `Rep.ihom` + 15 qtif + 5 CharacterModule + 3 ihom +
  2 shortComplexH0 + 2 FiniteGrp.of). The other 6 `FiniteGrp.of` rows (2 hidden `declared=False` + multi-carrier,
  not sole-blocker) remain counted debt. **HELD** unmerged to `main` until v4.36.0 on both repos. Next catalogue
  target: `groupCohomology` (2 sole: `ShapiroGlue::map_eq_groupCohomologyIso`,
  `ShapiroGlue::groupCohomologyIso_inv_naturality_general`; + 6 in≤3 bundle rows that may need multi-carrier seals)
  — each re-certified before sealing. See [[implicit-reducible-lever-reach]], [[implicit-reducible-honest-seam]],
  [[freewin-build-is-arbiter]], [[l0-actual-removal-landscape]].

### G26. L0 per-carrier reshape #6: `groupCohomology` (single-carrier sole rows) — **2 honest seals (both catalogue "sole" rows LEVER-WIN, no DEAD)**, `respectTransparency` 516→514, strict total 880→878 (on `debt/g20-build-certifiable` = PR #58, **HELD for v4.36.0**, 2026-11-04)

- **The carrier (catalogue §5).** `groupCohomology` (Mathlib's group-cohomology `def`, not a structure projection) —
  catalogue listed **2 sole / 8 in≤3 / 61 total**. This cycle seals the **2 single-carrier sole rows** only; both
  LEVER-WIN, neither DEAD. (Distinct from `groupCohomology.functor`, which is NOT-CLEAN-SEAL / over-solves,
  upstream-suggestions §3 — not touched here.)

- **V2-FIRST gate (operator-run on `/tmp/g20scratch`, frozen substrate never mutated).** Both sites are in the
  `ShapiroGlue` module; both guarding flags are the **non-`.types`** variant; file byte-identical to frozen.

  | module · decl | decl@ | flag@ | V2 (no seal) | V1 (seal) | verdict |
  |---|---:|---:|---|---|---|
  | `ShapiroGlue` · `map_eq_groupCohomologyIso` | 452 | 444 | **RED** | GREEN 2490j | **LEVER-WIN → sealed** |
  | `ShapiroGlue` · `groupCohomologyIso_inv_naturality_general` | 432 | 424 | **RED** | GREEN 2490j | **LEVER-WIN → sealed** |

  Both V2 (flag removed, no seal) go **RED** → load-bearing. V1 (`attribute [local implicit_reducible]
  groupCohomology in` above the decl) → **GREEN**. Positive control established §G22. **Committed worktree bytes
  certified:** both seals are in the same module, so the exact committed bytes (**both seals composed**) were
  re-built **GREEN (2490 jobs)**, V0 restored.

- **Seamcheck corroboration (`--repo /tmp/g20scratch`, `--cache none`, `--jobs 1`).** Baseline: both decls FAIL at
  `.implicit` with **`needs=['groupCohomology']` exactly**, `declared=True`, `default-ok` — sole upstream carrier.
  What-if `--assume groupCohomology`: both PASS, **`fail_declared` 7→5**, **no relocation**. The 5 residual declared
  fails in `ShapiroGlue` (`barChangeOfGroupComp_comm`, `groupCohomologyIso_barResolution_hom`,
  `groupCohomologyIsoExt_inv_naturality'`, `barResolution_homologyπ_comp_groupCohomologyIso_inv_H0Iso`,
  `barResolution_augmentation_single`) are **multi-carrier** rows (need `Rep.barResolution` / `HomotopyEquiv.ofIso` /
  `isoOfQuasiIsoAt` / … in addition), identical in both runs — counted debt for a later multi-carrier sub-cycle.

- **Honesty + ledger.** Both are **Prop-valued**; decl-scoped `[local implicit_reducible] groupCohomology in` seals →
  **no downstream blast radius** beyond the edited module (proof-irrelevance). Flags are *sealed*, never deleted or
  `rfl`-cast. Mechanical gate (`generate.py` source scan): `respectTransparency` **516→514** (−2 exactly, set_options
  707→705), removable **500→498**, upstream-mirrored held 16, **strict total 880→878**
  ([[verify-debt-reduction-before-claiming]]). Build is the arbiter ([[implicit-reducible-honest-seam]]).

- **Disposition.** Sixth per-carrier reshape, committed directly onto `debt/g20-build-certifiable` (PR #58).
  Cumulative genuine L0 reduction now **30** (1 `Rep.ihom` + 15 qtif + 5 CharacterModule + 3 ihom +
  2 shortComplexH0 + 2 FiniteGrp.of + 2 groupCohomology). The 6 multi-carrier `groupCohomology` in≤3 bundle rows
  (`ShapiroGlue`/`ShapiroResidual`/`ShapiroUnitBridge`/`TateResCorBridge`) remain counted debt — two of them touch
  `groupCohomology.functor` (NOT-CLEAN-SEAL) / `tateComplexFunctor` (bundled projection), so they need per-row carrier
  selection, not a blanket seal. **HELD** unmerged to `main` until v4.36.0 on both repos. Next: the multi-carrier
  `[groupCohomology, Rep.barResolution]` sub-cycle (both carriers are landed single-carrier LEVER-WINs), each
  re-certified before sealing. See [[implicit-reducible-lever-reach]], [[implicit-reducible-honest-seam]],
  [[freewin-build-is-arbiter]], [[l0-actual-removal-landscape]].

---

### G27. L0 per-carrier reshape #7 (FIRST multi-carrier): `[groupCohomology, Rep.barResolution]` — **2 honest seals (both 2-carrier in≤3 rows LEVER-WIN, no DEAD)**, `respectTransparency` 514→512, strict total 878→876 (on `debt/g20-build-certifiable` = PR #58, **HELD for v4.36.0**, 2026-11-04)

- **The carriers (catalogue §5).** First **multi-carrier** reshape: a 2-carrier seal `attribute [local
  implicit_reducible] groupCohomology Rep.barResolution in`. Both carriers are already-landed single-carrier
  LEVER-WINs (`groupCohomology` §G26; `Rep.barResolution` §G20/§4). This cycle seals the 2 rows whose `.implicit`
  seam needs **exactly** `{groupCohomology, Rep.barResolution}` (2-element needs set ⇒ both carriers genuinely
  required, seamcheck `--upstream` min default). Both LEVER-WIN, neither DEAD.

- **V2-FIRST gate (operator-run on `/tmp/g20scratch`, frozen substrate never mutated).** Sites in two
  import-independent modules (`ShapiroGlue` imports neither `ShapiroResidual` nor vice versa); both guarding flags
  the non-`.types` variant.

  | module · decl | decl@ | flag@ | V2 (no seal) | V1 (2-carrier seal) | verdict |
  |---|---:|---:|---|---|---|
  | `ShapiroGlue` · `barResolution_homologyπ_comp_groupCohomologyIso_inv_H0Iso` | 929 | 910 | **RED** | GREEN 2490j | **LEVER-WIN → sealed** |
  | `ShapiroResidual` · `homologyMap_Theta_comp_barComparison_residual` | 71 | 51 | **RED** | GREEN 2569j | **LEVER-WIN → sealed** |

  Both V2 (flag removed, no seal) go **RED** → load-bearing. V1 (2-carrier seal) → **GREEN**. **Committed worktree
  bytes certified:** `ShapiroGlue`'s committed bytes compose **3 seals** (the 2 §G26 `groupCohomology` seals @424 /
  @444 + this §G27 2-carrier seal @910) → **GREEN (2490 jobs)**; `ShapiroResidual`'s committed bytes compose the
  §G27 2-carrier seal @51 **+ the prior `erw`→`rw` divergence @242** → **GREEN (2569 jobs)**, V0 restored on both.

- **Seamcheck corroboration (`--repo /tmp/g20scratch`, `--cache none`, `--jobs 1` serial — modules are
  import-independent but run serially per the §G25 dependency-ordering rule).** Baseline: both decls FAIL at
  `.implicit` with **`needs={groupCohomology, Rep.barResolution}` exactly** (2-element), `declared=True`,
  `default-ok`. What-if `--assume groupCohomology,Rep.barResolution`: both §G27 targets **CLEAR**, `fail_declared`
  **9→5**, **no relocation** (`[]`). (The other 2 cleared rows — `groupCohomologyIso_inv_naturality_general`,
  `map_eq_groupCohomologyIso` — are the §G26 single-carrier seals, cleared because the assumed set contains
  `groupCohomology`; the frozen substrate is pre-#58 so they still read as declared-fail there.) The residual
  declared-fails (`barChangeOfGroupComp_comm`, `groupCohomologyIso_barResolution_hom`,
  `groupCohomologyIsoExt_inv_naturality'`, `barResolution_augmentation_single`, `tateSh_hom_comp_iso`) are **larger
  multi-carrier / bundled-functor** rows (need `HomotopyEquiv.ofIso` / `isoOfQuasiIsoAt` / `tateComplexFunctor` /
  `HomologicalComplex.single` / … in addition), identical in both runs — counted debt.

- **Honesty + ledger.** Both are **Prop-valued**; decl-scoped 2-carrier seals → **no downstream blast radius**
  beyond the edited modules (proof-irrelevance). Flags are *sealed*, never deleted or `rfl`-cast. Mechanical gate
  (`generate.py` source scan): `respectTransparency` **514→512** (−2 exactly, set_options 705→703), removable
  **498→496**, upstream-mirrored held 16, **strict total 878→876** ([[verify-debt-reduction-before-claiming]]).
  Build is the arbiter ([[implicit-reducible-honest-seam]]).

- **Disposition.** Seventh per-carrier reshape — **first multi-carrier** — committed directly onto
  `debt/g20-build-certifiable` (PR #58). Cumulative genuine L0 reduction now **32** (1 `Rep.ihom` + 15 qtif +
  5 CharacterModule + 3 ihom + 2 shortComplexH0 + 2 FiniteGrp.of + 2 groupCohomology +
  2 `[groupCohomology, Rep.barResolution]`). The remaining 4 multi-carrier `groupCohomology` in≤3 bundle rows
  (`ShapiroGlue`::`groupCohomologyIsoExt_inv_naturality'`; `ShapiroUnitBridge`::`functor_map_unit_comp_coindIso`;
  `TateResCorBridge`::{`coindIso_zero_eq_homologyMap_coindBarShapiroCochainMap`,
  `tateCohomologyCoindIso_zero_opcyclesSeam`}) remain counted debt — two touch `groupCohomology.functor`
  (NOT-CLEAN-SEAL) / `tateComplexFunctor` (bundled projection), needing per-row carrier selection not a blanket
  seal. **HELD** unmerged to `main` until v4.36.0 on both repos. See [[implicit-reducible-lever-reach]],
  [[implicit-reducible-honest-seam]], [[freewin-build-is-arbiter]], [[l0-actual-removal-landscape]].

---

### G28. L0 per-carrier reshape #8 (multi-carrier, 3-carrier rows): `[groupCohomology, isoOfQuasiIsoAt, HomotopyEquiv.ofIso]` + `[groupCohomology, Rep.barResolution, HomologicalComplex.homologyMapIso]` — **2 honest seals (both 3-carrier in≤3 rows LEVER-WIN, no DEAD)**, `respectTransparency` 512→510, strict total 876→874 (on `debt/g20-build-certifiable` = PR #58, **HELD for v4.36.0**, 2026-11-04)

- **The carriers (catalogue §5).** Two of the 4 remaining multi-carrier `groupCohomology` in≤3 bundle rows. Each
  row's extra carriers beyond `groupCohomology` are **plain upstream `def`s** — this cycle **build-certifies three
  new sealable carriers**: `isoOfQuasiIsoAt`, `HomotopyEquiv.ofIso` (`HomotopyEquiv.ofIso`), and
  `HomologicalComplex.homologyMapIso`. The 2 *other* remaining rows — `ShapiroUnitBridge`@143 (extra carrier
  `groupCohomology.functor`, NOT-CLEAN-SEAL) and `TateResCorBridge`@658 (extra carrier `tateComplexFunctor`,
  bundled projection) — stay counted debt (per-row carrier selection, not a blanket seal).

- **V2-FIRST gate (operator-run on `/tmp/g20scratch`, frozen substrate never mutated).** Sites in two
  import-independent modules; both guarding flags the non-`.types` variant.

  | module · decl | decl@ | flag@ | carriers | V2 | V1 | verdict |
  |---|---:|---:|---|---|---|---|
  | `ShapiroGlue` · `groupCohomologyIsoExt_inv_naturality'` | 374 | 366 | `groupCohomology isoOfQuasiIsoAt HomotopyEquiv.ofIso` | **RED** | GREEN 2490j | **LEVER-WIN** |
  | `TateResCorBridge` · `coindIso_zero_eq_homologyMap_coindBarShapiroCochainMap` | 129 | 109 | `groupCohomology Rep.barResolution HomologicalComplex.homologyMapIso` | **RED** | GREEN 2573j | **LEVER-WIN** |

  Both V2 (flag removed, no seal) go **RED** → load-bearing. V1 (3-carrier seal) → **GREEN**. **Committed worktree
  bytes certified:** `ShapiroGlue`'s committed bytes compose **4 seals** (§G28 @366 + 2 §G26 `groupCohomology`
  @424/@444 + §G27 2-carrier @910) → **GREEN (2490 jobs)**; `TateResCorBridge`'s committed bytes compose the §G28
  3-carrier seal @109 **+ a prior `erw`→`rw` split @236-238** → **GREEN (2573 jobs)**, V0 restored on both.

- **Seamcheck corroboration (`--repo /tmp/g20scratch`, `--cache none`, `--jobs 1`, per-module serial).** Glue
  target `groupCohomologyIsoExt_inv_naturality'` baseline-FAILs with **`needs={groupCohomology, isoOfQuasiIsoAt,
  HomotopyEquiv.ofIso}` exactly** (3-element), `declared=True`, `default-ok`; `--assume` of those 3 **CLEARS** it,
  `fail_declared` **7→4**, **no relocation**. TateResCorBridge target `coindIso_zero_eq_homologyMap_coindBarShapiroCochainMap`
  baseline-FAILs with **`needs={groupCohomology, Rep.barResolution, HomologicalComplex.homologyMapIso}` exactly**;
  `--assume` of those 3 **CLEARS** it, **no relocation**. 3-element needs sets ⇒ all three carriers genuinely
  required per row (seamcheck min default).

- **Honesty + ledger.** Both are **Prop-valued**; decl-scoped 3-carrier seals → **no downstream blast radius**
  beyond the edited modules (proof-irrelevance). Flags are *sealed*, never deleted or `rfl`-cast. Mechanical gate
  (`generate.py` source scan): `respectTransparency` **512→510** (−2 exactly, set_options 703→701), removable
  **496→494**, upstream-mirrored held 16, **strict total 876→874** ([[verify-debt-reduction-before-claiming]]).
  Build is the arbiter ([[implicit-reducible-honest-seam]]).

- **Disposition.** Eighth per-carrier reshape, committed directly onto `debt/g20-build-certifiable` (PR #58).
  Cumulative genuine L0 reduction now **34** (1 `Rep.ihom` + 15 qtif + 5 CharacterModule + 3 ihom +
  2 shortComplexH0 + 2 FiniteGrp.of + 2 groupCohomology + 2 `[groupCohomology, Rep.barResolution]` +
  2 `[groupCohomology, {isoOfQuasiIsoAt, HomotopyEquiv.ofIso} / {Rep.barResolution, HomologicalComplex.homologyMapIso}]`).
  The `groupCohomology` multi-carrier in≤3 family is now **4-of-6 sealed** (§G27 ×2 + §G28 ×2); the last 2 rows
  (`ShapiroUnitBridge::functor_map_unit_comp_coindIso`@143 → `groupCohomology.functor`,
  `TateResCorBridge::tateCohomologyCoindIso_zero_opcyclesSeam`@658 → `tateComplexFunctor`) stay counted debt
  (NOT-CLEAN-SEAL / bundled projection). **HELD** unmerged to `main` until v4.36.0 on both repos. See
  [[implicit-reducible-lever-reach]], [[implicit-reducible-honest-seam]], [[freewin-build-is-arbiter]],
  [[l0-actual-removal-landscape]].

---

### G29. L0 per-carrier reshape #9 (new carriers `Representation.trivial` + `Representation.tprod`, mixed sole + multi-carrier in≤3): — **4 honest seals LEVER-WIN + 1 NOT-CLEAN-SEAL kept as debt**, `respectTransparency` 510→506, strict total 874→870 (on `debt/g20-build-certifiable` = PR #58, **HELD for v4.36.0**, 2026-11-04)

- **The carriers (catalogue §5).** The two §5 `projected (plain def — likely sealable)` rows, now **build-certified
  sealable** — `Representation.trivial` (1 sole / 2 in≤3 / 30 total) and `Representation.tprod` (1 sole / 3 in≤3 /
  50 total). This cycle also **build-certifies three new co-carriers** as sealable plain `def`s: `LinearMap.ofClass`,
  `CategoryTheory.Functor.mapProjectiveResolution`, and confirms `Rep.barResolution` in a fresh bundle. **New wrinkle:**
  3 of the 5 guarding flags are the **`respectTransparency.types`** variant (vs §G24–G28's plain variant); both variants
  are counted strict debt and the `implicit_reducible` seal retires either.

- **V2-FIRST gate (operator-run on `/tmp/g20scratch`, frozen substrate never mutated).** Five sites across five
  import-independent modules. decl@ / flag@ are frozen-substrate lines.

  | module · decl | decl@ | flag@ | flag kind | carriers | V2 | V1 | verdict |
  |---|---:|---:|---|---|---|---|---|
  | `HomologyMackeyCoinvariantsBaseChar` · `indTraceCoinv_mk_indVMk` | 223 | 207 | `.types` | `Representation.trivial` | **RED** | GREEN 3281j | **LEVER-WIN** |
  | `DeflationCupProjectionNegOne` · `deflCupProj_negOne_cochain` | 331 | 317 | `.types` | `LinearMap.ofClass Representation.tprod` | **RED** | GREEN 3860j | **LEVER-WIN** |
  | `DeflationCupProjectionNegSucc` · `pull_tateNegCupCochain` | 471 | 451 | `.types` | `LinearMap.ofClass Representation.tprod` | **RED** | GREEN 3860j | **LEVER-WIN** |
  | `HomologyRestrictionShapiroDesc` · `stepCRhsComm` | 2407 | 2405 | plain | `CategoryTheory.Functor.mapProjectiveResolution Rep.barResolution Representation.trivial` | **RED** | GREEN 2513j | **LEVER-WIN** |
  | `CompatDeflLayerBothProfinite` · `botFwdCoeff_cochainCup` | 349 | 345 | `.types` | `Representation.tprod` | **RED** | **RED** `387:2: No goals to be solved` | **NOT-CLEAN-SEAL** |

  All five V2 (flag removed, no seal) go **RED** → every flag load-bearing (no DEAD / easy-removal). Four V1 seals →
  **GREEN**. The fifth (`botFwdCoeff_cochainCup`, the `Representation.tprod` *sole* row): the attribute **is accepted**
  but the seal makes `rw [DiagonalApprox.botRelabel]`@386 fully close the goal, so the trailing `rfl`@387 over-solves —
  identical signature to `groupCohomology.functor` (§3 NOT-CLEAN-SEAL). Retirable only with greenlight-gated proof
  surgery (seal **+** drop the now-redundant terminal `rfl`); **kept as counted debt** this cycle.

- **Committed-bytes cert.** All four sealed modules' worktree bytes materialized into `/tmp/g20scratch` and built
  serially: `HomologyMackeyCoinvariantsBaseChar` **GREEN 3281j**, `DeflationCupProjectionNegOne` **GREEN 3860j**,
  `DeflationCupProjectionNegSucc` **GREEN 3860j**, `HomologyRestrictionShapiroDesc` **GREEN 2513j**; diff vs frozen is
  exactly the four seal lines, V0 symlink + olean restored on all.

- **Seamcheck corroboration (`--repo /tmp/g20scratch`, `--cache none`, `--jobs 1`, per-module serial).** Each target
  baseline-FAILs with its exact minimized needs-set (`declared=True`, `default-ok`); `--assume` of those carriers
  **CLEARS** it with **no relocation**: `indTraceCoinv_mk_indVMk` `needs={Representation.trivial}` (fail_declared 3→2);
  `deflCupProj_negOne_cochain` `needs={LinearMap.ofClass, Representation.tprod}` (2→1); `pull_tateNegCupCochain`
  `needs={LinearMap.ofClass, Representation.tprod}` (2→1); `stepCRhsComm`
  `needs={CategoryTheory.Functor.mapProjectiveResolution, Rep.barResolution, Representation.trivial}` **CLEARED**,
  fail_declared 12→8, **no relocation** (confirmed post-commit — `HomologyRestrictionShapiroDesc` is pathologically slow
  for seamcheck, 82 Prop decls checked, >20 min per probe; its build-arbiter cert V2 red / V1 green 2513j + committed-bytes
  GREEN 2513j already certified the seal per [[implicit-reducible-honest-seam]]). Multi-element needs ⇒ all carriers per
  row genuinely required (seamcheck min default).

- **Honesty + ledger.** All four sealed decls are **Prop-valued**; decl-scoped seals → **no downstream blast radius**
  beyond the edited modules (proof-irrelevance). Flags are *sealed*, never deleted or `rfl`-cast. Mechanical gate
  (`generate.py` source scan): `respectTransparency` **510→506** (−4 exactly, set_options 701→697), removable
  **494→490**, upstream-mirrored held 16, **strict total 874→870** ([[verify-debt-reduction-before-claiming]]).
  Build is the arbiter ([[implicit-reducible-honest-seam]]).

- **Disposition.** Ninth per-carrier reshape, committed directly onto `debt/g20-build-certifiable` (PR #58).
  Cumulative genuine L0 reduction now **38** (1 `Rep.ihom` + 15 qtif + 5 CharacterModule + 3 ihom + 2 shortComplexH0 +
  2 FiniteGrp.of + 2 groupCohomology + 2 `[groupCohomology, Rep.barResolution]` + 2 3-carrier `groupCohomology` rows +
  1 `Representation.trivial` sole + 2 `[LinearMap.ofClass, Representation.tprod]` + 1
  `[mapProjectiveResolution, Rep.barResolution, Representation.trivial]`). The `Representation.tprod` **sole** row
  (`botFwdCoeff_cochainCup`) is **NOT-CLEAN-SEAL** (over-solve), queued as a greenlight candidate for proof surgery in
  `dashboard/upstream-suggestions.md` §3. **HELD** unmerged to `main` until v4.36.0 on both repos. See
  [[implicit-reducible-lever-reach]], [[implicit-reducible-honest-seam]], [[freewin-build-is-arbiter]],
  [[l0-actual-removal-landscape]].

---

### G30. L0 per-carrier reshape #10 (`Rep.ihom` sole row in `CofinalLayerHomTNNonposResidualPrimalMatch`): — **1 honest seal LEVER-WIN; 3 non-targets build-classified (1 DEAD, 2 DEFAULT-FAIL) kept as debt**, `respectTransparency` 506→505, strict total 870→869 (on `debt/g20-build-certifiable` = PR #58, **HELD for v4.36.0**, 2026-11-05)

- **The carrier (catalogue §5).** `Rep.ihom` (2 sole / 2 in≤3 / 41 total; upstream `def`). Its §G20 Cycle-6
  `hApp_nsmul` seal already landed in a *different* module (ModuleCat / HomRepPrimeToPTorsion); this cycle lands the
  **second** sole-blocker row, `ihom_apply_eq_self_of_apply_eq_one` (internal-hom triviality from factor triviality),
  guarded by a `respectTransparency.types` flag. The module `CofinalLayerHomTNNonposResidualPrimalMatch.lean` has four
  such flags; the other three are **not** lever targets (classified below), so this is a one-seal cycle.

- **V2-FIRST gate (operator-run on `/tmp/g20scratch`, frozen substrate never mutated).** decl@ / flag@ are
  frozen-substrate lines (worktree == frozen, byte-identical, confirmed by diff).

  | module · decl | decl@ | flag@ | flag kind | carriers | V2 | V1 | verdict |
  |---|---:|---:|---|---|---|---|---|
  | `CofinalLayerHomTNNonposResidualPrimalMatch` · `ihom_apply_eq_self_of_apply_eq_one` | 402 | 391 | `.types` | `Rep.ihom` | **RED** | GREEN 3971j | **LEVER-WIN** |

  V2 (flag removed, no seal) → **RED** (load-bearing); V1 (`attribute [local implicit_reducible] Rep.ihom in`) → **GREEN**.

- **The other three flags — build-classified, kept as counted debt (maximum-effort investigation, `--assume` lead).**
  The §G30 seamcheck `--assume Rep.ihom` incidentally cleared `cofinalNonposHomSideLayerResidualPrimalMatch` (decl@1059,
  flag@1015) at the `.implicit` oracle even though the population screen labelled it `DEFAULT-FAIL`. The oracle is a
  lead, not the arbiter, so I certified it: **V2 GREEN** (flag-removed builds 3971j) ⇒ it is a **DEAD easy-removal**, not
  load-bearing — the population label was wrong for load-bearingness and V2-FIRST caught the §G19 over-count trap. Left
  untouched as counted debt per the operator *no-easy-removals* rule (removal = hiding / a free −1 for zero insight). The
  remaining two (`…PRE` decl@662 flag@641, `…POST` decl@840 flag@819) were **not** cleared by `--assume Rep.ihom`; §G30c
  certified both **V2 RED** (load-bearing) **+ V1 RED** with a `Rep.ihom` seal (`unsolved goals` @730 / `unsolved goals`
  + application-type-mismatch @879/955) — i.e. load-bearing and **not single-carrier `Rep.ihom`-sealable** (population
  `DEFAULT-FAIL`, deeply-bundled ~75–95-carrier seams); kept as counted debt.

- **Committed-bytes cert.** The sealed module's worktree bytes materialized into `/tmp/g20scratch` and built **GREEN
  3971j**; diff vs frozen is exactly the one seal line @391; V0 symlink + olean restored. Binding arbiter per
  [[implicit-reducible-honest-seam]].

- **Seamcheck corroboration (`--repo /tmp/g20scratch`, `--cache none`, `--jobs 1`).** Baseline: `ihom_apply_eq_self_of_apply_eq_one`
  `needs={Rep.ihom}` (`declared=True`, `default-ok`), fail_declared=4. `--assume Rep.ihom`: **TARGET CLEARED**,
  fail_declared 4→2, **no relocation** (the second cleared row, `cofinalNonposHomSideLayerResidualPrimalMatch`, is the
  DEAD flag@1015 above — an oracle side effect, not a new removal).

- **Honesty + ledger.** The sealed decl is **Prop-valued**; decl-scoped seal → no downstream blast radius
  (proof-irrelevance). Flag *sealed*, never deleted or `rfl`-cast. Mechanical gate (`generate.py` source scan):
  `respectTransparency` **506→505** (−1 exactly), removable **490→489**, upstream-mirrored held 16, **strict total
  870→869** ([[verify-debt-reduction-before-claiming]]). Build is the arbiter ([[implicit-reducible-honest-seam]],
  [[freewin-build-is-arbiter]]).

- **Disposition.** Tenth per-carrier reshape, committed directly onto `debt/g20-build-certifiable` (PR #58).
  Cumulative genuine L0 reduction now **39** (1 `Rep.ihom` §G20 + 15 qtif + 5 CharacterModule + 3 ihom + 2 shortComplexH0 +
  2 FiniteGrp.of + 2 groupCohomology + 2 `[groupCohomology, Rep.barResolution]` + 2 3-carrier `groupCohomology` rows +
  1 `Representation.trivial` sole + 2 `[LinearMap.ofClass, Representation.tprod]` + 1
  `[mapProjectiveResolution, Rep.barResolution, Representation.trivial]` + **1 `Rep.ihom` §G30**). The three non-target
  flags stay as counted debt (1 DEAD + 2 DEFAULT-FAIL), pinned in `dashboard/upstream-suggestions.md` §4. **HELD** unmerged
  to `main` until v4.36.0 on both repos. See [[implicit-reducible-lever-reach]], [[implicit-reducible-honest-seam]],
  [[freewin-build-is-arbiter]], [[intrinsic-seam-keep-flag-in-source]].

---

### G31. L0 per-carrier reshape #11 (worktree-aware frontier batch, carriers `HomologicalComplex.single` / `Rep.barResolution` / `CategoryTheory.Functor.mapProjectiveResolution` / `LinearMap.ofClass`): — **7 honest seals LEVER-WIN across 6 modules; 2 non-targets certified DEAD and kept as debt**, `respectTransparency` 505→498, strict total 869→862 (on `debt/g20-build-certifiable` = PR #58, **HELD for v4.36.0**, 2026-11-05)

- **The frontier (worktree-aware).** Re-screened the frozen §G21 population (49 candidate rows whose `needs ⊆` the
  16 certified-sealable carriers) against the *current worktree* flags: 36 already landed, 3 not-found, **10 unlanded**;
  minus 1 greenlight-pending (`botFwdCoeff_cochainCup`, §G29 NOT-CLEAN-SEAL, upstream-suggestions §3b) = **9 new
  certifiable candidates**. All 9 batch-certified V2-FIRST on `/tmp/g20scratch` (frozen substrate, never mutated):
  **7 LEVER-WIN + 2 DEAD**.

- **V2-FIRST gate (operator-run, `/tmp/g20scratch`).** decl@ / flag@ are frozen-substrate lines (worktree == frozen,
  byte-identical, confirmed by diff); all flags plain `respectTransparency` unless noted.

  | # | module · decl | decl@ | flag@ | carriers | V2 | V1 | verdict |
  |---|---|---:|---:|---|---|---|---|
  | 1 | `FiniteLayerCupTNAgreementPos` · `profiniteLayerCup_evalPairing_swapped_eq_nakayamaPairing` | 196 | 174 | `CategoryTheory.ihom` | **GREEN** | — | **DEAD** |
  | 2 | `HomologyRestrictionShapiroStandardBridge` · `groupHomologyIso_completeStandardRestricted_standardResolution_eq_homologyMap` | 106 | 88 | `HomologicalComplex.single` | **RED** | GREEN 2528j | **LEVER-WIN** |
  | 3 | `Duality` · `tateCup_delta_both_eval_step_shiftUp` (`.types`) | 3458 | 3450 | `CategoryTheory.ihom` | **GREEN** | — | **DEAD** |
  | 4 | `ShapiroUnitBridge` · `cochainsMap_unit_comp_shPhi` | 113 | 106 | `Rep.barResolution` | **RED** | GREEN 2491j | **LEVER-WIN** |
  | 5 | `HomologyRestrictionShapiroDesc` · `D_eq_coinvChangeMap` | 2032 | 2023 | `[mapProjectiveResolution, Rep.barResolution]` | **RED** | GREEN 2513j | **LEVER-WIN** |
  | 6 | `HomologyRestrictionShapiroDesc` · `D_eq_coinvariantsTensor_barMapφ_mk` | 716 | 706 | `[mapProjectiveResolution, Rep.barResolution]` | **RED** | GREEN 2513j | **LEVER-WIN** |
  | 7 | `ShapiroStdBarReshape` · `stdChange_comp_res_isoStd_hom` | 98 | 92 | `[mapProjectiveResolution, Rep.barResolution]` | **RED** | GREEN 2566j | **LEVER-WIN** |
  | 8 | `ShapiroStdChangeOfGroup` · `stdChangeOfGroupChainMap_f_zero` | 87 | 84 | `[mapProjectiveResolution, Rep.barResolution]` | **RED** | GREEN 2537j | **LEVER-WIN** |
  | 9 | `ShapiroGlue` · `barChangeOfGroupComp_comm` | 581 | 574 | `[mapProjectiveResolution, LinearMap.ofClass, Rep.barResolution]` | **RED** | GREEN 2490j | **LEVER-WIN** |

  V2 (flag removed, no seal) → **RED** = load-bearing (seal lands); **GREEN** = DEAD (flag not load-bearing).
  V1 = `attribute [local implicit_reducible] <carriers> in`.

- **The 2 DEAD — certified, kept as counted debt (`no-easy-removals`).** Rows 1 & 3 are `CategoryTheory.ihom`-carrier
  flags whose V2 (flag-removed, no seal) builds **GREEN** (4313j / 3009j) ⇒ the flag is **not load-bearing** — a DEAD
  easy-removal. `CategoryTheory.ihom` *is* a certified-sealable carrier (§G23), so this is **row-dependent**, not a
  carrier verdict (cf. the §G19 over-count lesson). Left untouched in source as counted debt (removal = hiding / a free
  −1 for zero insight); pinned in `dashboard/g20-l0-catalogue.md` §3 and `dashboard/upstream-suggestions.md` §0 as
  **no upstream change needed**.

- **Committed-bytes cert (binding arbiter).** The 7 LEVER-WIN seals applied to the worktree (line-targeted 1:1 swap,
  indent preserved, content-asserted); all 6 sealed modules' worktree bytes materialized into `/tmp/g20scratch` and built
  together **GREEN 2575j**; V0 symlinks + oleans restored. The worktree-vs-frozen diff is exactly the seal lines (plus
  prior landed seals in `HomologyRestrictionShapiroDesc` — 1 `Representation.trivial`-bundle §G29 — and `ShapiroGlue` —
  4 `groupCohomology`-family §G26–G28). Arbiter per [[implicit-reducible-honest-seam]].

- **Seamcheck corroboration (`--repo /tmp/g20scratch`, `--cache none`, `--jobs 1`).** Per sealed module, baseline vs
  `--assume <carriers>`: **all 7 target decls CLEARED** (6 modules; Desc's two targets both cleared under one
  `--assume`), **no relocation** in any module (0 `WARNING`). Confirms each seal clears its target at the `.implicit`
  oracle without displacing the blocker elsewhere — corroborating the committed-bytes build (which remains the arbiter,
  §G30 lead-not-arbiter lesson).

- **Honesty + ledger.** All 7 sealed decls are theorems/lemmas (Prop-valued) → decl-scoped seals, no downstream blast
  radius (proof-irrelevance). Flags *sealed*, never deleted or `rfl`-cast. Mechanical gate (`generate.py` source scan):
  `respectTransparency` **505→498** (−7 exactly), removable **489→482**, upstream-mirrored held 16, **strict total
  869→862**, files 229→228 ([[verify-debt-reduction-before-claiming]]). Build is the arbiter
  ([[implicit-reducible-honest-seam]], [[freewin-build-is-arbiter]]).

- **Disposition.** Eleventh per-carrier reshape (a 7-seal batch), committed directly onto `debt/g20-build-certifiable`
  (PR #58). Cumulative genuine L0 reduction now **46** (39 at §G30 + 7: 1 `HomologicalComplex.single` sole + 1
  `Rep.barResolution` sole + 4 `[mapProjectiveResolution, Rep.barResolution]` + 1 `[mapProjectiveResolution,
  LinearMap.ofClass, Rep.barResolution]`). The 2 DEAD stay as counted debt, pinned in the catalogue §3 and
  upstream-suggestions §0. **HELD** unmerged to `main` until v4.36.0 on both repos. See
  [[implicit-reducible-lever-reach]], [[implicit-reducible-honest-seam]], [[freewin-build-is-arbiter]],
  [[l0-actual-removal-landscape]].

---

### G32. L0 per-carrier reshape #12 (first NEW sealable carrier beyond the 16 — the pair `CategoryTheory.linearYoneda` / `ChainComplex.linearYonedaObj`): — **5 honest seals LEVER-WIN across 5 modules; 0 DEAD**, `respectTransparency` 498→493, strict total 862→857 (on `debt/g20-build-certifiable` = PR #58, **HELD for v4.36.0**, 2026-11-05)

- **The frontier (the needs⊆16 vein is dry — this opens a NEW carrier).** §G31 exhausted the 49 rows whose
  `needs ⊆` the 16 certified-sealable carriers. Re-screening the remaining **379** declared-fail rows (frozen §G21
  population) for the smallest non-blocked residue surfaced the pure signature **`[CategoryTheory.linearYoneda,
  ChainComplex.linearYonedaObj]`** (5 rows). Its near-cousins are *poisoned* by a blocked co-carrier and stay debt:
  the 6-row `[CategoryTheory.eqToHom, linearYoneda, linearYonedaObj, Eq.mpr]` and the 5-row `[eqToHom, Eq.mpr]`
  carry `eqToHom`/`Eq.mpr` (category-law / reflexivity eliminator — upstream-suggestions §2, no carrier to seal).
  Both pair carriers are plain upstream `def`s — `linearYoneda`@`Mathlib/CategoryTheory/Linear/Yoneda.lean:38`,
  `ChainComplex.linearYonedaObj`@`Mathlib/CategoryTheory/Abelian/Ext.lean:56` — so `attribute [local
  implicit_reducible] …` is **attr-eligible** ([[implicit-reducible-lever-reach]]). This is the **first sealable
  carrier found outside the original 16** — the certified-sealable set is now **18**.

- **V2-FIRST gate (operator-run, `/tmp/g20scratch`, frozen substrate byte-identical to worktree, confirmed by diff).**
  All 5 flags are the `.types` (type-level) `respectTransparency` variant; carrier for every row is `[CategoryTheory.linearYoneda ChainComplex.linearYonedaObj]`.

  | # | module · decl (`.types` flag) | decl@ | flag@ | V2 | V1 | verdict |
  |---|---|---:|---:|---|---|---|
  | 1 | `CompatDeltaBothPosDiscStage2NegFactorNegOne` · `negConn_layer_eq_tateδ_negOne` | 155 | 136 | **RED** | GREEN 3527j | **LEVER-WIN** |
  | 2 | `CompatDeltaBothPosDiscStage2NegFactor` · `negConn_layer_eq_tateδ` | 221 | 201 | **RED** | GREEN 3524j | **LEVER-WIN** |
  | 3 | `CompatDeltaBothPosDiscStage2Pass` · `profiniteCup_delta_both_posDisc_neg_stage2a` | 719 | 709 | **RED** | GREEN 3488j | **LEVER-WIN** |
  | 4 | `CompatDeltaBothPosDiscStage2PassNegOne` · `profiniteCup_delta_both_posDisc_neg_stage2a_negOne` | 381 | 369 | **RED** | GREEN 3493j | **LEVER-WIN** |
  | 5 | `TateExplicit` · `cochainCup_Dstd_negTwo_one_iCycles_apply` | 1269 | 1252 | **RED** | GREEN 3020j | **LEVER-WIN** |

  V2 (flag removed, no seal) → **RED** = load-bearing. The V2 failure signature is uniform and diagnostic:
  `Tactic rewrite failed: Did not find an occurrence of the pattern` / `Application type mismatch` — removing the
  `.types` flag changes a *type-level* defeq so a downstream `rewrite` can no longer match its pattern; the seal
  (both defs reducible) restores the match. V1 is clean GREEN (no `No goals` over-solve), so these are genuine
  transparency levers, not NOT-CLEAN-SEALs.

- **Committed-bytes cert (binding arbiter).** All 5 LEVER-WIN seals applied to the worktree (line-targeted 1:1 swap,
  indent preserved, content-asserted via `g21_makevariant.py` v1); all 5 files' worktree bytes materialized into
  `/tmp/g20scratch` and built together **GREEN 3530j**; V0 symlinks + oleans restored. Worktree-vs-frozen diff is
  exactly the 5 seal lines (5 files, +5/−5). Arbiter per [[implicit-reducible-honest-seam]].

- **Seamcheck corroboration (`--repo /tmp/g20scratch`, `--cache none`, `--jobs 1`) — MIXED, a documented oracle
  blind spot.** Per sealed module, baseline vs `--assume CategoryTheory.linearYoneda,ChainComplex.linearYonedaObj`:
  modules 3 & 4 **CLEARED** their target (fail_declared 4→3 / 3→2); modules 1 & 2 **did NOT** clear
  (`CLEARED: False`) even though V2 is red and the committed-bytes build is green; **NO RELOCATION** in every module
  (0 `WARNING`). All 5 flags are `.types`, yet only some clear — so this is a **per-row `.implicit`-oracle blind
  spot**, not a clean `.types`-wide rule: `--assume` statically assumes the two named defs reducible but cannot
  perform the transitive unfold the real elaborator does for rows 1 & 2. This is exactly the
  [[implicit-reducible-honest-seam]] situation — seamcheck `declared:false` is a BLIND SPOT, not hiding; the
  **committed-bytes build is the arbiter** ([[exact-tail-needs-seamcheck]] lead-not-arbiter), and it is GREEN with
  V2 red + no relocation for all 5. (TateExplicit's seamcheck re-elaboration is long-running; its committed-bytes
  build is green and it is V2-red — landed on the arbiter, seamcheck corroboration for it is non-blocking.)

- **Honesty + ledger.** All 5 sealed decls are theorems (Prop-valued) → decl-scoped seals, no downstream blast
  radius (proof-irrelevance). Flags *sealed*, never deleted or `rfl`-cast. Mechanical gate (`generate.py` source
  scan): `respectTransparency` **498→493** (−5 exactly), removable **482→477**, upstream-mirrored held 16, **strict
  total 862→857**, files 228→226 ([[verify-debt-reduction-before-claiming]]). Build is the arbiter
  ([[implicit-reducible-honest-seam]], [[freewin-build-is-arbiter]]).

- **Disposition.** Twelfth per-carrier reshape (a 5-seal batch), the **first to open a sealable carrier beyond the
  original 16** (`[linearYoneda, linearYonedaObj]`, certified-sealable set now 18), committed directly onto
  `debt/g20-build-certifiable` (PR #58). Cumulative genuine L0 reduction now **51** (46 at §G31 + 5). The poisoned
  cousins (`eqToHom`/`Eq.mpr`) stay as counted debt, pinned in upstream-suggestions §2. **HELD** unmerged to `main`
  until v4.36.0 on both repos. See [[implicit-reducible-lever-reach]], [[implicit-reducible-honest-seam]],
  [[exact-tail-needs-seamcheck]], [[l0-actual-removal-landscape]].

---

### G33. v4.36.0-rc2 bump + `#45589` harvest: Mathlib master repin upstreams the `implicit_reducible` lever for a carrier family — **29 local seal carrier-instances retired for free (23 net seal lines, 83→60); `respectTransparency` UNCHANGED (debt-neutral); build green 10654 jobs, 0 sorries** (on `debt/g20-build-certifiable` = PR #58, **HELD for v4.36.0 on both repos**, 2026-11-06)

The task Edison set ("bump CFT_clean on #58 and see if #45589 helps us" → "bump to the newest mathlib
master and you'll see it"). It turned into a **full v4.36 port** (63 files touched for the toolchain's
stricter defeq/`simp` behaviour), and it **confirmed the prediction**: his own merged Mathlib PR
**#45589** retires a whole family of local seals for free.

- **The bump.** `lean-toolchain` v4.35.0 → **v4.36.0-rc2**; mathlib pin `b5d0cc06b3` (master 2026-10-14) →
  **`6d23dfb543`** (master 2026-11-06, **includes #45589**). Isolated worktree `.lake` (never the shared
  v4.35 Mathlib). Base = `ec604601d` (§G32, v4.35.0).
- **The `#45589` mechanism (mechanically confirmed).** #45589 tags a carrier family as upstream
  `@[implicit_reducible]` (the `groupCohomology` family + `Rep.quotientToInvariantsFunctor` +
  ShortComplex/HomologicalComplex cycles/homology). Once a carrier is upstream-reducible, **Lean REFUSES**
  `attribute [local implicit_reducible] <carrier> in` — the redundant local seal must be removed. The
  build is still green with it gone, so the removal is **honest, build-certified** — the escalation
  `respectTransparency flag (debt) → local implicit_reducible seal (counted, honest) → upstream-reducible,
  no seal at all`. These are NOT easy-removals/hiding: the seals were present and load-bearing at HEAD
  (v4.35, `ec604601d`); only the bump made them redundant.
- **The harvest (`git diff ec604601d`, build-certified).** Seal lines **83 → 60** (−23 net: 29 removed,
  6 re-added). The 29 retired carrier-instances, all in #45589's family:
  - `Rep.quotientToInvariantsFunctor` ×15 (the §G21 crux carrier, 15 sole-blocker rows)
  - `groupCohomology` ×9 (3 bare + 6 as a member of multi-carrier `… in` lines)
  - `groupCohomology.shortComplexH0` ×2
  - `ShortComplex.ModuleCat.moduleCatLeftHomologyData` ×2
  - `groupCohomology.functor` ×1
  The **6 re-added lines preserve non-#45589 survivors** that shared a multi-carrier `… in` line with a
  retired carrier — `Rep.barResolution` (×4-ish), `groupCohomology.cochainsFunctor`, `isoOfQuasiIsoAt`,
  `HomotopyEquiv.ofIso`, `HomologicalComplex.homologyMapIso` — **kept as honest counted debt** (not in
  #45589's set; still load-bearing). No carrier was dropped that the build did not certify removable.
- **Debt movement (dashboard metric, `generate.py`).** `respectTransparency` **493 → 493 — UNCHANGED**
  (349 `backward.isDefEq.respectTransparency` + 142 `.types` + 2; the bump adds **zero** new flags). `erw`
  **133 → 132** (−1: one redundant terminal `erw [Category.assoc]` deleted under v4.36's self-closing
  `rw`/`simp`; see below). **Strict total 857 → 856** (−1, all from that `erw`). `implicit_reducible` seal
  lines are decl prefixes, not a counted dashboard class — tracked here and in `g20-l0-catalogue.md`.
- **Source fixes (all debt-neutral; no new flag).** The v4.36 port's dominant root cause: `simp`/`rw` now
  type-check the goal under **reducible (`implicit`) transparency**, and many CFT goals are only
  type-correct at **default** transparency — fixed with default-transparency tactics (`rfl`, term-mode
  `exact`, `congrArg` + injectivity) or by deleting a now-redundant terminal tactic (the `rw`/`simp` chain
  now self-closes). Representative sites: `Cup/Compat.lean` (6 redundant-terminal deletes incl. the `erw`),
  `TateSeamH1System.lean:874` (`congr 2` now leaves an `inflationMap_refl`-induced `𝟙 ≫` — collapse with
  `Category.id_comp` before the colimit-leg `exact`), `TateDeltaZeroConcreteGen.lean:587`,
  `CompatDeltaBothPosDiscSeamZeroPackage.lean:134`, `ResCupCompat.lean:115`,
  `GeneralBijectivityOnePrimaryDeltaSquare.lean:193`. #45589's upstream tags are **why** these close with
  `rfl`/`simp`/`congr` rather than needing NEW flags under v4.36's stricter checking.
- **Honesty ([[verify-debt-reduction-before-claiming]]).** The build is the arbiter: `lake build CFT`
  **green, 10654 jobs, 0 errors**; **0 `declaration uses 'sorry'` warnings** (sorry-free); the seal
  removals are `git diff`-attributed to the bump (present+load-bearing at v4.35, redundant at v4.36+#45589);
  `respectTransparency` recounted **unchanged** (no flag smuggled in to paper over a seal). No deletion,
  no terminal-rfl-to-retire — these are mechanical upstream-reducibility retirements.
- **Disposition.** The bump milestone on `debt/g20-build-certifiable` (PR #58). Cumulative genuine L0
  carrier reduction: the §G20–§G32 local-seal campaign (51 seals) now **capped by 29 of those seals being
  absorbed upstream** via #45589 — the lever Edison upstreamed pays back the local debt it was prototyped
  on. Still **HELD** unmerged to `main` until v4.36.0 (non-rc) lands on both CFT_clean and local-cft.
  #45589 marked **LANDED** in `upstream-suggestions.md` §0 and `g20-l0-catalogue.md`. v4.36 deprecation
  warnings (466+: `Module.End.mul_apply`→`mul_apply_eq_comp`, `one_apply`→`one_apply_eq_self`, long-line /
  unused-tactic linters) deferred to upstream-polish ([[master-bump-deferred-deprecations]]). See
  [[implicit-reducible-lever-reach]], [[implicit-reducible-honest-seam]], [[freewin-build-is-arbiter]].

---

### G34. First post-`#45589` lever campaign (v4.36): the dominant Tate-functor 3-carrier seal — **12 `respectTransparency` flags retired, build-certified (493 → 481; strict total 856 → 844); full build green 10654 jobs, 0 sorries** (on `debt/g20-build-certifiable` = PR #58, **HELD**, 2026-11-07)

The standing task ("keep attacking L0 goals at maximum effort"). The §G33 bump exposed a new vein:
once `#45589` tags its carrier family upstream-`@[implicit_reducible]`, those carriers **drop out of
every load-bearing `needs` set** under v4.36, so rows that used to be mixed signatures are now **pure
Tate-functor signatures** — sealable with one dominant carrier triple. This campaign harvests that vein.

- **The lever.** `attribute [local implicit_reducible] HomologicalComplex.homologyFunctor tateCohomologyFunctor
  tateComplexFunctor in` (all three plain upstream `def`s, attr-eligible) — the **pure-dominant 3-carrier
  seal**, 11 rows; plus one 2-carrier variant `[groupCohomology.cochainsFunctor, tateComplexFunctor]` (1 row).
- **Method — V2-FIRST per module, build is the arbiter** ([[verify-debt-reduction-before-claiming]],
  [[exact-tail-needs-seamcheck]]). Per row: (V0) flag present → green baseline; (V2) flag removed, NO seal →
  **must go RED** (red ⇒ load-bearing; green ⇒ DEAD easy-removal, left in place per *no-easy-removals*);
  (V1) flag → 3-carrier seal → **GREEN with no over-solve** ⇒ honest LEVER-WIN. The frontier `.implicit`
  `--assume` oracle (`/tmp/g34/frontier-v436.json`) was the candidate-finder; the **committed-bytes build
  decided every row**.
- **Per-module results (12 WIN / 1 NOT-CLEAN-SEAL / 2 DEAD).**

  | module | flags before→after | retired (flag→decl) | verdict |
  |---|---|---|---|
  | `TateResCorBridge` | 10 → 6 | 803→`tateRes_comp_iso_hom`, 836→`tateCor_iso_bridge`, 915→`tateCor_comp_iso_hom` (3-carrier); 641→`tateCohomologyCoindIso_zero_opcyclesSeam` (2-carrier) | **4 WIN** |
  | `TateCohomologyZeroCoind` | 7 → 5 | 953→`restrictedTateZeroπ_comp_restrictedTateComplexHomologyIso`, 1047→`tateZeroπ_comp_tateCor_zero_aux` | **2 WIN** |
  | `TateCorGroupIso` | 5 → 3 | 961→`tateCor_comp_tateCohomologyIsoOfCompatiblePair`, 1008→`tateRes_comp_tateCohomologyIsoOfCompatiblePair` | **2 WIN** |
  | `Tate` | 17 → 14 | 1084→`tateNegOneToH0_naturality`, 1271→`tateH0ToTateZero_naturality`, 2155→`tateNegOneToH0_H0Iso_hom` | **3 WIN** |
  | `Deflation` | 15 → 14 | 5292→`modifiedHomologyZeroIsoTateNegOne_inv_comp_modifiedHomologyZeroToHomologyZero` | **1 WIN** |
  | `Compat` | 23 → 23 | — (L345 `profiniteLayerCup_coeff_naturality`@flag330, L440 `profiniteLayerCupPos_coeff_naturality`@flag423) | **2 DEAD** |

- **NOT-CLEAN-SEAL (kept as counted debt).** `TateResCorBridge::tateCoindStd_barShapiro_opcyclesSeam`
  (flag@592): attr `[local implicit_reducible] CochainComplex.ConnectData.cochainComplex
  groupCohomology.cochainsFunctor tateComplexFunctor]` **is accepted** (so `ConnectData.cochainComplex` is a
  plain def, not a structure projection), but V1 is **RED** — the 3-carrier seal does not reproduce the
  flag's effect (the `rewrite`@633 still fails to find its pattern, the same as V2). A textbook
  **"`.implicit` oracle necessary-not-sufficient, build overrules the oracle"** ([[seamcheck-tracked-json]]).
  Flag restored; row stays debt.
- **DEAD easy-removals (left in place).** Compat L345/L440 (both `.types` flags): V2 builds **GREEN with both
  flags removed and NO seal** — not load-bearing under v4.36 (the bump made the former explicit `rfl`
  redundant, matching their own `BUMP (v4.36)` source comments). Per the operator *no-easy-removals* rule
  (removal = a free-win cleanup, not a lever-win; cf. the §G19/§G30 over-count trap, [[freewin-build-is-arbiter]])
  both flags are **restored and left as counted debt**.
- **Debt movement (dashboard metric, `generate.py`).** `respectTransparency` **493 → 481** (−12); **strict
  total 856 → 844** (−12); upstream-mirrored 16 → 13 (3 of the retired carriers were Mathlib-mirrored — still
  honest local seals). 12 new `implicit_reducible` seal lines (11 three-carrier + 1 two-carrier; decl
  prefixes, not a counted dashboard class). **Zero new flags.**
- **Honesty.** The build is the arbiter: `lake build CFT` **green, 10654 jobs, 0 sorries**; every WIN passed
  V2-RED then V1-GREEN-no-over-solve; the two DEAD rows were refused the seal and restored; the one
  NOT-CLEAN-SEAL was restored. No deletion, no terminal-`rfl`-to-retire. `respectTransparency` recounted
  **−12** by the mechanical gate, not asserted.
- **Disposition.** On `debt/g20-build-certifiable` (PR #58), **HELD** unmerged to `main` until v4.36.0
  (non-rc) lands on both repos. Cumulative genuine L0 carrier reduction: §G20–§G32 (51 seals, 29 since
  absorbed upstream by #45589 per §G33) **+ 12 (§G34)**. The NSW #45589-followup ask (tag the Tate-functor
  family upstream-`@[implicit_reducible]`) recorded in `upstream-suggestions.md` §0b, **HELD for Edison's
  greenlight**. See [[implicit-reducible-lever-reach]], [[implicit-reducible-honest-seam]],
  [[freewin-build-is-arbiter]], [[seamcheck-tracked-json]].

### G35. Post-`#45589` lever campaign, second increment (v4.36): `Rep.barResolution` + `Representation.tprod` single-carrier veins — **3 `respectTransparency` flags retired, build-certified (481 → 478; strict total 844 → 841); full build green 10654 jobs, 0 sorries** (on `debt/g20-build-certifiable` = PR #58, **HELD**, 2026-11-07)

Continuation of the standing task ("keep attacking L0 goals at maximum effort"). After the §G34
Tate-functor vein, a carrier-frequency re-scan of the v4.36 frontier surfaced two more sealable
single-carrier veins that the #45589 bump exposed: `Rep.barResolution` (a plain upstream `def`, already
a landed §G31/§G27 co-carrier) and `Representation.tprod` (plain upstream `def`, landed §G29 as a co-carrier —
but here its *own* sole-ish row, distinct from the §3b `botFwdCoeff_cochainCup` NOT-CLEAN-SEAL row).

- **The levers.** `attribute [local implicit_reducible] Rep.barResolution in` (single-carrier, 2 rows) and
  `attribute [local implicit_reducible] Representation.tprod in` (single-carrier, 1 row). Both plain upstream
  `def`s, attr-eligible.
- **Method — V2-FIRST per row, build is the arbiter** ([[verify-debt-reduction-before-claiming]]). Same
  V0/V2/V1 protocol as §G34: (V2) flag removed, no seal → **must go RED** (confirms load-bearing); (V1) flag
  → single-carrier seal → **GREEN with no over-solve** ⇒ honest LEVER-WIN. Every row cleared V2-RED then
  V1-GREEN; the committed-bytes full build decided all three.
- **Per-module results (3 WIN / 0 NOT-CLEAN-SEAL / 0 DEAD).**

  | module | carrier | flags before→after | retired (flag@→decl) | verdict |
  |---|---|---|---|---|
  | `HomologyBarResolutionBridge` | `Rep.barResolution` | 6 → 4 | 80→`groupHomologyIso_barResolution_inv` (L85), 195→`H0Iso_hom_eq_groupHomologyIso` (L201) | **2 WIN** |
  | `Cup/ResCupCompat` | `Representation.tprod` | 13 → 12 | 221 (`.types`)→`tateCup_res_bottomBridge` (L245) | **1 WIN** |

- **`ResCupCompat` note.** This module is historically hard ([[upstream-ready-reshape]] §2 category-law/reflexivity
  residue; the §G19 intrinsic-seam over-count). The `tateCup_res_bottomBridge` row is a genuine `Representation.tprod`
  signature (V2 RED @269 "rewrite failed: did not find pattern"; V1 GREEN, no over-solve), **distinct** from the
  §3b `botFwdCoeff_cochainCup` sole row that stays NOT-CLEAN-SEAL (trailing-`rfl` over-solve). The remaining 12
  flags in this module were not single-carrier `Representation.tprod`-sealable in this pass and stay counted debt.
- **Debt movement (dashboard metric, `generate.py`).** `respectTransparency` **481 → 478** (−3); **strict total
  844 → 841** (−3); upstream-mirrored unchanged at 13. 3 new `implicit_reducible` seal lines (decl prefixes,
  not a counted dashboard class). **Zero new flags.**
- **Honesty.** `lake build` **green, 10654 jobs, 0 sorries**; every WIN passed V2-RED then V1-GREEN-no-over-solve.
  No deletion, no terminal-`rfl`-to-retire. `respectTransparency` recounted **−3** by the mechanical gate, not asserted.
- **Disposition.** On `debt/g20-build-certifiable` (PR #58), **HELD** unmerged to `main` until v4.36.0 (non-rc)
  lands on both repos. Cumulative genuine L0 carrier reduction since §G20: **+12 (§G34) +3 (§G35) = 15** under v4.36
  (plus the §G20–§G32 seals, 29 since absorbed upstream by #45589). See [[implicit-reducible-lever-reach]],
  [[implicit-reducible-honest-seam]], [[freewin-build-is-arbiter]].

### G36. Post-`#45589` lever campaign, third increment (v4.36): frontier-mining sweep across the Tate/Nakayama cluster — **29 `respectTransparency` flags retired, build-certified (478 → 449; strict total 841 → 812); full build green 10654 jobs, 0 sorries** (on `debt/g20-build-certifiable` = PR #58, **HELD**, 2026-11-07)

Continuation of the standing task ("keep attacking L0 goals at maximum effort"). Where §G34/§G35 cleared
single-carrier veins one at a time, this increment ran a **tight frontier-mining loop**: V2-FIRST probe a
candidate → on a build-certified WIN, add its newly-proven carriers to the sealable set → re-scan the v4.36
frontier (`/tmp/g36_scan.py` over `/tmp/g34/frontier-v436.json`, ranked by smallest residual-of-unsealable
carriers) → take the next cheapest row. The loop drove the still-flagged declared frontier from ~75 → 37
default-ok rows before the cheap tier was exhausted.

- **Method — V2-FIRST per row, build is the sole arbiter** ([[verify-debt-reduction-before-claiming]],
  [[freewin-build-is-arbiter]]). (V2) flag removed, **no** seal → **must go RED** (confirms load-bearing;
  a GREEN here is a DEAD easy-removal → flag **restored**, left as counted debt, per the no-easy-removals
  rule); (V1) flag → `attribute [local implicit_reducible] <carriers> in` seal → **GREEN with no over-solve
  / no "No goals" / no `sorry`** ⇒ honest LEVER-WIN. The committed-bytes **full-repo** build is the final
  arbiter (per-module green is necessary, not sufficient): all 29 seals hold together, 10654 jobs green.

- **Per-module results (29 WIN / 0 NOT-CLEAN-SEAL).** Each cell is `respectTransparency` flags before→after.

  | module | before→after | seals |
  |---|---|---|
  | `TateCohomology/Tate` | 14 → 5 | **9** |
  | `TateCohomology/Nakayama/Duality` | 11 → 7 | **4** |
  | `GroupCohomology/Cup/CochainDescent` | 8 → 5 | **3** |
  | `ContCohomology/HomologyBarResolutionBridge` | 4 → 2 | **2** |
  | `ContCohomology/TateCohomologyZeroCoind` | 5 → 3 | **2** |
  | `TateCohomology/AcyclicResolution` | 10 → 8 | **2** |
  | `TateCohomology/InflationRestriction` | 15 → 13 | **2** |
  | `TateCohomology/TateCorGroupIso` | 3 → 1 | **2** |
  | `TateCohomology/TateResCorBridge` | 6 → 4 | **2** |
  | `ContCohomology/HomologyRestrictionShapiroDesc` | 15 → 14 | **1** |
  | **total** | **485 → 456** (raw git) | **29** |

- **Newly build-certified carriers (the valuable finding — the sealable landscape is far broader than §G34/§G35
  believed).** Beyond the §G34/§G35 set (`homologyFunctor`, `ComplexShape.*`, `linearYoneda*`, `Rep.Tor`,
  `groupHomologyIso*`, `Rep.barResolution`, `Representation.tprod`), this increment build-certified:
  - **CFT-local functors:** `tateComplexFunctor`, `tateCohomologyFunctor`, `groupCohomology.cochainsFunctor`,
    `groupCohomology.infNatTrans`, `tateComplexConnectData`, `Rep.coinvariantsMk`, `Rep.mkIso`.
  - **Structure projections — seal IN COMBINATION (reverses the prior "projections non-sealable" belief):**
    `CochainComplex.ConnectData.{cochainComplex,X,d}`, `CategoryTheory.ConcreteCategory.hom`,
    `CategoryTheory.ShortComplex.SnakeInput.{L₁',L₂'}`, `CategoryTheory.ShortComplex.π₃`,
    `CategoryTheory.ShortComplex.ShortExact.δ`, `CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel`,
    `HomologicalComplex.HomologySequence.snakeInput`, `Submodule.subtype`, `Equiv.inv`, `Function.Involutive.toPerm`.
  - **The deep `IntertwiningMap` vein IS sealable (maximal-seal probe, `Nakayama/Duality:1459`):**
    `Representation.IntertwiningMap.comp` (a 20-row residual carrier), `LinearMap.compLeft`,
    `LinearMap.intertwiningMap_of_isIntertwiningMap` — reversing the earlier fear this was the blocked boundary.
  - **Bifunctor/graded + misc upstream defs:** `HomologicalComplex₂.ofGradedObject`,
    `CategoryTheory.Functor.mapBifunctorHomologicalComplex{,Obj}`, `CategoryTheory.GradedObject.mapBifunctor`,
    `HomotopyEquiv.ofIso`, `LinearMap.range`, `Set.range`, `Submodule.copy`, `Representation.norm`,
    `Representation.linHom`. Most are plain upstream/local `def`s — **no upstream change needed to seal locally**.

- **DEAD rows correctly left in place (no-easy-removals discipline).** V2-FIRST caught and **restored** flags that
  went GREEN with no seal — not load-bearing, so removing them would be a hidden easy-removal: `ResCupCompat:927`
  (`tateLayerRelabel_fixedInclRes_commute`, V2 green 8789 jobs), plus the standing `Duality:3458`,
  `Deflation:{3028,3039,2926,2932}`, `AcyclicResolution:{2462,3015}`. These stay as counted debt.

- **The genuine remaining boundary.** The 37 surviving default-ok rows are all residual ≥ 4 on the
  **tensor-product / quotient / coercion core** — `Quotient.mk` (20 rows), `Quotient.liftOn'`/`AddCon.lift`
  (16–17), `DFunLike.coe` (14), `TensorProduct.mk`/`LinearMap.mk₂'ₛₗ`/`LinearMap.mk₂'` (12–13) — the
  proof-brittle boundary ([[implicit-reducible-lever-reach]]: projections + category-laws + DEFAULT-FAIL +
  proof-brittle stay blocked). Sealing these over-unfolds tensor/quotient elaboration and breaks `rw`. The
  cheap-cascade vein is exhausted; further wins here need per-row maximal-seal probes at high rebuild cost.

- **Honesty.** `lake build` **green, 10654 jobs, 0 sorries**; the diff is **exactly 29 clean seals** (29
  `set_option … respectTransparency … false in` removed, 29 `attribute [local implicit_reducible] … in` added,
  **zero** other edits — mechanically verified). `respectTransparency` recounted **−29** by the generate.py gate
  (478 → 449; strict 841 → 812), not asserted. No deletion, no terminal-`rfl`-to-retire.

- **Disposition.** On `debt/g20-build-certifiable` (PR #58), **HELD** unmerged to `main` until v4.36.0 (non-rc)
  lands on both repos. Cumulative genuine L0 carrier reduction since §G20: **+12 (§G34) +3 (§G35) +29 (§G36) = 44**
  under v4.36. See [[implicit-reducible-lever-reach]], [[implicit-reducible-honest-seam]], [[freewin-build-is-arbiter]].

---

### G37. Frontier-mining tail (v4.36): the last two clean residual rows before the tensor/quotient boundary — **2 `respectTransparency` flags retired, build-certified (449 → 447; strict total 812 → 810); full build green 10654 jobs, 0 sorries** (on `debt/g20-build-certifiable` = PR #58, **HELD**, 2026-11-07)

A short continuation of §G36's frontier-mining loop: after the 29-win increment, completing the
scan's SEALABLE set with the historical §G20–§G33 carriers exposed two more clean rows, and probing
the last residual-3 row landed a sixth new carrier family. Both LEVER-WINS (V2 red / V1 green, no
over-solve).

| module | decl (flag@) | seal carriers | V2 | V1 | note |
|---|---|---|---|---|---|
| `ContCohomology/HomologyRestrictionShapiroDesc` | `stepCLhsComm`@2312 (`.types`) | `CategoryTheory.Functor.mapProjectiveResolution Rep.barResolution Representation.trivial Representation.IntertwiningMap.comp HomologicalComplex.comp Function.Injective HomologicalComplex.single` | red | green 5047j | residual-2 after full SEALABLE set (the `comp` suffix masked `HomologicalComplex.comp`); build certified both carriers |
| `TateCohomology/InflationRestriction` | `res_eq_top_comp`@84 | `LinearMap.ofClass MonoidHom.mk' Subgroup.subtype Representation.IntertwiningMap.comp Subgroup.inclusion Representation.IntertwiningMap.id` | red | green 5069j | last clean residual-3 row; **new carriers certified**: `MonoidHom.mk'` (constructor), `Subgroup.inclusion`, `Representation.IntertwiningMap.id` |

- **Frontier now genuinely exhausted for clean wins.** Post-§G37 re-scan: the only remaining residual-1/2/3
  rows are the known-**DEAD** easy-removals (`Duality:3458`, `Deflation:{2932,3039}`, `AcyclicResolution:{2462,3015}`,
  `ResCupCompat:927` — all V2-green, flag not load-bearing, kept as counted debt per *no-easy-removals*) plus the
  one **NOT-CLEAN-SEAL** over-solve row (`TateResCorBridge:304`, the category-iso vein `LinearEquiv.toModuleIso` /
  `inhomogeneousCochainsIso` that over-unfolds — kept as counted debt, greenlight-gated). Every other live row is
  residual ≥ 4 on the **tensor-product / quotient / coercion core** (`Quotient.mk` ×20, `AddCon.lift` ×16,
  `DFunLike.coe` ×14, `TensorProduct.mk`/`LinearMap.mk₂'` ×12), whose reducibility over-unfolds elaboration —
  the documented hard boundary; further wins need high-cost per-row maximal-seal probes.

- **Honesty.** `lake build` **green, 10654 jobs, 0 sorries**; the diff is **exactly 2 clean seals** (2
  `set_option … respectTransparency … false in` removed, 2 `attribute [local implicit_reducible] … in` added,
  **zero** other edits — mechanically verified). `respectTransparency` recounted **−2** by the generate.py gate
  (449 → 447; strict 812 → 810), not asserted.

- **Disposition.** On `debt/g20-build-certifiable` (PR #58), **HELD**. Cumulative genuine L0 carrier reduction
  since §G20: **+12 (§G34) +3 (§G35) +29 (§G36) +2 (§G37) = 46** under v4.36.
  See [[implicit-reducible-lever-reach]], [[implicit-reducible-honest-seam]], [[freewin-build-is-arbiter]].

---

### G38. Maximal-seal campaign against the "hard boundary" (v4.36): the tensor/quotient/`DFunLike` core **is sealable** — **10 `respectTransparency` flags retired, build-certified (447 → 437; strict total 810 → 800); full build green 10654 jobs, 0 sorries** (on `debt/g20-build-certifiable` = PR #58, **HELD**, 2026-11-07)

§G37 declared the clean-win frontier "exhausted" and the residual-≥4 rows "genuinely blocked" on the
tensor/quotient/coercion core. **That was an untested assumption, and the build falsified it.** Applying
the V2-FIRST discipline to the residual-≥4 rows with *maximal seals* (the full `needs` carrier list named
together) retired **10 more flags** — including rows whose residual was the exact carriers §1 called
"genuinely-unreachable". The build is the arbiter; the static def/projection distinction is dead.

| module | decl (flag@) | key new carriers certified sealable | V1 | note |
|---|---|---|---|---|
| `TateResCorBridge` | `tateRes_iso_bridge`@755 | **`Quiver.Hom`** (structure projection!), **`Inhabited.default`**, **`HMul.hMul`**, `ShortComplex.leftHomologyMap'`, `Adjunction.mk'` | green 5167j | residual-4; **projections + class-method heads seal in combination** |
| `ContCohomology/TateCohomologyZeroCoind` | `standardHomEval_transported_zero_eq_shEval1Underlying`@522 | `LinearEquiv.toModuleIso`, `NatIso.mapHomologicalComplex`, `NatTrans.mapHomologicalComplex`, `classifyingSpaceUniversalCover`, `Rep.standardComplex`, `Action.ofMulAction` | green 5135j | residual-6; `LinearEquiv.toModuleIso` sealed clean here (it over-solved at `:304` — **row-dependent, build decides**) |
| `ContCohomology/HomologyRestrictionShapiroDesc` | `barPi_f0_single`@2247 | `MonoidAlgebra.{mapDomainLinearMap,single}`, `Representation.linearize`, `MulAction.toEndHom`, `standardComplex.{ε,εToSingle₀}`, `barComplex.isoStandardComplex`, `TypeCat.endEquiv` | green 5047j | residual-7 |
| `TateResCorBridge` | `tateCoindStd_barShapiro_opcyclesSeam_component`@524 | `LinearEquiv.funUnique`, `Equiv.{piUnique,funUnique}`, `AddEquiv.funUnique`, `Rep.tateNorm`, `groupCohomology.cochainsIso₀`, `Rep.norm` | green 5167j | residual-6 (funUnique-equiv seam) |
| `ContCohomology/HomologyRestrictionShapiroDesc` | `indChangeOfGroup_chainNaturality`@942, `indIso_chainNaturality`@983 | **`TensorProduct.mk`, `LinearMap.mk₂'`, `LinearMap.mk₂'ₛₗ`, `LinearMap.mk₂`, `Finsupp.lsingle`, `Finsupp.singleAddHom`** | green 5047j | **the raw tensor/Finsupp core — §1's canonical "over-unfolds elaboration" carriers — SEAL** |
| `GroupCohomology/Cup/CochainDescent` | `iCycles_comp_tateComplexIsoLinearYoneda_hom_f_zero`@235 | 24-carrier maximal seal (fully-covered after the tier-10..14 expansion) | green 5381j | — |
| `ContCohomology/HomologyRestrictionShapiroDesc` | `barPi_f0_tensorStep`@2196, `barPi_f0_muStep`@2227 | `Representation.{Equiv.symm,Equiv.mk,linearizeOfMulActionIso,linearizeTrivialIso}`, `LinearEquiv.refl`, `Equiv.refl` | green 5047j | — |
| `TateCohomology/TateCorGroupIso` | `tateComplexCoindHomIso_relabel_compat`@638 | **`DFunLike.coe`**, `Iso.op`, `relabelStandardHomComplex{,X}Iso`, `Linear.rightComp` | green 5135j | **`DFunLike.coe` (the coercion head §1 flagged) seals** |

- **Boundary claim REVERSED.** §G36/§G37 narrowed the "genuinely-blocked" set to the tensor-product /
  quotient / coercion core (`Quotient.mk`, `AddCon.lift`, `DFunLike.coe`, `TensorProduct.mk`, `LinearMap.mk₂'`).
  §G38 build-certifies that **`TensorProduct.mk`, `LinearMap.mk₂'`/`mk₂'ₛₗ`/`mk₂`, `Finsupp.lsingle`,
  `DFunLike.coe`, `Quiver.Hom`, `Inhabited.default`, `HMul.hMul` all seal** when named in the row's full
  `needs` set. The realistic residual blocker is **not** "which carrier" but **(a)** a row whose maximal seal
  still leaves `unsolved goals` (the `needs` set underdetermines full elaboration — e.g.
  `tateCoindStd_transport_hom_f_zero_single`@TateResCorBridge:204, V1 unsolved @211 → **restored**, counted
  debt), and **(b)** DEAD rows (`CochainDescent:910` V2-green → **restored**, counted debt per *no-easy-removals*).
  See [[freewin-build-is-arbiter]], [[implicit-reducible-lever-reach]].

- **Honesty.** `lake build` **green, 10654 jobs, 0 sorries**; the diff is **exactly 10 clean seals** (10
  `set_option … respectTransparency … false in` removed, 10 `attribute [local implicit_reducible] … in` added,
  **zero** other `.lean` edits — mechanically verified). `respectTransparency` recounted **−10** by generate.py
  (447 → 437; strict 810 → 800). No deletion, no terminal-`rfl`.

- **Disposition.** On `debt/g20-build-certifiable` (PR #58), **HELD**. Cumulative genuine L0 carrier reduction
  since §G20: **+12 (§G34) +3 (§G35) +29 (§G36) +2 (§G37) +10 (§G38) = 56** under v4.36. See
  [[implicit-reducible-lever-reach]], [[freewin-build-is-arbiter]].

- **Post-landing frontier probe log (same session, no net source change — both rows restored & counted debt).**
  After landing §G38 the scanner was corrected (a local-tool empty-set guard bug: a module whose flags are
  *all* sealed, e.g. `TateCorGroupIso` after §G34/§G38, resurfaced *all* its snapshot rows as false
  "still-flagged" candidates — fixed to treat a parsed module's flag set as authoritative even when empty).
  Re-ranked by **total `needs`** (the real maximal-seal cost), the two cheapest genuinely-live rows were
  probed V2-FIRST, and the remaining frontier proved to be NOT the broad fresh vein §G38's momentum
  suggested — it splits into two non-win classes:
  - `modHomIso_tateNegOneToH0_H0Iso_mk`@Deflation:6790 (needs 19): V2 **red** (load-bearing), V1 maximal
    seal **NOT-CLEAN** — "No goals to be solved" @6866 (the quotient-eliminator carriers
    `Submodule.Quotient.mk`/`Quot.map`/`Quotient.congr`/`Submodule.mkQ` over-unfold and the proof
    over-solves). **Flag restored, counted debt** (proof-surgery greenlight-gated). The quotient-**eliminator**
    regime behaves unlike §G38's tensor-**constructor** wins.
  - `res_relabel_fixedInclRes_eq_layerRes`@ResCupCompat:137 (needs 20, zero eliminators — the §G38 winning
    profile): V2 **green** = **DEAD-now**. The frontier-v436 snapshot is **stale** — §G34–§G38 seals in
    dependency modules made this flag redundant. **Flag restored, counted debt** per *no-easy-removals*.
  **Takeaway:** post-§G38 the clean-win vein is effectively exhausted — the live rows are either stale-DEAD
  (easy-removals, left in place) or quotient-eliminator NOT-CLEAN (need greenlit proof-surgery). Future
  mining should re-snapshot the frontier (the v436 JSON over-counts load-bearing) before probing, and target
  the eliminator regime only under a proof-surgery greenlight. See [[verify-debt-reduction-before-claiming]],
  [[freewin-build-is-arbiter]].

---

### G39. Mathlib bump to **v4.36.0 master** (`#44011`/`#45277` homology `implicit_reducible`) — forced bump-repair + Edison-authorized deprecation cleanup; **`respectTransparency` debt-NEUTRAL (437 → 437), strict total 800 → 798 (erw −1), full build green 10674 jobs, 0 sorries** (on `debt/g20-build-certifiable` = PR #58, **HELD**, 2026-11-16)

Edison: *"Mathlib is now on v4.36.0, can you now bump CFT_clean to the newest main on #58 and then re-run
tech debt removal? (Note that there has been many PRs about Algebra/Homology like #44011) Maximum effort."*
Then, when asked how to sequence: *"Also fix 307 deprecations now"* — expanding the bump to clear every
v4.36.0 deprecation warning as part of the repair (overriding the earlier defer-to-upstream-polish policy,
[[master-bump-deferred-deprecations]]).

This is **not** a seal campaign — no new flags were retired, so cumulative genuine L0 carrier reduction
stays **56** (§G34–§G38). It is bump-repair (operational, act-then-report) + one Edison-authorized elective
cleanup (the deprecations). The point of record is that the bump is **`respectTransparency`-neutral**: the
`#44011`/`#45277` homology `implicit_reducible` work did **not** dissolve any CFT flag.

- **The bump.** `lean-toolchain` → `leanprover/lean4:v4.36.0`; Mathlib `rev` → master HEAD
  `0bc832dfa228bafe8cac2f81ad11b79c210aad1f` (2026-11-16, includes `#44011` + `#45277`). Shared Mathlib at
  `~/workspace/cft/.lake/packages/mathlib` **untouched** — the worktree's `.lake/packages/mathlib` is isolated.

- **`#44011`/`#45277` — the homology `implicit_reducible` work (the exact §G34–§G38 lever, now upstream).**
  Upstream made `ShortComplex.homology`/`leftHomology` and `HomologicalComplex.homology`
  `local implicit_reducible`. Consequence for CFT: a CFT seal `attribute [local implicit_reducible] <carrier> in`
  **collides** (errors) when `<carrier>` is now already upstream-`[implicit_reducible]`. Fix = drop the
  now-redundant carrier from the seal. Applied across ~43 seal sites (AcyclicResolution, InflationRestriction,
  Deflation, HomologyBarResolutionBridge, HomologyRestrictionShapiroDesc, TateCohomologyZeroCoind,
  CochainDescent, Nakayama/Duality, ShapiroGlue, Tate, TateCorGroupIso, TateResCorBridge, …). **These are
  carrier-set edits to EXISTING seals — no flag added or removed**, so `respectTransparency` is unchanged.

- **DecidableEq-API migration (forced bump-repair, 8 files).** Upstream dropped `[DecidableEq G]` from the
  whole `groupHomology` API (`groupHomologyIso`, `groupHomology.indIso`, `groupHomology.indIso_naturality`,
  `coinflationHomology`'s `[DecidableEq (Q ⧸ N)]`). Migration: `@`-form call sites drop the decEq slot;
  non-`@` sites infer and still compile; the decEq-canonicalization machinery (`…_decEq_irrel` theorems,
  `hdec`/`Subsingleton.elim`/`Classical.propDecidable` normalization `rw` blocks) went **DEAD → deleted**.
  Files: CompleteStandardHomIntertwiner, CorLayerCoeffTransport{,Delta}, HomologyRestrictionDelta,
  HomologyRestrictionShapiroCoeffAlignmentDegOne{,NaturalityPushMid}, HomologyCoindIsoCoinf, NaturalityPush.
  One site needed an explicit `(Classical.decEq ↥K)` where the rewritten LHS no longer carried a decEq term
  for `_` to unify (PushMid:203). Touches **no** `respectTransparency` flag.

- **3 bump-dissolution tactic removals (forced bump-repair).** `#44011`/`#45277` dissolved three defeq
  bridges that previously needed an explicit tactic step, each now an over-solve ("No goals to be solved"):
  - `ContinuousInfResExact:1692` — `erw [Iso.hom_inv_id_assoc, Category.assoc]` deleted (the preceding
    `rw [reassoc_of% hc]` now closes the goal; the homology carrier being `implicit_reducible` upstream
    dissolved the homology-vs-`forgottenContCohomologyFunctor` diamond). **This is the only debt-count
    delta: erw 172 → 170** (−1 here, −1 pre-existing committed-SUMMARY staleness corrected by generate.py).
  - `LayerTransportTermHomologyIdentify:309` — redundant trailing `rfl` deleted.
  - `HomologyRestrictionShapiroCoeffAlignmentDegOneNaturalityPushMid` — `_` → `(Classical.decEq ↥K)` fix.

- **Deprecation cleanup (Edison-authorized elective, 83 files, 284 source occurrences / 307 compiler
  warnings).** v4.36.0 deprecated the `Module.End` apply lemmas in favour of the FunLike-class-generalized
  forms (`+typeChanged`, since 2026-10-26):
  - `Module.End.mul_apply` → `mul_apply_eq_comp` (189 occurrences, 57 files)
  - `Module.End.one_apply` → `one_apply_eq_self` (95 occurrences, 52 files)

  **Safety of the swap (build-verified, not assumed).** Despite the `+typeChanged` deprecation marker, the
  *propositional statements are identical* — old `Module.End.mul_apply : (f*g) x = f (g x)` ≡ new
  `mul_apply_eq_comp : (f*g) x = f (g x)`; old `Module.End.one_apply : (1) x = x` ≡ new
  `one_apply_eq_self : (1) x = x`. The "type change" is generalization to the `IsMulApplyEqComp` /
  `IsOneApplyEqSelf` classes (instances exist for `Module.End`, `End.lean:54`), and the aliases keep the
  **same explicit arg structure** `(f g x)` / `(x)`, so the two term-mode call sites
  (`mul_apply_eq_comp (P.ρ …) (P.ρ …)` in CorestrictionTransfer:124, RestrictionLimit:459) line up
  positionally. All other sites are bare names in `rw`/`simp` lists (`←` preserved). Build-certified green.
  (No `coe_sub`/`coe_one`/`coe_mul`/bare-`End.` sites exist in CFT.)

- **Debt accounting (the mechanical gate — generate.py recount on the final tree).** `respectTransparency`
  **437 → 437 (NEUTRAL** — confirmed 3 ways: raw grep working-tree == HEAD, zero flag-lines in the diff,
  generate.py identical). Only count delta: **erw 172 → 170**. **Strict total 800 → 798.** No seal added or
  removed; no deletion; no terminal-`rfl`/cast flag retirement (verified: 0 `respectTransparency` lines and
  0 `set_option` lines in the `.lean` diff).

- **Catalogued, decision pending (not fixed in this commit).** v4.36.0's `unusedDecidableInType` linter now
  flags **99** CFT lemmas that still declare a now-unused `[DecidableEq G]` param (post-DecidableEq-API
  migration: `groupHomologyIso_comparison_eq_homologyMap`, `deflTransfer_reduce`,
  `tensorIndChain_mk_tmul_single`, …). These are *warnings*, not errors; cleaning them (drop the param +
  `classical` in the proof, per the linter hint) is a separate elective pass — **held for an Edison call**,
  tracked here as a known post-bump warning class.

- **Disposition.** On `debt/g20-build-certifiable` (PR #58), **HELD** (do not merge to main without explicit
  confirmation). No upstream ask arises (`#44011`/`#45277` already upstream; the deprecations are upstream's
  own renames). See [[master-bump-deferred-deprecations]], [[implicit-reducible-lever-reach]],
  [[implicit-reducible-honest-seam]], [[verify-debt-reduction-before-claiming]].

---

### G40. Post-v4.36.0 L0 re-run: the bump is frontier-neutral, but the 3 modules §G38's scan skipped hold a fresh clean seal vein — **6 `respectTransparency` flags retired, build-certified (437 → 431; strict total 798 → 792); full build green 10674 jobs, 0 sorries** (on `debt/g20-build-certifiable` = PR #58, **HELD**, 2026-11-16)

Edison (same governing instruction as §G39): *"…then re-run tech debt removal? (… many PRs about Algebra/Homology like #44011) Maximum effort, don't worry about the cost."* §G39 did the bump; §G40 is the re-run of the removal lever against the bumped tree. Two findings — one negative (the bump opened nothing at the frontier), one positive (a vein the earlier scan never saw).

- **(A) The bump is `respectTransparency`-neutral at the per-flag frontier (airtight negative).** A min-vs-min
  `seamcheck` diff (`--upstream min`, the same mode as the pre-bump §G38 frontier snapshot) over the 13 densely-flagged
  modules both scans covered: of **461** load-bearing (declared-FAIL) flags, **0 became removable** post-bump and **0
  regressed**. The `#44011`/`#45277` homology `implicit_reducible` work (the exact §G34–§G38 lever, now upstream) did
  **not** dissolve a single CFT flag — plain removal still opens nothing. Root cause (confirmed in §G39): the homology
  carriers are reducible only inside upstream's **own** `attribute [local implicit_reducible] … in` scopes (Homology.lean
  402/729/738), which do not leak into CFT's elaboration; the globally-reducible `ofHas*` constructors sit buried among
  dozens of other opaque carriers. Comparing in the same mode matters: `--upstream superset-ours` over-reports FAIL, so a
  FAIL→OK transition can never surface under it (lesson re-confirmed).

- **(B) The actionable vein: 3 modules §G38's scan *skipped* (`checked=0`) now scan cleanly under v4.36.0 + slicing.**
  `RestrictedDeflationNeg`, `CompleteResolutionTateBridge`, `TotalComplexQuasiIso` each bailed before any check in the
  pre-bump snapshot (dense modules, pre-slicing) — so §G38's *"clean-win vein effectively exhausted"* was true only for the
  modules it actually evaluated; coverage, not reality, was the limit. Re-scanned (`--jobs`, `--cache none`,
  `--slice-threshold 10 --slice-size 5`) they yield **17 declared seal candidates** (flag-carrying decls with a genuine
  defeq seam) among 53 total FAIL rows. **6 are clean** single/double *upstream-named-carrier* seals; the other 11 are not.

  | # | module | flag@L | decl | carrier(s) | verdict |
  |---|---|---|---|---|---|
  | 1 | RestrictedDeflationNeg | 1268 | `tateNegCyclesHom_iCycles` | `HomologicalComplex.iCycles` | **SEAL** |
  | 2 | RestrictedDeflationNeg | 1441 | `tateNegCyclesInv_iCycles` | `HomologicalComplex.iCycles` | **SEAL** |
  | 3 | RestrictedDeflationNeg | 1283 | `tateNegTermHom_mem_ker` | `iCycles`, `Submodule.subtype` | **SEAL** |
  | 4 | RestrictedDeflationNeg | 1546 | `tateNegTermInv_restrictionXIso_mem_cycles` | `iCycles`, `Submodule.subtype` | **SEAL** |
  | 5 | TotalComplexQuasiIso | 1194 | `singleColumnKerIncl_comp_truncLEProj` | `CategoryTheory.NatTrans.mapHomologicalComplex` | **SEAL** |
  | 6 | TotalComplexQuasiIso | 936 | `stupidTrunc_d_eq` | `HomologicalComplex.stupidTruncXIso`, `…restrictionXIso` | **SEAL** |
  | — | TotalComplexQuasiIso | 1452/1653 | `stupidTruncXIso_hom_d`(`_gen`) | `Eq.mpr`, `eqToHom`, `eqToIso`, `stupidTruncXIso` | NOT-CLEAN (motive-cast glue) |
  | — | TotalComplexQuasiIso | 2320 | `outerTruncStepTotalSES_δ_eq_homologyMap_φ` | `Eq.mpr`, `totalFunctor`, `eqToHom`, `eqToIso`, `XIsoOfEq` | NOT-CLEAN (glue) |
  | — | RestrictedDeflationNeg | 1332/1457 | `tateNegIsoHomology_{hom,inv}_mkQ` | `homologyπ`, `iCycles`, **`tateComplexFunctor`, `tateCohomologyFunctor`, `TateCohomology.isoGroupHomology`**, `Submodule.subtype`, `Function.Injective` | NOT-CLEAN (needs=7, CFT-local carriers + `Function.Injective`) |
  | — | CompleteResolutionTateBridge | 718/753/795/878/904 | `inhomogeneousCochainsStandardHomIso_…` etc. (×5) | `linearYoneda` + Finsupp/MonoidAlgebra/ConnectData/Action storms (needs 8–18) | NOT-CLEAN (large multi-carrier) |

  (`moduleCatHomologyIso_hom_mkQ_of_π`@1232 is a **separate flag variant** — `respectTransparency.types`, not plain
  `respectTransparency` — not a plain-flag candidate; left as counted debt.)

- **Each of the 6 is LEAD-confirmed then build-arbitrated.** Per candidate: `seamcheck --assume <carrier(s)>` vs baseline
  on its module → the target decl goes **FAIL→OK (cleared)** with **zero relocation** (no new FAIL appears); then the
  `set_option … respectTransparency … false in` flag is replaced by `attribute [local implicit_reducible] <carrier(s)> in`
  and the module **rebuilds green with no over-solve** (no *"No goals to be solved"*, no *"simp made no progress"* — the
  `simp only [HomologicalComplex.iCycles, …]` + terminal `rfl` proofs stay intact). **The BUILD is the arbiter**, the
  `--assume` LEAD the corroboration — exactly the §G34–§G38 discipline.

- **seamcheck blind spot (expected, not a regression).** After a seal the `respectTransparency` marker is gone, so
  `seamcheck` reclassifies the sealed decl from *declared*-FAIL to *hidden*-FAIL (it does not recognise
  `implicit_reducible … in` as a marker) — observed directly on `tateNegCyclesHom_iCycles`/`…Inv_iCycles` in the post-seal
  baseline. This is the documented blind spot ([[implicit-reducible-honest-seam]]); the green build with the flag removed
  is the honest retirement. **Do not re-scan a sealed module and read the hidden-FAIL as a reopened seam.**

- **Honesty.** `lake build` (full tree) **green, 10674 jobs, 0 sorries**; the diff is **exactly 6 clean seals** (6
  `set_option … respectTransparency … false in` removed, 6 `attribute [local implicit_reducible] … in` added, **zero**
  other `.lean` edits — mechanically verified via `git diff --numstat`: RDN 4/4, TCQI 2/2). `respectTransparency` recounted
  **−6** by generate.py (437 → 431; strict 798 → 792). No deletion, no terminal-`rfl`.

- **Disposition.** On `debt/g20-build-certifiable` (PR #58), **HELD** (do not merge to main without explicit confirmation).
  Cumulative genuine L0 carrier reduction since §G20: **+12 (§G34) +3 (§G35) +29 (§G36) +2 (§G37) +10 (§G38) +6 (§G40)
  = 62** under v4.36. No new upstream ask arises (all 6 carriers seal *locally*; an upstream ask would arise only for a
  carrier that cannot). The **11 NOT-CLEAN** rows stay as counted debt: the `Eq.mpr`/`eqToHom`/`eqToIso` motive-cast glue
  and the CFT-local (`tateComplexFunctor`/`tateCohomologyFunctor`/`isoGroupHomology`) + `Function.Injective` carriers are
  not upstream-named-def seals, and the 5 `CompleteResolutionTateBridge` rows are large multi-carrier (`linearYoneda` +
  Finsupp/MonoidAlgebra/ConnectData storms) — any of these would be proof-surgery, **greenlight-gated**. **Methodology note
  for future mining:** the frontier scan must cover *every* dense module; a module that bails (`checked=0`) silently hides
  a vein — re-scan bailed modules with slicing before declaring a frontier exhausted. See
  [[implicit-reducible-honest-seam]], [[implicit-reducible-lever-reach]], [[freewin-build-is-arbiter]],
  [[verify-debt-reduction-before-claiming]].

---

### G41. Second master bump: repin to Mathlib master `1b009c293` (#45277 landed today), on top of §C26 — **build green 10674 jobs, 0 sorries/0 sorryAx; strict-NEUTRAL (792), respectTransparency-NEUTRAL (431); −23 upstream-redundant `implicit_reducible` seal statement-lines; warnings 8 → 7 (zero new)** (on `debt/g20-build-certifiable` = PR #58, HELD, 2026-11-17)

Edison: *"On top of what you did, can you bump again to the newest master, note that #45277 has landed today."* A second repin of the Mathlib dependency (`0bc832dfa` → master HEAD `1b009c293`, 2026-11-17; toolchain `leanprover/lean4:v4.36.0` unchanged) layered on the §C25/§C26 review-fix commit `29c68c4f5`. #45277 (with #44011, the "homology `implicit_reducible` work, now upstream") is the headline landed PR, and it is exactly the lever behind finding (B).

- **(A) The bump is debt-NEUTRAL at every strict-counted marker.** git-diff marker delta (HEAD → working tree, baseline-independent): `set_option maxHeartbeats` +0/−0, `backward.isDefEq.respectTransparency` +0/−0, `erw [` +0/−0, `change` +0/−0, `sorry`/`admit` +0/−0. generate.py recounts the working tree at **strict total 792, respectTransparency 431** — identical to §G40's post-seal numbers → the bump moves neither frontier (consistent with §G40's negative finding; the L0 vein stays sealed where §G40 left it, 62 cumulative carriers since §G20).

- **(B) −23 upstream-redundant `implicit_reducible` seal statement-lines.** #45277/#44011 now provide the homology / `ComplexShape.*` / `HomologicalComplex.single` / `Ext` / `ConnectData.*` reducibility upstream, so the hand-installed `attribute [local implicit_reducible] … in` seals over those carriers became redundant. git diff: **+16 / −39 = net −23** `implicit_reducible` statement-lines across ~15 modules (`TateCohomologyZeroCoind`, `Cup/CochainDescent`, `Nakayama/Duality`, `ShapiroGlue`, `ShapiroGlueHomology`, `ChainComplexConnectHomotopy`, `HomologyRestrictionShapiroDesc`/`…StandardBridge`, `InflationRestriction`, `FiniteRepZeroModelTate`, `TateResCorBridge`, `AcyclicResolution`, `Tate`, `TateCorGroupIso`). Not strict-counted (the seam category is tracked separately); net effect is CFT carries 23 fewer hand-seals because upstream now supplies them. Working tree holds 101 `implicit_reducible` statement-lines total.

- **(C) The forced API adaptations (all meaning-preserving, build-arbitrated).**
  1. **cokernel w-arg flips (statement-embedded, the carved-out exception).** The new `cokernel.map` / `preserves_cokernel_iso_comp_cokernel_map` expect a FLIPPED w-arg vs the old; only compiler-flagged cokernel-side w-args toggled `.symm` — kernel w-args verified UNCHANGED tree-wide (mechanical audit). Proof-irrelevant (`w` is a `_ = _` proof), meaning-preserving — the documented exception.
  2. **`cokernelEpiComp` / `cokernelCompIsIso` argument reorder (NEW this bump — flagged).** The new Mathlib regenerated these via `@[to_dual]` from `kernelCompMono` (`Mathlib/.../Limits/Shapes/Kernels.lean:530`, doc "`f` epi ⇒ `cokernel (f ≫ g) ≅ cokernel g`") with the two morphism binders SWAPPED, so the old spelling no longer typechecks and the swapped spelling denotes the **identical iso of the identical type** (`cokernelEpiComp a b` new ≡ `cokernelEpiComp b a` old). Appears in def bodies (allowed — the def's ascribed type is unchanged and compiler-checked, e.g. `cokernelTateToNorm0`, `tateCohomologyIsoNormQuotient`) AND in one lemma **conclusion** (`cokernelEpiComp_tateAlpha0_naturality`'s equation, where both sides keep the identical iso type). Meaning-preserving (same `.hom`, same type), build-corroborated, independently confirmed by a decl-by-decl diff audit. **This is a second meaning-preserving API-adaptation beyond the literal cokernel-w-flip exception — called out explicitly per the "flag in report" discipline.**
  3. **AddCommMonoid instance-diamond type ascriptions.** `-- BUMP` `(ModuleCat.ofHom (…) : ModuleCat.of k X ⟶ ModuleCat.of k Y)` ascriptions in proof bodies (`TateLESBoundaryZeroSnakeExactInput`) pinning the `ModuleCat ⟶ ModuleCat` type where the bump re-opened a "declaration has metavariables". Proof-body only.
  - Plus: one genuine-new-warning fix (`CorLayerCoeffTransportDelta`: upstream dropped `DecidableEq` from `groupHomology.indIso`, so `[Finite G]` became an unused auto-section-var at `corLayerCoinvIndIso_δ_naturality` — fixed by extending the pre-existing `omit [Finite U] [Finite K] in` to `omit [Finite G] [Finite U] [Finite K] in`, idiom-matching the file's line-112 omit; **not** a suppression); redundant trailing `rfl` / `exact Iff.rfl` / `rw [Category.assoc]` drops where the bump made them no-ops; and the `TateCorGroupIso` `set_option maxHeartbeats 400000` / `attribute [local instance 10000] Fintype.ofFinite` reorder that cleared a stale maxHeartbeats warning (set_option count net 0 — reordered, not removed).

- **(D) Warnings 8 → 7 (zero new).** HEAD (§C26) documented 8 residuals. Full clean rebuild (10674 jobs, LAKE_RC=0, 0 errors, 0 sorryAx) emits **7**, a strict SUBSET of the 8: 1 UDIT (`GroupHomologyIsoComparison:64`) + 4 concreteInstance `[NeZero …]` (`DiagonalCornerBridge:162`, `Compat:2990`, `DeflationCupProjectionGenuineDecoupledBase:168`, `CompatLayerDeltaBothSeamPosCts:118`) + 2 maxHeartbeats (`HomologyIndIsoCoinf:683`, `HomologyRestrictionDelta:60`). The 8th (a maxHeartbeats on `TateCorGroupIso`) cleared via the reorder in (C); the CorLayer section-var warning the bump introduced was fixed before counting → net **−1 warning, 0 new**.

- **(E) Honesty.** Diff scanned: **0** `set_option linter.X false` / `@[nolint]` / `sorry` / `admit` / `native_decide` added; **0** `theorem`/`def`/`lemma` name/binder/hypothesis/conclusion-math changes (only the meaning-preserving cokernel-API adaptations of (C), each keeping its iso type identical). Full 31-file `.lean` diff audited decl-by-decl (independent pass): **ALL LEGITIMATE, 0 forbidden**; kernel w-args mechanically verified unchanged tree-wide.

- **Disposition.** New commit on top of `29c68c4f5` on `debt/g20-build-certifiable` (PR #58), **HELD** (DRAFT, do not merge without explicit confirmation). Dashboard `index.html`/`SUMMARY.md` regen deferred to merge (§C25/§C26 precedent — they carry an in-flight §G21 state; regenerated transiently only to read the 792/431 counts, then reverted). See [[master-bump-deferred-deprecations]], [[implicit-reducible-honest-seam]], [[freewin-build-is-arbiter]], [[verify-debt-reduction-before-claiming]].

---

### G42. Third master bump: repin to Mathlib master `58187470c` (2026-11-18, 45 commits past `1b009c293`) — **build green 10674 jobs, 0 sorries/0 sorryAx; strict-NEUTRAL (792), respectTransparency-NEUTRAL (431), seals-NEUTRAL (92); warnings 7 → 7 (zero new); 3 `to_dual` API shifts absorbed in 5 files** (branch `bump/mathlib-master-20261118` off `main @ fd45e6e56`, 2026-11-18)

Edison: *"bump to the newest version of master"* (after first asking for "the final version of mathlib that has the v4.36.0 tag" — the `v4.36.0` tag `fc4f59e5` is 71 commits *behind* our previous pin, so the two readings pointed in opposite directions; Edison picked master). Repin `1b009c293` (2026-11-17) → master HEAD **`58187470c1169402745f3a49bb9235a33abd0005`** (2026-11-18T13:48Z, "chore: update Mathlib dependencies 2026-11-18 (#46143)"); toolchain `leanprover/lean4:v4.36.0` unchanged; no `v4.37.0` tag exists yet. Transitive dependency revisions (batteries/aesop/Qq/proofwidgets/importGraph/LeanSearchClient/plausible/Cli/aftk) unchanged by `lake update mathlib`; all 8406 Mathlib oleans served by `cache.mathlib.org` (no Mathlib source build).

- **(A) The bump is debt-NEUTRAL at every tracked marker.** git-diff marker delta (HEAD → working tree): `set_option` +0/−0, `backward.isDefEq.respectTransparency` +0/−0, `erw [` +0/−0, `implicit_reducible` +0/−0, `sorry`/`admit`/`native_decide` +0/−0. `generate.py` recount: **strict total 792, respectTransparency 431 (4 upstream-mirrored / 427 removable), erw 170, maxHeartbeats 33, maxRecDepth 14, linter 141**; `implicit_reducible` seal statement-lines **92** — all identical to §C28's post-idx-65 state. Unlike §G33/§G41, this bump retires **no** seals for free (none of the 45 commits touches the carriers CFT seals).

- **(B) Three `to_dual` regenerations forced API adaptations — all meaning-preserving, build-arbitrated, `#check`-verified against the new oleans before editing.**
  1. **`Limits.preserves_cokernel_iso_comp_cokernel_map` → `preservesCokernelIso_comp_cokernelMap`** (Mathlib #46132, `Preserves/Shapes/Kernels.lean`): now regenerated by `@[to_dual]` from `kernelMap_comp_preservesKernelIso_inv`, so the deprecated alias carries the **NEW** type — `f : Y ⟶ X`, `g : Y' ⟶ X'`, `p : X' ⟶ X`, `q : Y' ⟶ Y`, `hpq : q ≫ f = g ≫ p` — i.e. the roles of `f↔g` and `p↔q` are swapped relative to the old explicit lemma (a rename alone would NOT compile: "argument … has type `L₁ hT ⟶ L₁ hT'` but is expected to have type `… ⟶ …`" at `NormSnakeDeflation:251`, `TateLESBoundaryZeroSnakeLayer:927`). Fix recipe: permute explicit args `(f, g, p, q) ↦ (g, f, q, p)`, keep `hpq` and any trailing `.symm`; the instantiated equation is then **literally the old one** (same `PreservesCokernel.iso … .hom ≫ cokernel.map … = G.map (cokernel.map …) ≫ …`). 5 code sites: `ContCohomology/NormSnakeDeflation:248` (`hcok`), `ClassFormations/TateLESBoundaryZeroSnakeLayer:924` (`e_cok`), `ClassFormations/RestrictedNormSnakeDeflation':473` (`restrictedNormSnakeQ_e_cok'`), `ClassFormations/RestrictedNormSnakeDeflation:1752` (`restrictedNormSnakeQ_e_cok`) and `:2200` (`normSnakeCokerLeg_e_cok`); 9 doc-comment mentions renamed. The three `restrictedNormSnakeQ_e_cok*`/`normSnakeCokerLeg_e_cok` sites are `def`s with INFERRED types — the inferred type is the identical equation (compiler-checked by every downstream consumer rebuilding green). **Flagged per the "flag in report" discipline as a meaning-preserving API adaptation of the §G41-`cokernelEpiComp` kind (same `to_dual` arg-permutation genre).**
  2. **`Limits.kernel_map_comp_preserves_kernel_iso_inv` → `kernelMap_comp_preservesKernelIso_inv`** (same PR; kernel side is the `to_dual` *source*): deprecated alias, signature **identical** — drop-in rename at 5 code sites (`NormSnakeDeflation:253`, `TateLESBoundaryZeroSnakeLayer:893`, `RestrictedNormSnakeDeflation':509`, `RestrictedNormSnakeDeflation:1813`, `:2477`) + 9 doc-comment mentions.
  3. **`Limits.PreservesCoproduct.inv_hom` → `PreservesCoproduct.iso_inv`** (`Preserves/Shapes/Products.lean`, regenerated from `PreservesProduct.iso_hom`): the old name was **deleted with no deprecated alias** ("Unknown identifier"); identical statement `(PreservesCoproduct.iso G f).inv = sigmaComparison G f`, still `@[simp]`. 1 site: `GroupCohomology/Triviality/PElementary:535` (`rw [… ← PreservesCoproduct.iso_inv …]`).
  - **Checked and needing NO action** (pre-scan over the full 45-commit diff, 1117 Mathlib files, identifier-boundary grep of all 1267 CFT modules + `#check` of every touched signature): `ShortComplex.comp_τ₃` is also arg-swapped by `to_dual` (#43804) but all 9 CFT uses are bare `rw`/`simp only` list entries (rewrite-rule shape unchanged); `ShortComplex.π₃`/`π₃_map`/`π₃_obj`, `PreservesCokernel.iso`/`π_iso_hom`, `isColimitOfHasCokernelOfPreservesColimit`, `PreservesKernel.*`, `PreservesCoproduct.iso` regenerated with identical signatures (146/20/18/9/81/3 CFT sites, all positional); the `Limits/Opposites` `colimit*Iso*` renames, `HasFiniteColimits` class regeneration, `SplitCoequalizer` module deprecation, `Set/Finset.nonempty_iff_ne_empty` deprecations, `ContinuousLinearEquiv.equivOfInverse` → `ofContinuousLinearMap`, FreeGroup monad deprecations, `EqvGen.*` moves — **0 CFT sites each**. The flagged non-static risk (regenerated `π₃` body shifting `.implicit`-transparency seams in 22 seam-carrying modules; new `QuotientGroup.mk_eq_one_iff`/`out_mem_iff` simp lemmas) did **not** materialise — every module compiled unchanged.

- **(C) Warnings 7 → 7 (zero new).** Pass 1 (full purge, old names) emitted the 4 deprecation warnings of (B.1)/(B.2) plus 4 residuals before stopping at 3 errors; after the fixes, the incremental pass 2 and the authoritative full-olean-delete census both emit **exactly the 7 documented §C25/§C27 residuals** — 1 UDIT (`GroupHomologyIsoComparison:64`), 2 Unscoped `maxHeartbeats` (`HomologyIndIsoCoinf:683`, `HomologyRestrictionDelta:60`), 4 concreteInstance `[NeZero …]` (`DiagonalCornerBridge:162`, `Compat:2990`, `DeflationCupProjectionGenuineDecoupledBase:163`, `CompatLayerDeltaBothSeamPosCts:118`). Census: **10674 / 10674 jobs, LAKE_RC=0, 0 errors, 0 `sorry`/`admit`/`sorryAx`**.

- **(D) Honesty.** Diff scanned mechanically: **0** `set_option linter.X false` / `@[nolint]` / `sorry` / `admit` / `native_decide` added; **0** `theorem`/`lemma`/`def`/`abbrev`/`instance` header lines touched; every changed Lean line is a proof body, a `def` body (inferred type unchanged), or a doc-comment identifier rename (48 lines ±, 5 files). The `README.md` pin table (stale since v4.35.0-rc3 / Mathlib `8de4fb7272`) updated to the live pins; the rest of that README "Status" section still describes the original 138-file Foundations port and is flagged as stale documentation (not a bump concern).

- **Disposition.** Branch `bump/mathlib-master-20261118` off `main @ fd45e6e56` (the #58 merge); PR → `main` (Edison: the bump target is `main`). Dashboard regenerated for real at the bump commit (first regen on `main` since `40f40da5a`). See §G41 (previous bump), §C28 (the state this bump was measured against), [[master-bump-deferred-deprecations]].

---

### G43. Fourth master bump: repin to Mathlib `6c9a0a07` = the LAST `v4.36.0`-toolchain master commit (bors merge of #46114, 2026-11-19), absorbing the new `linter.style.numericProjections` sweep — **build green 10678 jobs, 0 sorries/0 sorryAx; strict-NEUTRAL (792), respectTransparency-NEUTRAL (431), seals-NEUTRAL (92); warnings 4304 → 7 (zero new, all 4297 fixed genuinely); 4241 numeric projections → named fields in 409 files** (same branch/PR as §G42, 2026-11-20)

Edison: *"bump again to commit 6c9a0a0 on that PR"* — the short SHA did not resolve through GitHub's commit endpoint (7 chars rejected), and the pre-flight reading "final version of mathlib with the v4.36.0 tag" pointed backwards; Edison clarified *"up to the merge commit of PR #46114?"*, which is the bors squash **`6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9`** (2026-11-19T16:25Z, "feat(Tactic/Inclusion/Exp): add adaptive squaring for argument reduction of `exp` (#46114)"). It is **36 commits** past §G42's `58187470c` and exactly **one commit before** `#46167` (`31ce06eaa`, tagged `v4.37.0-rc1`), which moves master's toolchain to `leanprover/lean4:v4.37.0-rc1` — so `6c9a0a07` is the newest master commit that keeps CFT on **`v4.36.0`** (toolchain unchanged; transitive dependency revisions unchanged; 8688 Mathlib oleans from `cache.mathlib.org`). Layered on §G42's commits `052076c1e`/`013c3baa6` on `bump/mathlib-master-20261118` (PR #61).

- **(A) Debt-NEUTRAL at every tracked marker.** git-diff marker delta over the 420 changed `.lean` files: `set_option` +0/−0, `backward.isDefEq.respectTransparency` +0/−0, `maxHeartbeats` +0/−0, `erw [` +0/−0, `implicit_reducible` +0/−0, `sorry`/`admit`/`native_decide` +0/−0. `generate.py` recount: **strict total 792, respectTransparency 431 (4 upstream-mirrored / 427 removable), erw 170, maxHeartbeats 33, maxRecDepth 14, linter 141**; `implicit_reducible` seal statement-lines **92** — identical to §G42.

- **(B) The headline: Mathlib's new `linter.style.numericProjections` (#45341, with #46196 dropping the `Subtype`/`Fin` exemption) is in `mathlibStandardSet`, which CFT enables via `weak.linter.mathlibStandardSet = true`.** The first (purged) build against the new pin was **green with 4304 warnings**: **4241** `Numeric projections are disallowed.` across **409 files** (by structure: `Subtype` 4139, `ObjectProperty.FullSubcategory` 67, `Fin` 24, `Representation.IntertwiningMap` 6, `OpenNormalSubgroup` 3, `OpenSubgroup` 2) + 56 deprecations + the 7 residuals. Per the standing rule (fix warnings genuinely, never `set_option linter.X false`, never `@[allow_numeric_proj]`), every one was fixed at source:
  1. **4241 numeric projections → named fields, deterministically from the linter's own output.** The linter attaches each warning to the `fieldIdx` numeral token itself (`idxStx = i.stx[0]`, columns in codepoints) and names the exact field (`[apply] Instead, use `.val``), so a validating applier (`/tmp/apply_numproj.py`, not committed) replaced the digit run at each `(file, line, col)` with the suggested field: **`.val` 2648, `.property` 1566, `.isLt` 16, `.isIntertwining'` 6, `.toOpenSubgroup` 3, `.toSubgroup` 2** — 0 validation failures (every site had a `.` before a digit run ending at a token boundary). `x.1`/`x.val` elaborate to the identical projection function (`Subtype.val x`), so the stored terms are unchanged; the build is the arbiter (green, 0 new warnings).
  2. **93 lines pushed past 100 chars by `.1 → .property`** (would trip `linter.style.longLine`) were re-wrapped by a safety-checked wrapper (`/tmp/wrap_long.py`: break at a space, head ≤ 100 codepoints, never inside a string / `--` comment / attribute line / before a closing bracket, continuation indented +4). 93/93 wrapped, 0 manual; **one** wrap split `rw [...] at` from its hypothesis `hmap` (`FlexibilityResidualLimitComparison`, "expected '*' or checkColGt") and was re-wrapped by hand at the `from` term instead — single-file verified 0 warnings. 0 added lines > 100 codepoints remain.
  3. **56 drop-in deprecation renames** (Mathlib #45865 `Subtype.val`→`subtypeVal` lemma sweep): `continuous_subtype_val` → `continuous_subtypeVal` (51 code + 3 doc-comment occurrences, 32 files) and `isOpenMap_subtype_val` → `isOpenMap_subtypeVal` (2, dot-notation). The other 74 `subtypeVal` renames in the range have 0 CFT sites.
  4. **3 proof-level fixes for `Rep.coinvariantsTensorFreeLEquiv_apply` / `_symm_apply`**, deprecated upstream with "This is proved by `simp`" and **no replacement name** (`simps` dropped from the now-`abbrev` `coinvariantsTensorFreeLEquiv`). `simp?` against the new oleans gives the closing set `tensor_V, tensor_ρ, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap` (`tensor_ρ` is a `rfl` lemma, so `simp` also rewrites the implicit `DFunLike.coe` type argument — exactly the "rfl bridge" role the deprecated `_apply` lemma played). `HomologyRestrictionShapiroDesc.chainsIso_hom_f_single`/`'`: `coinvariantsTensorFreeLEquiv_symm_apply` in the `simp only` list → `tensor_V, tensor_ρ, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap` (trailing `rfl` unchanged); `HomologyRestrictionShapiroMidSES.coinvariantsTensorFreeFinsupp_apply_gen`: `rw [← coinvariantsTensorFreeLEquiv_apply, …]` → a single `simp only [LinearEquiv.trans_apply, coinvariantsTensorFreeLEquiv, LinearEquiv.coe_ofLinearMap, tensor_V, tensor_ρ, coinvariantsTensorFreeToFinsupp_mk_tmul_single, TensorProduct.finsuppScalarRight_symm_apply_single]` (every supplied lemma confirmed used by `simp? only`, so no unused-simp-arg warning; stale comment rewritten). No `erw`, no `set_option`, statements untouched; both files single-file verified 0 warnings.
  - **Checked and needing NO action** (pre-scan over the full 36-commit diff, 1579 Mathlib files of which 1370 are the upstream `.1→.val` sweep itself; 123 removed / 302 added / 218 header-changed FQNs intersected with CFT's 50,618 dotted identifiers and 15,739 declared FQNs; new signatures `#check`'d): `Iso.isIso_inv` (now `to_dual`-generated, signature identical; 1 CFT site), `homOfLE_leOfHom` (`@[simp]` dropped; CFT's 1 use is an explicit term), `LinearMap.comp_id_moduleCat`/`id_moduleCat_comp` deprecated (0 sites), `Finsupp.prod_attach_index`→`Finset.…` (0), `WithBot.recBotCoe` arg renames (0), the `*_congr` lemma arg changes (`9a4f16460`, 0), the Fubini/Limits `to_dual` regenerations incl. the role-permuted `Prod.fac'`, `csSup_Ioc`, `Finset.card_Ioc_eq_card_Icc_sub_one` (0 CFT sites each), 0 FQN clashes. Watch item `Nakayama/SplittingModule:555` (new `MonoidAlgebra.coeff_sub_apply` simp lemma) compiled unchanged.

- **(C) Warnings 4304 → 7 (zero new).** Authoritative full-olean-delete census: **10678 / 10678 jobs, LAKE_RC=0, 0 errors, 0 `sorry`/`admit`/`sorryAx`**, exactly the 7 documented §C25/§C27 residuals — 1 UDIT (`GroupHomologyIsoComparison:64`), 2 Unscoped `maxHeartbeats` (`HomologyIndIsoCoinf:683`, `HomologyRestrictionDelta:60`), 4 concreteInstance `[NeZero …]` (`DiagonalCornerBridge:162`, `Compat:2990`, `DeflationCupProjectionGenuineDecoupledBase:163`, `CompatLayerDeltaBothSeamPosCts:118`). Pass-1 (pre-fix) and pass-2 (post-fix, incremental) logs: `/tmp/bump2_build1.log`, `/tmp/bump2_build2.log`.

- **(D) Honesty.** Diff scanned mechanically over all 420 files: **0** `set_option linter.X false` / `@[nolint]` / `@[allow_numeric_proj]` / `sorry` / `admit` / `native_decide` added; **0** `theorem`/`lemma`/`def`/`abbrev`/`instance` **signatures** changed — the single header line in the diff is `cocycleColumnSum`, whose same-line *body* `c.1 (τ, σ)` became `c.val (τ, σ)`. All other changed lines are projection-token renames, lemma-name renames (incl. doc-comments), the 93 re-wraps, and the 3 proof bodies of (B.4). `README.md` pin table refreshed.

- **Upstream note (for `dashboard/upstream-suggestions.md` §0 context, no CFT action):** the `numericProjections` linter is now the dominant bump cost for downstream repos (4241 sites here); its per-site field suggestion makes a log-driven mechanical fix sound, but the follow-on `longLine` collisions (93/4241 ≈ 2%) still need a wrap pass — a `--fix` mode upstream would remove that.

- **Disposition.** Same branch `bump/mathlib-master-20261118` / PR #61 (now two bumps: §G42 `58187470c` then §G43 `6c9a0a07`); dashboard regenerated at the §G43 commit. Merge of #61 awaits Edison's explicit go (operator decision, not inferred). See §G42, [[master-bump-deferred-deprecations]].

### G44. First downstream dependency PR from global-class-field-theory: `groupCohomology.herbrandG_coind` (PR #62, 2026-11-22) — **debt-neutral: strict 792 → 792, `respectTransparency` 431 → 431, documented residual warnings 7 → 7; additive, no existing statement or signature touched.**

Context: the global-CFT swarm (mathlib-initiative/global-class-field-theory, NSW Ch. VIII on CFT_clean's abstract class formations) routes every change it needs in CFT_clean through an `upstream/cft/NNNN-<slug>/` proposal (`series.patch` + README) that is verified against CFT_clean's own gate in a scratch (`scripts/upstream_check.sh`), re-verified by its reviewer, re-run on the host by the PR cutter, and only then opened as a PR here. This is the first: proposal `0003-herbrand-coind`, task `gcft-201-herbrand-induced-upstream`, blueprint node `thm:herbrand-induced`.

- **(A) What.** One theorem added to `CFT/RepresentationTheory/Homological/GroupCohomology/FiniteCyclic/HerbrandG.lean`, next to `herbrandG_mul` / `herbrandG_eq_one_of_finite`: `groupCohomology.herbrandG_coind [IsCyclic G] (H : Subgroup G) (A : Rep ℤ H) (hA : HerbrandGDefined A)` — the Herbrand quotient of a coinduced module equals that of the inducing module (1 file, +20 lines). It is the Shapiro step of the global first inequality, `h(J_{L,S}) = ∏_{v∈S} h(G_w, L_wˣ)`.
- **(B) Debt.** No marker added or moved: `set_option` / `backward.isDefEq.respectTransparency` / `maxHeartbeats` / `erw` deltas all +0/−0; dashboard strict total 792 (unchanged), `respectTransparency` 431 (unchanged); 0 added lines with `sorry`/`admit`/`native_decide`; the 7 `warning: CFT/…` lines of a full build are the documented residuals of §G43 (D), none new; `#print axioms groupCohomology.herbrandG_coind` = `[propext, Classical.choice, Quot.sound]`.
- **(C) Verification.** `lake build` green in the proposal scratch (worker), re-run by the global reviewer, re-run on the host by the PR cutter with the same `scripts/upstream_gate_lib.sh`: PASS; CI `Build` green on `a9fc2dea2`. The cutter's `STATEMENT-HEADERS CHANGED: 1` is the detector listing the NEW theorem's header (additions are listed as headers); no existing header appears in the diff.
- **Disposition.** Branch `gcft/0003-herbrand-coind` / PR #62. The proposal did not carry CFT_clean's own bookkeeping, so this entry and the regenerated dashboard (`SUMMARY.md`/`index.html` stamp moves to this commit; counts unchanged) were added by the operator in a follow-up commit; from now on every `upstream/cft` series must include its §G-entry and the regenerated dashboard (the global worker/reviewer briefs were updated on 2026-11-22). Merge: operator, under Edison's delegated rule for dependency PRs (swarm reviewer approve + host-side gate green + zero existing-statement changes), after CI on this commit. global-class-field-theory adopts it at its next pin bump; until then its `thm:herbrand-induced` declaration stays an anchored `sorry`.
### G45. feat(FiniteCyclic): Herbrand quotients of lattices in a real representation — `groupCohomology.herbrandG_eq_of_isZLattice`, new module `FiniteCyclic/HerbrandLattice.lean`, second dependency PR from global-class-field-theory (proposal `0004-herbrand-lattice`, 2026-11-22) — **debt-neutral: strict 792 → 792, `respectTransparency` 431 → 431, documented residual warnings 7 → 7; additive: 8 new declaration headers (`+`), 0 existing headers (`-`), no existing statement or signature touched.**

Context: proposal `upstream/cft/0004-herbrand-lattice/` of global-class-field-theory (task `gcft-205-lattice-herbrand-upstream`, blueprint node `def:lattice-herbrand`), routed exactly like §G44: `scripts/upstream_check.sh` runs CFT_clean's own gate in a scratch, the swarm reviewer re-runs it, and the PR cutter runs it again on the host. Unlike #62, the series carries its own bookkeeping as a second commit: this entry plus the dashboard regenerated at the Lean commit (rule of 2026-11-22, §G44 Disposition). **The number is provisional.** The series is cut against global-class-field-theory's pin `e73f1a875`, which ends at §G43. It is numbered after `main`'s highest entry (§G44 = PR #62, merged after that base). So this `TechDebt.md` hunk needs a 3-way resolution against `main` (both insert after §G43), and the PR cutter renumbers if another entry lands first.

- **(A) What.** One new module, `CFT/RepresentationTheory/Homological/GroupCohomology/FiniteCyclic/HerbrandLattice.lean` (292 lines, sibling of `HerbrandG.lean`). Imports: `FiniteCyclic.HerbrandG`, `TateCohomology.Annihilation`, `Mathlib.Algebra.Module.ZLattice.Basic`, `Mathlib.Algebra.MvPolynomial.Funext`, `Mathlib.LinearAlgebra.Matrix.ToLinearEquiv`.
  - **The public theorem** `groupCohomology.herbrandG_eq_of_isZLattice`. Hypotheses: a finite cyclic `G` acts `ℝ`-linearly on a finite-dimensional real `V` (`ρ : Representation ℝ G V`), and `A B : Rep ℤ G` are embedded `G`-equivariantly in `V` by injective `ℤ`-linear maps whose ranges are full lattices (`DiscreteTopology` + `IsZLattice ℝ`). Conclusion: `HerbrandGDefined A ∧ HerbrandGDefined B ∧ herbrandG A = herbrandG B`. Its proof is 6 lines.
  - **7 `private` helpers** (longest proof 39 lines): `exists_basis_of_isZLattice`, `eval₂_det_sum_generic`, `exists_int_intertwiner`, `toLin_smul_one_apply`, `exists_intertwiningMap_of_matrix`, `exists_intertwiningMap_of_isZLattice`, `herbrandG_eq_of_injective`.
  - **Proof.** In `ℤ`-bases of `A`, `B` that are `ℝ`-bases of `V`, the actions are integral matrices, conjugate over `ℝ` by the change of basis `P`. `det (∑_g R_B(g) X R_A(g⁻¹))` is an integral polynomial with value `#G ^ d * det P ≠ 0` at `X = P`, so it is nonzero at some integral `Z` (`MvPolynomial.funext`). That `Z` gives an injective `G`-map `A → B` whose cokernel is killed by its determinant (adjugate), hence finite. Then `herbrandG_mul` + `herbrandG_eq_one_of_finite` give equality, and `TateCohomology.finite_tateCohomology` gives definedness.
  - **Also.** The `FiniteCyclic.lean` aggregator imports the new module (+2 lines; nothing imports the aggregator, so no cycle; the default target globs `CFT.+`). `tasks/sources/reshaped_modules.json` records the module under `new_modules` (PORT_STANDARD rule 5: no port-source counterpart; read by `sigdiff port-source`).
- **(B) Debt.**
  - **No marker added or moved.** Over the 294 added `.lean` lines, `set_option` / `backward.isDefEq.respectTransparency` / `maxHeartbeats` / `erw` / `change` / `attribute` / `implicit_reducible` / `nolint` are all +0/−0. The check's banned-token scan (placeholder and escape-hatch tactics on added lines) finds 0.
  - **`generate.py` recount:** strict 792 → 792, `respectTransparency` 431 → 431, `erw` 170 → 170, `change` (soft) 1688 → 1688.
  - **Warnings.** The 7 `warning: CFT/…` lines of a full build are §G43 (C)'s documented §C25/§C27 residuals; none is new and none is in the new module.
  - **Axioms.** `#print axioms groupCohomology.herbrandG_eq_of_isZLattice` = `[propext, Classical.choice, Quot.sound]`.
  - **One soft site.** `herbrandG_eq_of_injective` contains one `convert ‹Module.Finite ℤ B›; exact Subsingleton.elim _ _`. It crosses the `Rep ℤ` diamond of §16: `Module.Finite.iff_addGroup_fg` is stated for `AddCommGroup.toIntModule ↑B`, while the hypothesis is about the carrier's own `Module ℤ` structure. The two are propositionally equal (`Subsingleton (Module ℤ M)`) but not reducibly defeq. This is §16's documented bridge (`convert inferInstance; exact Subsingleton.elim _ _`), not a counted marker.
  - **Optional follow-up.** The swarm reviewer measured a `convert`-free route: `Module.Finite.of_surjective` + `Module.finite_of_fg_torsion` on the named quotient instance, with the torsion witness rewritten through `map_zsmul`.
- **(C) Verification.**
  - **The check.** `scripts/upstream_check.sh cft upstream/cft/0004-herbrand-lattice` (global-class-field-theory; CFT_clean's gate in a scratch on `e73f1a875`) passed on the Lean commit alone (worker; swarm reviewer at both reviews) and on this two-commit series. Results: `lake build` green (10692 jobs), warnings 7 (unexpected 0), banned tokens 0, dashboard strict 792 → 792.
  - **Header count.** `STATEMENT-HEADERS CHANGED: 8` counts the 8 `+` header lines of the new file (the theorem and its 7 helpers). There is no `-` line: no existing header appears in the diff.
  - **Port-gate pieces the check omits**, run by the reviewer: `port_gate_check.py tasks`, `sorry_check.py --check`, rule 1 global options, rule 5 warnings in changed files, `sigdiff port-source` via the `new_modules` record, `sigdiff base` on the aggregator — all OK. Rules 2–4 `seamcheck.py` at gate settings: hidden ours 0, declared ours 0.
  - **Statement identity.** The reviewer checked that the theorem's `pp.all` type is byte-identical to the consumer's anchored declaration.
- **Disposition.**
  - **The series.** Commit 1 `7de16a5c8` is the Lean change. Commit 2 is this entry plus the dashboard regenerated at commit 1: `SUMMARY.md`/`index.html` stamp → `7de16a5c8`; `totalModules` 1267 → 1268; blast radius +1 on the 118 debt-carrying modules the new module imports transitively (21 rows of the `SUMMARY.md` level table); no count moves.
  - **Merging.** The dashboard hunks conflict with `main`'s §G44 stamp; regenerate after the 3-way resolution. The merge is the operator's call; no existing statement changes.
  - **Adoption downstream.** global-class-field-theory adopts this at its next pin bump. It deletes its own anchored, still unproved declaration of the same name and statement (`GlobalClassFieldTheory/FirstInequality/HerbrandLattice.lean`) and marks `def:lattice-herbrand` `\leanok`. Until then that declaration stays open, and its consumer `thm:herbrand-s-units` (the Herbrand quotient of the `S`-units, NSW proof of (8.1.1); the lattice lemma itself is not stated in NSW) depends on it.

---

## H. Decl-scoped `Fintype.ofFinite` — file-wide `attribute [local instance] Fintype.ofFinite` narrowed to the declarations that use it (branch `refactor/decl-scoped-fintype`, HELD for review, 2026-10-13)

A distinct upstream-prep campaign (debt-neutral, so no `roadmap.json` milestone — nothing moved in
the trend table). Not part of the §G flag-seam sweep; numbered `H` so it will not collide with §G5
(PR #47, held).

- **Scope & motivation.** The reshape still carried file-wide `attribute [local instance] Fintype.ofFinite`
  lines (rule 1, §... the TateCohomology cluster). A file-wide blanket silently grants `Fintype X` from
  `[Finite X]` to *every* declaration in the module, hiding which ones actually depend on it — the opposite
  of upstream-ready. This PR converts every blanket to the decl-scoped `attribute [local instance]
  Fintype.ofFinite in <decl>` form, on exactly the declarations the compiler confirms need it, so the set
  reveals which ones use it.
- **Method (compiler-driven, §C2).** Remove the blanket, rebuild, and for each `failed to synthesize
  instance … Fintype X` error insert the decl-scoped attribute above the erroring declaration's full prefix
  block (docstring / `@[...]` / modifier-`in` lines); iterate — a failing build halts dependents, so each
  pass reveals a new frontier — until green. Synthesis-error-driven ⇒ every inserted line is provably
  load-bearing (the decl-local `Fintype.ofFinite` is the *only* fix for that decl's synthesis failure);
  residual/manual placement was used only for the handful of whnf/defeq holdouts that error without a
  `failed to synthesize` line. Result: **277 default-priority + 4 priority-10000 `… in` lines across 47
  files, 0 file-wide blankets remaining.**
- **The 4 priority-10000 stragglers (preserved).** Four modules carried the blanket at `[local instance
  10000]` — a high-priority override that beats a competing ambient subtype-`Fintype`
  (`Subgroup.instFintypeSubtypeMemOfDecidablePred` / global `Fintype ↥⊥`); without it the two *data*
  instances are non-defeq and unification whnf-blows-up. Removing the blanket failed **loudly** — synthesis
  errors in 3 files + a whnf-timeout in the 4th — pinpointing exactly ONE load-bearing decl per file. Each
  kept the 10000 priority via `attribute [local instance 10000] Fintype.ofFinite in <decl>`:
  - `Annihilation::card_smul_tateCohomology`
  - `TateCorNaturality::tateCor_naturality`
  - `TateCorGroupIso::tateCohomologyCoindIso_relabel_naturality`
  - `TateChangeOfGroup::tateCohomology_trivialSubgroup_isZero`

  Every *other* declaration formerly under those four blankets now builds with **no** `Fintype.ofFinite`
  instance at all — the compiler-verified "which one uses it" the conversion set out to expose.
- **Honesty ([[verify-debt-reduction-before-claiming]]).** The blankets self-announce: a genuinely
  load-bearing decl *errors* (synthesis / whnf-timeout / defeq-timeout), it does not silently go green on a
  wrong instance, so the removed-then-reinserted set is provably minimal and load-bearing. No decl was
  downgraded default-where-10000-was-needed (the 4 stragglers keep 10000), so there is no silent
  wrong-instance pick.
- **Debt-neutral.** `generate.py`'s `SET_OPTION_RE` matches only lines beginning `set_option`; `attribute …
  in` is skipped as a decl prefix (and `attribute [local instance]` was never a counted class). Strict total
  unchanged at **999** (respectTransparency 569, erw 235, change 1696, …); the dashboard was regenerated so
  the `set_option` occurrence line-numbers track the inserted `… in` prefixes.
- **Verification.** `lake build` green (5279 jobs, 0 errors); `python3 scripts/sorry_check.py --list | tail
  -1` → `total 0 sorries, 0 axioms`; `grep -rE '^attribute \[(local )?instance( 10000)?\]
  Fintype\.ofFinite\s*$'` empty (0 file-wide blankets).
- **Stacked on the bump.** Built and verified on `chore/bump-mathlib-v4.35.0` (PR #48, held); the PR bases
  there so its diff is the conversion alone.

---

## Maintenance protocol

**After changing the debt itself:**

- `python3 dashboard/generate.py` — regenerates `SUMMARY.md` **and** `index.html`, recounts alias
  users, reports resolved annotations (prune them from `annotations.json` so it reads `0 resolved`),
  and surfaces new items as *needs triage*. Preview counts with the generator's JSON dump, which
  writes nothing. Prune `annotations.json` structurally and check the diff (Part I §3.10).
  The generator scans the working tree, so it counts the owner's uncommitted Lean edits too: on
  2026-09-28 a tracker-only regeneration picked up his work in progress as one resolved
  annotation. When `git status` shows Lean files you did not edit, regenerate in a local clone
  at `HEAD` with only your own changes copied in, and copy `SUMMARY.md` and `index.html` back.
- Sweep all three classes after any upstream seam lands, **and after any `implicit_reducible` tag
  lands in our own files**:
  - flags: `python3 dashboard/tools/sweep_set_options.py run`, then `apply`. It retests every
    scoped flag for removability under the build's options with drift and timing checks (Part II
    §14); it is resumable, and only the changed files' verdicts move;
  - `erw`: `sweep_erw.py`, plus the flag-on test of Part II §8;
  - `change`.

  Tags free debt in dependents silently. §C16's tags freed §C18's eight Induced flags and most
  likely §C19's two, and nothing noticed until a later sweep happened to look: the flag sweep had
  last run a month before the tags landed. A class that has never been swept holds dead instances
  (§C19's `change`).
- After a landing (a merge, a bump, a campaign), add its milestone to `roadmap.json` in a
  follow-up commit. The milestone names its own commit hash, and the trend table shows only
  milestones, so a landing without one is invisible even though the totals moved. Refresh
  hash-stamped output after an amend.
- Anything deferred out of a PR ("follow-up, deliberately not in this PR") becomes an entry in
  `roadmap.json` `open_items` the same day. A PR body and a chat message are not trackers,
  because nobody rereads a merged PR. If the deferral moves a documented target, such as the two
  `sorry` warnings in the README and the CI notes, record the exception where the target is
  written. Otherwise the target silently stops being true (§F16).
- After a campaign, grep `dashboard/roadmap.json` for every file and declaration the campaign
  touched, and update the entries that name them. `generate.py` recounts alias users but cannot
  check the prose of `exempt`, `not_aliases` or `open_items`, and `SUMMARY.md` renders that prose
  as live state. An audit on 2026-09-28 found five entries false:
  - the `maxHeartbeats` exemption still named `Shapiro.lean`'s budgets, which PR #19 had
    removed, and under-described `Deflation.lean`'s;
  - an importer count typed into the `CochainComplex.lean` item had drifted;
  - the `canonicalInf` item named `Inflation.lean`, `res / cor` placed `cor` in
    `ChangeOfGroup.lean`, and `tateNegIsoHomology` was called a `Finite`→`Fintype` adapter with a
    typed user count. None of those three had ever been true: the definitions have lived in
    `FiniteLayers.lean` and `Corestriction.lean` since the port, and `tateNegIsoHomology` binds
    `[Fintype G]` itself.

  So staleness is only half of it. Prose that nothing checks can be wrong from the day it is
  written, and grepping after a campaign only catches the entries the campaign touched: check an
  entry's claims against the tree when you write it. In these entries, name the items and never
  give counts ("the `-- measured` budgets in
  `Deflation.lean`", not "four"). The file's own header demands this: "Counts are NEVER stored
  here".
- Record *why* an individual item exists in `dashboard/annotations.json`, not here.
- Record a new alias verdict, exemption, or open item in `dashboard/roadmap.json`, not here.
- **Part IV (Mathlib TODOs).** When one of its PRs is opened, merged or closed, update that entry
  in place (PR number, date) and the `roadmap.json` item that points at it. When the change
  reaches our pin, retire the CFT side and delete the entry, citing the PR in the commit. A new
  upstream candidate gets the next free M-number: M-numbers are identifiers, never renumbered.
  Re-search Mathlib's open PRs before opening any entry's PR (Part I §1.14): on 2026-09-28 the
  owner opened #44272 while the list was being checked, and its first draft still said "no open
  PR".

**After learning something:**

- Sharpen a **Part I** rule in place — don't append a near-duplicate.
- Harvest with `grep -n -i -E "lesson|gotcha|dead end|trap|next session"` over the task notes *and* the gate/tool commit
  messages: ~540 KB of slab-1 notes reduced to ~25 hits, and the commit bodies of `scripts/` and `dashboard/tools/`
  carried the best-written lessons (`port-slab-01-lessons`).
- Before adding a sentence here, grep the playbook for the opposite advice on the same choice and reconcile both
  in the same edit (slab 4 found §17's `unfold f` over `rw [f]` and §20's reverse for `dite` definitions, now
  cross-referenced; `port-slab-04-finalize`).
- Add a technique or trap to **Part II** where it fits.
- Append the campaign, and any failure, to **Part III**. *A failure entry is not complete without
  the rule it produced, and that rule must also land in Part I.*
- Next time, grep the file's existing numbering (`grep -n "^### F" TechDebt.md`) before taking a section or failure
  number from a task text: a description said "### F23…" while F23 already existed (`port-slab-01-lessons`).
- A reverted or abandoned experiment is still a campaign: log it in Part III with its negative
  results. Negative results are the ones most likely to be repeated. The 2026-08-19
  `StandardResolution` experiment was reverted, went unlogged, and was reconstructed from the
  transcript a month later (§C22).

**Always:**

- Cold-build before claiming any milestone (§4).
- Update this file in the same session as the work, not afterwards. Where a session keeps an
  artifact mirror of the tracker for the owner (a session convention; its link is not recorded
  in the repo), republish it after regenerating, and ask first if it would show uncommitted
  numbers.
- Ledger edits live on the branch that carries them. Before a branch is deleted, move its
  `TechDebt.md` and memory entries to a branch that will land.
  - When PR #14 was discarded on 2026-08-31, its branch took with it a trap (a symlinked
    `.lake/packages` had rebuilt about 550 Mathlib modules), its §16/§D notes and its measured CI
    noise floors. They had to be recovered from the transcript (§F19, §D, Part II §19).
  - Facts that exist only in CI logs expire with the logs, after about 90 days. Copy them out
    first.
- **Never type a number here that `generate.py` computes.** Link to the tracker instead (Part I
  §1.10, §F6). Numbers inside Part III log entries are historical records of a moment — that is
  fine, and they are never updated.

---

# Part IV — Mathlib TODOs

Each entry is a Mathlib change this repo wants, with the exact change, where it goes and what it
retires here.

- **How it was built.** Harvested from PR #19's code and docs, which also carry older candidates
  from earlier PRs. Checked on 2026-09-28 against Mathlib master `0c51c7e4c5` and open and closed
  PRs, with a file-level overlap scan of all 3160 open PRs (file lists capped at 100 files, so
  very large PRs such as #44074 are missed). Reviewed by a skeptic; nothing was built.
- **Numbering.** M-numbers are the reviewer's overall order: quick wins first, then follow-ups,
  then items waiting on other PRs, parked items and Lean core last, with dependencies respected.
  They are identifiers and are never renumbered. Entries are grouped by topic.
- **Dates.** Statuses and PR states are from 2026-09-28. Live status is in `dashboard/roadmap.json`.
- **Before opening a PR.** Re-search Mathlib's open PRs (Part I §1.14). Strip every reference to
  this repo (Part I §6B.8) and add a Mathlib-only test.

## Quick wins that retire debt here

### M1. Tag the complex `op`/`unop` defs `implicit_reducible` (S, review an open PR)

- **Change.** Edison's #44272 puts `@[implicit_reducible, simps]` on the eight defs of
  `Mathlib/Algebra/Homology/Opposite.lean` (`HomologicalComplex.op`, `opSymm`, `unop`, `unopSymm`,
  `opFunctor`, `opInverse`, `unopFunctor`, `unopInverse`). It deletes the file's 22 `set_option`
  lines and four `#adaptation_note`s and golfs the proofs they guarded.
- **Retires here.** `op`, `unop`, `opFunctor` and `unopFunctor` in `ShapiroGlue.lean`'s file-level
  local tag line, which `isoExt_inv_naturality_linear` also relies on (§C21). Probably also the
  `rw!` in `homologyUnop_hom_naturality` (untested).
- **Related PRs.** As of 2026-09-28, #44272 (opened that day) is open with every fork CI job green
  on `481285de1f` and no reviews. Kim Morrison's #40112 (lenient `@[defeq]` for simps lemmas) was
  closed unmerged on 2026-08-26, so tagging the defs is the route.
- **Order.** Before asking for review, replace the body, still the template plus one line. Say
  that the simps lemmas, e.g. `HomologicalComplex.unopFunctor_obj`, become `@[defeq]` instead of
  `@[backward_defeq]`, so `dsimp` and `simp` can use them in dependent positions. §C23 does not
  record which 16 lemmas changed, so check `unopFunctor_obj` on master and on the branch first. Do
  not mention this repository. Add the missing space before `}` in the two `comm'` proofs ending
  `by simp [← unop_comp]}`. M9 follows as its own PR. Ping Joël Riou (M23), since #32840's new
  `LinearYonedaObj.lean` builds on `HomologicalComplex.unop` and still carries flags. The tags
  work because Lean infers `@[defeq]` at `.implicit`. If lean4#13557 (M43) moves that check to
  `.instances`, they would no longer be enough.
- **Tested.** On a module copy of the file (§C23, 2026-09-27) the tags made 16 of its 28 simps
  lemmas `@[defeq]` and freed all 22 flags, and each tag is needed. #44272's CI builds all of
  Mathlib with them.
- **Test for the PR.** The deleted notes said `respectTransparency.types true` changes generated
  signatures. Compare `#check @HomologicalComplex.homologyOp_hom_naturality_assoc` and the
  `_assoc` lemmas of `opcyclesOpIso_hom_naturality`, `opcyclesOpIso_inv_naturality` and
  `cyclesOpIso_hom_naturality` on master and on the branch, and state in the body that all four
  are unchanged. The two `HasHomology` instances for `(unopFunctor _ _).obj (op K)` need
  `useBackward` on master and compile without it under the tags; as a MathlibTest,
  `dsimp only [HomologicalComplex.unopFunctor_obj]; infer_instance`.

### M2. `Additive` instance for `groupCohomology.functor` and its `groupHomology` twin (S, to do)

- **Change.** `cochainsFunctor k G` is `Additive`, but `functor k G n` has only
  `PreservesZeroMorphisms`. After that instance in
  `Mathlib/RepresentationTheory/Homological/GroupCohomology/Functoriality.lean`, add
  ```lean
  instance (n : ℕ) : (functor k G n).Additive where
    map_add {X Y f g} := (congrArg (HomologicalComplex.homologyMap · n)
      ((cochainsFunctor k G).map_add)).trans (HomologicalComplex.homologyMap_add _ _ _)
  ```
  In `GroupHomology/Functoriality.lean`, make `chainsFunctor k G` `Additive` first, then add the
  same instance. Optionally drop the flagged `PreservesZeroMorphisms` instances, now redundant, if
  nothing names them.
- **Retires here.** `groupCohomologyFunctor_additive` in `ChangeOfGroup.lean`.
- **Related PRs.** None found (as of 2026-09-28). JX-Mo's #43983, #44263, #44265 and draft #41808
  edit the same files; rebase around them.
- **Order.** Independent. M27 starts after it.
- **Tested.** Compiles in CFT at the pin. No Mathlib-only test.
- **Test for the PR.** `map (MonoidHom.id G) (m • φ) n = m • map (MonoidHom.id G) φ n` holds by
  `(functor k G n).map_nsmul φ m`; likewise for `groupHomology`.

### M3. `groupCohomologyIso_barResolution_hom` (S, to do)

- **Change.** In `Mathlib/RepresentationTheory/Homological/GroupCohomology/Basic.lean`, right after
  `groupCohomologyIso`, add
  ```lean
  theorem groupCohomologyIso_barResolution_hom (A : Rep k G) (n : ℕ) :
      (groupCohomologyIso A n (Rep.barResolution k G)).hom =
        HomologicalComplex.homologyMap (inhomogeneousCochainsIso A).hom n
  ```
  and the `_inv` twin. At the bar resolution, `groupCohomologyIsoExt`'s final
  `(Rep.barResolution.extIso k G A n).symm` cancels against `P.isoExt`, since `extIso` is
  `(barResolution k G).isoExt n A`, and `isoOfQuasiIsoAt_hom` leaves `homologyMap`.
- **Retires here.** CFT's lemma of the same name in `ShapiroGlue.lean`, with its flag, `erw` and
  terminal `rfl`. It is used in 8 files (at 61fb401). `CorestrictionResolutionMap.lean` records
  that unfolding `groupCohomologyIso` instead costs about 20 times the kernel work.
- **Related PRs.** As of 2026-09-28, Joël Riou's draft #32840 (WIP, blocked-by-other-PR) rewrites
  both isos and adds no such lemma. The lemma survives it, since the new middle terms also cancel at
  the bar resolution.
- **Order.** Independent; open now. Tell Joël in the PR, so that #32840 reproves it (M23). Leave the
  `_eq_trans` helpers out (M37).
- **Tested.** CFT's version compiles at the pin. The Mathlib proof is read off the definitions and
  #32840's diff; untested.

### M9. `homologyUnop_hom_naturality` and `homologyUnopNatIso` (S, to do)

- **Change.** Parity with the `homologyOp` side of `Mathlib/Algebra/Homology/Opposite.lean`, in
  that section's variables and the file's `[HasZeroMorphisms V]` binders:
  ```lean
  @[reassoc] lemma homologyUnop_hom_naturality :
      homologyMap ((unopFunctor _ _).map φ.op) i ≫ (K.homologyUnop i).hom =
        (L.homologyUnop i).hom ≫ (homologyMap φ i).unop
  ```
  It is `Quiver.Hom.unop` of `homologyOp_hom_naturality`. Then build `homologyUnopNatIso`,
  `unopFunctor V c ⋙ homologyFunctor V c.symm i ≅ (homologyFunctor Vᵒᵖ c i).leftOp`, by
  `NatIso.ofComponents` (with `variable (V c) [CategoryWithHomology V] in`).
  - Add `op_unop`/`unop_op` rfl lemmas only if a reviewer asks; CFT's copies are unused. If asked,
    prefer `K.unop.opSymm = K` and `K.op.unopSymm = K`, which need no `c.symm.symm` defeq. In the
    plain form `K.unop.op = K` is `op_unop`, and CFT's names are swapped.
- **Retires here.** CFT's `homologyUnop_hom_naturality` in `ShapiroGlue.lean`, its `rw!` (with M1)
  and the unused `unop_op`/`op_unop`. Its one use is on the old-`Ext` route that #32840 deprecates.
- **Related PRs.** None found (as of 2026-09-28).
- **Order.** After M1, so the proof needs no `rw!` or flags. Mention Joël, since #32840 deprecates
  `homologyUnop`'s only Mathlib use. A plain `op_unop` may stay `@[backward_defeq]` even after
  M1, because `ComplexShape.symm` is untagged; test with `dsimp only` in a dependent position.
- **Tested.** Untested as a Mathlib change. CFT's versions compile under local tags.

### M10. Support #42781's `implicit_reducible` tag on `CategoryTheory.ihom` (S, review an open PR)

- **Change.** `@[implicit_reducible] def ihom` in
  `Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean` is the one-line hunk of #42781, added at Joël
  Riou's request. Review or approve #42781 and say the tag is useful on its own. If the `Ab` part
  stalls, ask alreadydone to split the tag out.
- **Retires here.** With M11 and a pin bump, both local tags in `DimensionShift.lean`. Alone it
  retires neither, because statements there mix `(ihom X).obj V` and `(Rep.ihom X).obj V`.
- **Related PRs.** As of 2026-09-28, #42781 (alreadydone) is open with green fork CI, comments
  from joelriou and robin-carlier and no approval. Brian-Nugent's #44144 tags `Pi.ihom` but not
  `ihom`; his drafts #44200 and #44089 edit the file near `pre`, textual only.
- **Order.** Pair with M11, and do not open a duplicate PR. The tag changes implicit unfolding in
  every closed-monoidal file; #42781's CI already builds with it, and `!radar` can give numbers.
  It lets `rfl` lemmas stated through `(ihom A).obj B` pass the `.implicit` `@[defeq]` check, which
  matters if lean4#13557 removes the lenient path (M43).
- **Tested.** CFT side only (§C16, 2026-09-25). Removing both local tags gives 23 error lines, and
  removing only this one gives 12.
- **Test for the PR.** With M11, `(ihom A).obj B = (Rep.ihom A).obj B := by with_implicit rfl`.

### M11. Tag `Rep.ihom` `implicit_reducible` (S, to do)

- **Change.** `@[implicit_reducible, simps] protected noncomputable def ihom` in
  `Mathlib/RepresentationTheory/Rep/Basic.lean`, section `MonoidalClosed`. `Rep.ihom_obj` and
  `Rep.ihom_map` can then be inferred `@[defeq]` instead of `@[backward_defeq]`.
- **Retires here.** The `Rep.ihom` local tag in `DimensionShift.lean`, and with M10 both tags. Also
  the reason for the spelling note on `ihomPrecomp` in `IhomShortExact.lean`.
- **Related PRs.** None tags `Rep.ihom` (as of 2026-09-28). jjdishere's #44074 (WIP) turns the
  file's `abbrev`s into `@[reducible] def`. #43759, #43649, #41678, #41520, #41829 and #38671 edit
  the file outside `MonoidalClosed`. All textual.
- **Order.** Best as its own PR together with M12 (same section). The alternatives are #42781
  (off-topic there) or Brian-Nugent's #44144 sweep. CFT gains only once M10 is in the pin too.
- **Tested.** CFT side only (§C16). Untested in Mathlib.
- **Test for the PR.** Test whether the tag frees the two flags on `Rep.tensorHomEquiv`, whose
  statement is `B ⟶ (Rep.ihom A).obj C`; reviewers take flag-removing tags readily. Probe
  `(Rep.ihom A).obj B = Rep.of (Representation.linHom A.ρ B.ρ) := by with_implicit rfl`, and bench
  `Mathlib/RepresentationTheory`.

### M12. `Rep` twin of `ModuleCat.monoidalClosed_pre_app` (S, to do)

- **Change.** In `Mathlib/RepresentationTheory/Rep/Basic.lean`, section `MonoidalClosed`:
  ```lean
  @[simp] theorem monoidalClosed_pre_app_hom_apply {A B : Rep k G} (f : B ⟶ A) (X : Rep k G)
      (x : A.V →ₗ[k] X.V) : ((MonoidalClosed.pre f).app X).hom x = x ∘ₗ f.hom.toLinearMap := rfl
  ```
  and the unapplied `monoidalClosed_pre_app_hom` via `LinearMap.lcomp k X.V f.hom.toLinearMap`
  (check `lcomp`'s explicit arguments). Keep it a `rfl` bridge. §C22's redefinition,
  `Rep.ihomFunctor`, bought nothing.
- **Retires here.** These copies of the fact, two of them flagged: `pre_app_hom_apply`,
  `pre_app_hom_toLinearMap` and `pre_app_hom_apply_eq_comp` (`DimensionShift.lean`), `preApp_apply`
  (`StandardResolution.lean`), the flagged `pre_app_hom_apply` (`InvariantsIhom.lean`) and
  `pre_app_hom_apply'` (`DualStandardComplexDifferential.lean`), and `ihomPrecomp_hom`
  (`IhomShortExact.lean`).
- **Related PRs.** None found (as of 2026-09-28).
- **Order.** After M10 and M11; it can share a PR with M11. Try `by with_implicit rfl`, which needs
  both `ihom` tags and maybe more; if it fails, keep `:= rfl` and say why. Today `:= rfl` gets
  `@[defeq]` through a lenient check that lean4#13557 may remove (M43).
- **Tested.** §C22 records the `toLinearMap` form by `rfl` on the 2026-08-19 pin; not re-run since.
  Untested in Mathlib.

### M17. Additive functors preserve kernels of split epis (S, to do)

- **Change.** In `Mathlib/CategoryTheory/Preadditive/Biproducts.lean`, end-of-file preservation
  section (or `Preadditive/AdditiveFunctor.lean`), for preadditive `C` and `D`:
  ```lean
  lemma preservesLimit_parallelPair_of_isSplitEpi {X Y : C} (f : X ⟶ Y) [IsSplitEpi f]
      [HasKernel f] (F : C ⥤ D) [F.Additive] : PreservesLimit (parallelPair f 0) F
  ```
  and the dual `preservesColimit_parallelPair_of_isSplitMono`. Try weakening `[F.Additive]` to
  `[F.PreservesZeroMorphisms] [PreservesBinaryBiproduct (kernel f) Y F]`. CFT's proof goes
  through `isBilimitBinaryBiconeOfIsSplitEpiOfKernel` and needs no `HasBinaryBiproducts`.
- **Retires here.** CFT's lemma of the same name in `DimensionShift.lean`.
- **Related PRs.** None found (as of 2026-09-28). Edison's #43473 (ready-to-merge, in bors
  staging) edits the same file outside this section.
- **Order.** Independent. Open it after #43473 lands; do not fold it in.
- **Tested.** Untested in Mathlib. CFT compiles the version without `HasBinaryBiproducts`.

### M18. Tate cohomology API: Noetherian and δ lemmas now, torsion later (S, to do)

- **Change.** In `Mathlib/RepresentationTheory/Homological/TateCohomology/Basic.lean`, under the
  file's `[Fintype G]` (M34 generalises it):
  - (a), S, open now: `IsNoetherian R` instances for `(tateComplex M).X n` and
    `tateCohomology M n` given `[IsNoetherian R M]`. Also `TateCohomology.epi_δ_of_isZero`,
    `mono_δ_of_isZero` and `isIso_δ_of_isZero`, mirroring the `groupCohomology` ones; `epi` is
    `(exact₁ hS n).epi_f (h.eq_of_tgt _ _)`, and `mono` comes from `exact₃`.
  - (c), S, open now: `TateCohomology.functor_map : (tateCohomologyFunctor n).map f = homologyMap (tateComplex.map f) n`
    (`rfl`). Mathlib has no such lemma, so every consumer of `CFT.Foundations.tateH0ToTateZero_naturality` that speaks
    about the functor carries an upstream `tateCohomologyFunctor` seam (`port-classformations-l23-2`; also noted in
    `TateNegOneResNaturality.lean`).
  - (b), L, later: `TateCohomology.card_nsmul_eq_zero` (`Fintype.card G • x = 0`), then
    finiteness for Noetherian `M` and finite `R ⧸ (#G)`. CFT's proof needs Tate res/cor and the
    Ĥ⁰/Ĥ⁻¹ identification, which Mathlib lacks. A chain homotopy for multiplication by `#G` on
    `tateComplex` would also do. `index_smul_tateCohomology` stays in CFT until Tate res/cor is
    upstream.
- **Retires here.** (a): `isNoetherian_tateComplex_X` and `isNoetherian_tateCohomology`
  (`Annihilation.lean`), `epi_tateδ_of_isZero` (`Shapiro.lean`). (b):
  `finite_tateCohomology_of_finite_quotient`, `isZero_tateCohomology_of_subsingleton`,
  `card_smul_tateCohomology`.
- **Related PRs.** None found (as of 2026-09-28). #43759 (joelriou), #41896 and #41829 edit the
  file away from δ; textual only.
- **Order.** (a) is independent. (b) needs M29's follow-up, M30, and Tate res/cor, which no item
  here covers.
- **Tested.** Untested in Mathlib. CFT's versions compile (§C17, §C21).

## Staged in `CFT/ForMathlib`

### M4. Witness-producing `ShortExact.exists_δ_apply` (S, to do)

- **Change.** Open the staged PR with `exists_δ_apply_of_g_eq` and `exists_δ_apply`, the
  witness-producing forms of `δ_apply`. From a cycle `x₃` and a chosen lift `x₂`, the first returns
  `x₁` with `S.f.f j x₁ = S.X₂.d i j x₂` such that `hS.δ` sends the class of `x₃` to the class of
  `x₁`; the second also returns `x₂`. The first proof is 4 lines (`exact_iff_of_hasForget` on the
  `eval`-mapped sequence, then `hS.δ_apply`).
- **Where.** `Mathlib/Algebra/Homology/ConcreteCategory.lean`, after `ShortExact.δ_apply`. The file
  is the same at pin and master.
- **Retires here.** `CFT/ForMathlib/Algebra/Homology/ConcreteCategory.lean`, whose consumer is M8's
  staged ladder.
- **Related PRs.** None found (as of 2026-09-28).
- **Order.** The base of the δ chain, before M8. Reviewer: joelriou, who wrote the file. §C11 leaves
  the name `exists_δ_apply_of_g_eq` to review.
- **Tested.** Compiles in CFT (full build at `1271c7b` with a compile-probed review, cold build at
  `c9a8f0a`). No Mathlib-only compile or `#lint` on record.
- **Test for the PR.** Derive `groupHomology.exists_δ_apply` from it.
  `GroupHomology/LongExactSequence.lean` has the same wrapper shape.

### M5. Element-level cocycle API for `groupCohomology` in every degree (S, to do)

- **Change.** Open the staged PR with `d_comp_d_apply`, `d_iCocycles`, `cocyclesMk_add`,
  `cocyclesMk_iCocycles` (not simp), `π_cocyclesMk_d`, `π_cocyclesMk_eq_zero_of_eq_d`,
  `π_add_eq_zero_of_add_eq_d` and an eliminator. Mathlib's `groupCohomology_induction_on` needs
  `set_option backward.isDefEq.respectTransparency false`; the staged header says this one needs no
  flag (not measured).
  ```lean
  @[elab_as_elim] theorem groupCohomology_induction_on_cocyclesMk {C : groupCohomology A n → Prop}
      (x) (h : ∀ f (hf : inhomogeneousCochains.d A n f = 0), C (π A n (cocyclesMk f hf))) : C x
  ```
  Review picks `π_cocyclesMk_d` or an `_eq_zero` name, and one differential spelling. The two
  spellings in the staged file are not defeq for an open `n` (§C11 trap 1).
- **Where.** `Mathlib/RepresentationTheory/Homological/GroupCohomology/Basic.lean`, after
  `iCocycles_mk`, after `groupCohomology.π` (declared at root, so reopen the namespace) and after
  `groupCohomology_induction_on`.
- **Retires here.** `CFT/ForMathlib/RepresentationTheory/Homological/GroupCohomology/Basic.lean`,
  used by the 3×3 sign chase in `Foundations/LongExactSequence.lean`.
- **Related PRs.** None found (as of 2026-09-28). #44074 (jjdishere, mechanical `abbrev` →
  `@[reducible] def` in the same file) is a conflict risk only.
- **Order.** Independent of M4 and M8, so it can open first. A groupHomology twin would make it
  symmetric. Reviewer: 101damnations.
- **Tested.** Compiles in CFT (full builds at `7c8a0b8`, `d92ef5e` and `f96ec11`, cold build at
  `c9a8f0a`). No Mathlib-only test or lint on record.

### M6. `ShortComplex.transpose` for 3×3 diagrams (S, to do)

- **Change.** Open the staged PR. Mathlib has no API for `ShortComplex (ShortComplex C)`. This
  reflects a 3×3 diagram across its diagonal (`[HasZeroMorphisms C]`):
  ```lean
  abbrev transpose : ShortComplex (ShortComplex C)  -- Xₖ := mk S.f.τₖ S.g.τₖ _
  theorem transpose_transpose : S.transpose.transpose = S := rfl
  theorem map_π₁ : S.map π₁ = S.transpose.X₁ := rfl                        -- and π₂, π₃
  theorem ShortExact.row₁ (hS : S.transpose.ShortExact) : S.X₁.ShortExact := hS.map_of_exact π₁
  theorem ShortExact.col₁ (hS : S.ShortExact) : S.transpose.X₁.ShortExact := hS.map_of_exact π₁
  ```
  Rows and columns 2 and 3 likewise. Keep `abbrev` (or `@[reducible] def`), because a plain `def`
  loses `with_reducible rfl` between the components and the grid objects (§C11). If `map_π₁`
  clashes, use `map_π₁_eq_transpose_X₁`.
- **Where.** Preferably a new `Mathlib/Algebra/Homology/ShortComplex/Transpose.lean`, since several
  open PRs edit `ShortComplex/Basic.lean`. Otherwise `Basic.lean` after the `πₖ` functors, with the
  rows and columns in `ShortExact.lean`.
- **Retires here.** `CFT/ForMathlib/Algebra/Homology/ShortComplex/Basic.lean`, used by the 3×3 proof
  in `Foundations/LongExactSequence.lean`.
- **Related PRs.** None found (as of 2026-09-28). Conflict risks only: #43804 (JovanGerb) and
  #44011, #43705, #43538, #43224 (joelriou) edit `ShortComplex/Basic.lean`; #44074 (jjdishere) turns
  `abbrev`s into `@[reducible] def`.
- **Order.** Before M39; independent of M4, M5 and M8. If #44074 lands, write `@[reducible] def`.
- **Tested.** Compiles in CFT (full builds at `d92ef5e` and `f96ec11`, cold build at `c9a8f0a`);
  §C11 checked the `with_reducible rfl` alignment. No Mathlib-only test or lint on record.
- **Test for the PR.** `S.transpose.transpose = S := rfl`;
  `S.transpose.X₁.X₂ = S.X₂.X₁ := by with_reducible rfl`; `h.row₂` for `h : S.transpose.ShortExact`.

### M7. `Function.MulExact.piMap` and `comp_left` (S, to do)

- **Change.** Open the staged PR. Both lemmas are `@[to_additive]` (giving `Function.Exact.piMap`
  and `comp_left`), mirroring `Injective`/`Surjective`/`Bijective.{piMap, comp_left}`:
  ```lean
  theorem piMap {ι : Type*} {M N P : ι → Type*} [∀ i, One (P i)] {f : ∀ i, M i → N i}
      {g : ∀ i, N i → P i} (h : ∀ i, MulExact (f i) (g i)) : MulExact (Pi.map f) (Pi.map g)
  theorem comp_left {ι : Type*} [One P] (h : MulExact f g) :
      MulExact (f ∘ · : (ι → M) → ι → N) (g ∘ ·) := .piMap fun _ ↦ h
  ```
  Before opening, strip the CFT header, run `#lint`, rebase, and confirm that `Set.range_piMap`
  (used by the proof) is still imported after #43918.
- **Where.** `Mathlib/Algebra/Exact/Basic.lean`, in the first `namespace Function` / `MulExact`
  block (unbundled maps), for example after `comp_injective`. Reuse its `{M N P} {f g}`.
- **Retires here.** `CFT/ForMathlib/Algebra/Exact/Basic.lean`, used by
  `exists_comp_eq_of_comp_eq_zero` in `Foundations/LongExactSequence.lean`.
- **Related PRs.** None found (as of 2026-09-28). #39233 (wrenna-robson, open, awaiting-zulip)
  renames `Pi.map` to `Function.map` and keeps the `*.piMap` names for now; if it lands first,
  follow it.
- **Order.** Independent. Reviewer: tb65536, who made this file `to_additive` (#33719).
- **Tested.** Compiles in CFT (full build at `1271c7b`, cold build at `c9a8f0a`). No `#lint` on
  record.

### M8. The all-degree δ-representative ladder for `groupCohomology` (M, to do)

- **Change.** Open the staged PR, for `hX : X.ShortExact` with `X : ShortComplex (Rep k G)`. It adds
  `cochainsMap_id_f_apply`, `cochainsMap_id_comm_apply`, `d_eq_zero_of_comp_eq_d`,
  `iCocycles_cocyclesMkOfCompEqD` (not `@[simp]`), `exists_δ_apply`, `exists_δ_δ_apply` (two δs on
  one chosen lift) and
  ```lean
  theorem exists_δ_apply_of_comp_eq (hX) {z} (hz : inhomogeneousCochains.d X.X₃ n z = 0) {y}
      (hy : X.g.hom ∘ y = z) : ∃ x (hx : X.f.hom ∘ x = (inhomogeneousCochains X.X₂).d n (n+1) y),
        δ hX n (n+1) rfl (π X.X₃ n (cocyclesMk z hz)) = π X.X₁ (n+1) (cocyclesMkOfCompEqD hX hx)
  ```
  In the same PR: (a) define `cocyclesMkOfCompEqD` through `d_eq_zero_of_comp_eq_d`, which drops
  master's `backward.defeqAttrib.useBackward` flag on it; (b) restate `δ_apply`'s `hy` from
  `(cochainsMap (MonoidHom.id G) X.g).f i y = z` to `X.g.hom ∘ y = z`, matching its `hx`, and adapt
  `δ₀_apply` and `δ₁_apply` (a breaking change, so say so in the description); (c) replace the
  staged proof's `conv_lhs … rw!` with something reviewers will accept.
- **Where.** `Mathlib/RepresentationTheory/Homological/GroupCohomology/LongExactSequence.lean`,
  after `δ_apply`. The applied `cochainsMap` lemmas could go in `Functoriality.lean`, next to
  `cochainsMap_id_f_hom_eq_compLeft`.
- **Retires here.**
  `CFT/ForMathlib/RepresentationTheory/Homological/GroupCohomology/LongExactSequence.lean` and its
  `rw!`. Consumers: the 3×3 proof in `Foundations/LongExactSequence.lean`, whose wrappers
  `exists_δ_cochain_repr` and `d_comp_cochain` then become thin aliases of Mathlib lemmas.
- **Related PRs.** None found (as of 2026-09-28). The closed #43609 (Thmoas-Guan, with Edison)
  tagged `ChainComplex.of` and left `CochainComplex.of`, which bears on §C11 trap 1.
- **Order.** Needs M4. The staged file does not import M5's, so M5 and M8 can go in parallel.
  Reviewer: 101damnations (Amelia Livingston, author of the LES files); offering the groupHomology
  twin helps.
- **Tested.** Compiles in CFT (full builds at `1271c7b`, `d92ef5e` and `f96ec11`, cold build at
  `c9a8f0a`). (a) and (b) are untested.
- **Test for the PR.** `exists_δ_apply hX z hz` at the statement above, and `δ₁_apply` still
  following from `δ_apply` with `hy` in ∘-form.

## Continuous inflation (#41539, #41545)

### M13. Land #41539 and #41545, continuous inflation (M, review an open PR)

- **Change.** Help land rmhi's #41539 (functoriality, `map` → `resMap`; Edison is a co-author), then
  #41545 (inflation). Rebase both: #43408 changed the line #41539 rewrites in
  `ContCohomology/Functoriality.lean`, and #43918 removed two imports in the context of #41545's
  `Quotient.lean` hunk. Review points: (a) #41539 deletes `map`, `π_map`, `map_id`, `map_comp` and
  the `cocyclesMap` lemmas without deprecated aliases (riccardobrasca asked for deprecation), and
  changes `coind₁Equivcoind`'s signature and `resolutionMap`'s meaning, which cannot be aliased and
  belong in the description; (b) lowerCamel `ResMap_eq`, `ResMap_id_right` and `ResMap_id_left`; (c)
  in #41545, add
  `inflApp_eq_resMap : inflApp R N n π = resMap (QuotientTopGroup.mk N) (inflιapp N π) n` by
  `(ResMap_eq ..).symm`. The two `res` spellings are defeq but not syntactically equal, so (c) may
  need an ascription.
- **Retires here.** At the bump that lands them,
  `CFT/ForMathlib/RepresentationTheory/Homological/ContCohomology/Inflation.lean`, and
  `QuotientTopGroup.mk`/`coe_mk` in the staged `Quotient.lean` (its `map` waits for M15).
  `ProfiniteCohomology/Inflation.lean` then imports Mathlib, renames
  `ContinuousCohomology.map`/`map_id`/`map_comp` to `resMap`/…, and replaces
  `coeffInf`/`continuousInf` with `inflApp`/`inflNatTrans.app` through (c) (§C12).
- **Related PRs.** As of 2026-09-28 both are open, not drafts, and in merge conflict since
  2026-09-26. #41539 has JX-Mo's comments and riccardobrasca's reviews; #41545 has none.
- **Order.** Blocked on a `TopRep` decision; riccardobrasca asked on 2026-07-27 for one before
  moving on (`C(G, V)` is in the category only for locally compact `G`). JX-Mo opened the Zulip
  thread "Understanding ContCohomology and TopRep"; neither PR has moved since, apart from the
  conflict bot. Edison can push the rebase and aliases himself; coordinate with rmhi,
  riccardobrasca and JX-Mo. M14 and M15 attach here. A `TopRep` refactor could reshape both PRs
  and move the staged names.
- **Tested.** The verbatim staging compiles against the pin (isolated-clone full build at `1d0cd6c`
  with four compile-testing review lenses, cold build at `c9a8f0a`). The PRs and their rebases are
  untested.
- **Test for the PR.** With the aliases in, `ContinuousCohomology.map_comp` still elaborates and
  warns as deprecated.

### M14. `ContinuousCohomology.resMap_congr` (S, coordinate first)

- **Change.** The continuous twin of `groupCohomology.map_congr`, under #41539's names. Neither
  #41539 nor #41545 has it.
  ```lean
  lemma resMap_congr {φ ψ : H →ₜ* G} {f : res φ X ⟶ Y} {g : res ψ X ⟶ Y} (hφψ : φ = ψ)
      (hfg : f.hom.toContinuousLinearMap = g.hom.toContinuousLinearMap) (n : ℕ) :
      resMap φ f n = resMap ψ g n := by subst hφψ; congr; ext; simp [hfg]
  ```
- **Where.** `Mathlib/RepresentationTheory/Homological/ContCohomology/Functoriality.lean`, after
  #41539's `resMap_comp`.
- **Retires here.**
  `CFT/ForMathlib/RepresentationTheory/Homological/ContCohomology/Functoriality.lean` (staged as
  `map_congr`), used by the three `continuousInflationMap` laws in
  `ProfiniteCohomology/Inflation.lean`.
- **Related PRs.** None found besides M13's (as of 2026-09-28).
- **Order.** After M13. Do not open it against master's `map`, which #41539 renames. Preferred:
  Edison pushes it into #41539 after asking rmhi. Fallback: a follow-up after #41539 merges.
- **Tested.** Compiles in CFT against the pin (`1d0cd6c`, `c9a8f0a`). Not tested in a Mathlib-only
  file.
- **Test for the PR.**
  `resMap (φ.comp (ContinuousMonoidHom.id H)) f n = resMap φ f n := resMap_congr (by ext; rfl) rfl n`.

### M15. `QuotientTopGroup.map` (S, coordinate first)

- **Change.** A bundled continuous `QuotientGroup.map`, which Mathlib lacks:
  ```lean
  @[expose, to_additive QuotientTopAddGroup.map]
  def _root_.QuotientTopGroup.map (N : Subgroup G) [N.Normal] (M : Subgroup H) [M.Normal]
      (f : G →ₜ* H) (h : N ≤ M.comap f) : G ⧸ N →ₜ* H ⧸ M where
    toMonoidHom := QuotientGroup.map N M f h
    continuous_toFun := (isQuotientMap_mk N).continuous_iff.2 (continuous_mk.comp (map_continuous f))
  ```
  Plus `coe_map` (`@[to_additive (attr := simp)]`, by `rfl`). `@[expose]` is needed under the module
  system, as #41545 does for `mk`; CFT's copy lacks it.
- **Where.** `Mathlib/Topology/Algebra/Group/Quotient.lean`, after #41545's `QuotientTopGroup.mk`,
  using the `ContinuousMonoidHom` import that #41545 adds.
- **Retires here.** `QuotientTopGroup.map`/`coe_map` in
  `CFT/ForMathlib/Topology/Algebra/Group/Quotient.lean` (the rest goes with M13), used by
  `coeffInfl` and `continuousInflationMap`.
- **Related PRs.** None found (as of 2026-09-28). #41545 adds only `mk` and `coe_mk` to this file.
- **Order.** Offer it to rmhi for #41545, or follow up after it merges; opening earlier would
  conflict with #41545's hunk. Transitively waits on M13's `TopRep` decision.
- **Tested.** Compiles in CFT (`1d0cd6c`, `c9a8f0a`). §C12's `map_id` unification trap is fixed on
  the CFT side. No Mathlib lint on record.
- **Test for the PR.** `map N N (.id G) le_rfl = .id _`, and `map V U` composed with `map W V`
  equals `map W U`, both by `ext ⟨_⟩; rfl`.

## Small independent changes

### M19. `map_inclusion_eqToHom` and an `eqToHom`-on-carrier lemma for `Rep` (S, to do)

- **Change.** Two lemmas:
  ```lean
  theorem map_inclusion_eqToHom {K₁ K₂ : Subgroup G} (h : K₁ = K₂) (A : Rep k G) (n : ℕ) :
      map (Subgroup.inclusion h.le) (eqToHom (by subst h; rfl) :
        res (Subgroup.inclusion h.le) (res K₂.subtype A) ⟶ res K₁.subtype A) n =
        eqToHom (by subst h; rfl)
  @[simp] lemma Rep.res_eqToHom_hom_apply {f g : H →* G} {A : Rep k G}
      (h : res f A = res g A) (x : res f A) : (eqToHom h).hom x = x
  ```
  The first is `subst h` then `map_congr`; add a groupHomology twin. Derive the second from a
  general `Rep.eqToHom_hom_apply : (eqToHom h).hom x = cast _ x`, since Mathlib prefers the cast
  form to CFT's HEq form. Mathlib has no `eqToHom`-on-carrier lemma for `Rep`, `ModuleCat` or
  `ConcreteCategory`.
- **Where.** `Mathlib/RepresentationTheory/Homological/GroupCohomology/Functoriality.lean` after
  `map_congr`. The cast lemma in `Rep/Basic.lean`, the `res` one in `Rep/Res.lean`.
- **Retires here.** `map_inclusion_eqToHom`, `hom_eqToHom_apply`, `hom_eqToHom_res_apply` and
  `hom_eqToHom_incl_apply` in `ChangeOfGroup.lean`, and `eqToHom_hom_apply` in
  `CompleteResolutionRestrictedLift.lean`.
- **Related PRs.** None found (as of 2026-09-28). #43983 (JX-Mo, open) makes `res` an `abbrev` for
  `of (A.ρ.comp f)`, `resFunctor` a def, and un-simps `res_obj_ρ`; write the `Rep` lemmas against
  that shape.
- **Order.** The cohomology lemma is independent. The `Rep` lemmas follow #43983, or go into it
  through JX-Mo.
- **Tested.** §C9 records both as compiling against Mathlib alone. In CFT, folding `conj_mul`
  through `map_inclusion_eqToHom` and `map_congr` took it from 1,206,501 to 7,161 units (§C9,
  2026-08-30).

### M21. Delete the two universal-key `Rep` `IsTrivial` instances (S, to do)

- **Change.** Delete `Rep.instIsTrivialOfOfIsTrivial` (`IsTrivial (Rep.of ρ)` from `[ρ.IsTrivial]`)
  and the anonymous instance giving `((Rep.of ρ).ρ.comp f).IsTrivial` from `[(ρ.comp f).IsTrivial]`.
  `Rep.IsTrivial` and `Rep.of` are abbrevs, so each conclusion reduces reducibly to its own
  hypothesis. The key is effectively `Representation.IsTrivial _`, and every failed `IsTrivial`
  search tries them. Nothing should be lost, since `inferInstance` reaches `[ρ.IsTrivial]` by
  reducible unfolding. Needs a full Mathlib CI run and a `!radar` benchmark.
- **Where.** `Mathlib/RepresentationTheory/Rep/Basic.lean` (l.448-454 on master). They came in #7988
  and #22652 and were carried through Edison's #36127.
- **Retires here.** Nothing; the gain is performance. Without them §C9 measured `ChangeOfGroup.lean`
  at 136,974 → 119,778 units (−13 %, 2026-08-30), when those proofs still used `simp`. Since the
  rfl/dsimp rewrite the gain here is small.
- **Related PRs.** None found (as of 2026-09-28). Edison's #43227 (merged 2026-08-30) was the larger
  half. #44074 makes `Rep.IsTrivial` a `@[reducible] def`, which leaves the keys unchanged.
- **Order.** Independent. Low social cost, since the instances came through Edison's #36127.
- **Tested.** Untested on the Mathlib side.
- **Test for the PR.** `inferInstance` must still find `(Rep.of ρ).IsTrivial` from `[ρ.IsTrivial]`
  and `((Rep.of ρ).ρ.comp f).IsTrivial` from `[(ρ.comp f).IsTrivial]`.

### M22. Simp lemmas for `toInvariants` and `quotientToInvariants` (S, to do)

- **Change.** For `ρ : Representation k G V` and a normal `S : Subgroup G`:
  ```lean
  @[simp] lemma toInvariants_apply_coe (g : G) (x : invariants (ρ.comp S.subtype)) :
      ((toInvariants ρ S g x : invariants (ρ.comp S.subtype)) : V) = ρ g x := rfl
  @[simp] lemma quotientToInvariants_mk_apply_coe (g : G) (x : invariants (ρ.comp S.subtype)) :
      ((quotientToInvariants ρ S (g : G ⧸ S) x : invariants (ρ.comp S.subtype)) : V) = ρ g x := rfl
  @[simp] lemma quotientToInvariants_lift_apply (x : invariants (ρ.comp S.subtype)) :
      quotientToInvariants_lift ρ S x = (x : V) := rfl
  ```
  Add all three. The quotient lemma alone is not simpNF, because `ofQuotient_coe_apply` already
  dsimps its LHS. `toInvariants_apply_coe` is the dsimp-usable form, since `subrepresentation_apply`
  is only `@[backward_defeq]`. Do not propose `implicit_reducible` for `quotientToInvariants` (§C9).
- **Where.** `Mathlib/RepresentationTheory/Invariants.lean`, `section Subgroup`, after the three
  abbrevs.
- **Retires here.** Nothing in the tree. The lemmas would make `Rep`-level coefficient isos such as
  `infTransCoeffIso` closable by `dsimp only […]`.
- **Related PRs.** None found (as of 2026-09-28). #44074 turns these abbrevs into
  `@[reducible] def`, which keeps the lemmas `rfl`; a conflict risk only.
- **Order.** Independent. Re-derive the lemmas from §C9 against master; they are not staged.
- **Tested.** §C9 (2026-08-30) found the three simpNF-clean as a set. Plain `simp` on the
  `Rep`-level goal cost 37,760-47,940 units against ≈3,735 for `dsimp only …; rfl`.
- **Test for the PR.** The quotient lemma's statement closes `by dsimp` and `by simp`; run
  `#lint only simpNF` on the section.

## API and tag PRs

### M26. Tag `groupCohomology`, `cochainsFunctor` and `Rep.barResolution` (M, to do)

- **Change.** Tag `groupCohomology`, `groupCohomology.cochainsFunctor` and `Rep.barResolution`
  `@[implicit_reducible]` in `Mathlib/RepresentationTheory/Homological/`, and try
  `groupCohomology.functor` and the `groupHomology` twins in the same run. Justify the tags as M1
  does. Strip the `respectTransparency false` flags on a module copy (at pin `8de4fb7272`, 46 in
  `GroupCohomology/`, 7 in `Resolution.lean`, 4 in `TateCohomology/Basic.lean`), leave each tag out
  once, and run `!bench`. Open the PR only if Mathlib flags go.
- **Retires here.** The `groupCohomology`, `cochainsFunctor` and `Rep.barResolution` tags in
  `section δSquares` of `Shapiro.lean` (its other tags go with M25), and the `Rep.barResolution in`
  tag on `map_subtype_eq_glue` in `ShapiroGlue.lean`. It may also retire, untested, the `rw!` in
  the ForMathlib lemma `d_eq_zero_of_comp_eq_d`.
- **Related PRs.** None tags these (as of 2026-09-28); Edison's #41057 (merged) is the precedent.
  JX-Mo's #43983 (open) retags `resFunctor` and changes the `(resFunctor f).map` spelling, so
  rebase after it or agree the order with him. Joël Riou's draft #32840 conflicts in `Basic.lean`
  and `Resolution.lean`; tell him.
- **Order.** Before M27, so that its lemmas and Mathlib's flagged `map_comp`, `map_id_comp`,
  `resNatTrans` and `infNatTrans` can drop flags. The bench matters (#43609's cost is in M29).
- **Tested.** Untested in Mathlib. In CFT each of these local tags is necessary by leave-one-out and
  none leaks out of its file (§C21).
- **Test for the PR.** Delete the flags above `groupCohomology.functor`, `resNatTrans`,
  `infNatTrans`, `map_comp` and `map_id_comp` in `Functoriality.lean`.

### M27. Change-of-group API for group cohomology (M, to do)

- **Change.** Two PRs in `GroupCohomology/Functoriality.lean` and `LongExactSequence.lean`. PR 1:
  `@[reassoc] map_comp_map_id : map f φ n ≫ map (MonoidHom.id G) ψ n = map f (φ ≫ ψ) n` (by
  `(homologyMap_comp _ _ n).symm`) and `map_id_comp_map : map (MonoidHom.id H) φ n ≫ map g ψ n =
  map g ((resFunctor g).map φ ≫ ψ) n`, which avoid the `f.comp (MonoidHom.id _)` of `map_comp`.
  Also `δ_naturality_map (f : G' →* G) hX hY (φ : (resFunctor f).mapShortComplex.obj X ⟶ Y) i j
  hij : δ hX i j hij ≫ map f φ.τ₁ j = map f φ.τ₃ i ≫ δ hY i j hij`, from
  `HomologySequence.δ_naturality` on the legs `cochainsMap f φ.τᵢ`; `δ_naturality` stays. PR 2:
  `@[simps] mapNatTrans f θ n : F₁ ⋙ functor k Γ₁ n ⟶ F₂ ⋙ functor k Γ₂ n` for
  `θ : F₁ ⋙ resFunctor f ⟶ F₂`, with `app X := map f (θ.app X) n` by `rfl`, plus `mapNatTrans_eq`
  (the whiskered composite through `resNatTrans`) and `mapNatTrans_comm`. That `rfl` answers the
  expected "why is the whiskered composite not enough". Add group-homology twins for parity.
- **Retires here.** `map_comp_id`, `map_id_comp'` and `groupCohomologyChangeNatTrans` (+ `_eq`,
  `_comm`) in `InflationRestrictionGroupChange.lean`; `map_comm_δ` in `ChangeCompat.lean`, with its
  two default-level `change`s (upstream it as the unbundled corollary if reviewers want it).
- **Related PRs.** None adds these (as of 2026-09-28). JX-Mo's #43983 (open) changes the `res` /
  `resFunctor` spelling used here; rebase over it and ask him. rmhi's #41539 and #41545 (open)
  give the names to match (`resMap`, `resNatTrans`).
- **Order.** M2 first (independent), then PR 1, then PR 2. After M26, whose tags may let these
  lemmas and Mathlib's `map_comp` go flag-free.
- **Tested.** Untested in Mathlib. `map_comp_id` and `map_id_comp'` compile flag-free in CFT
  (§C14).
- **Test for the PR.** `δ_naturality_map` at `f := S.subtype`, `φ := 𝟙 _` and
  `hY := (Rep.shortExact_res S.subtype).2 hX` gives restriction commuting with δ.

### M28. Pointwise kernel and cokernel functors of a natural transformation (M, to do)

- **Change.** In `Mathlib/CategoryTheory/Limits/FunctorCategory/Shapes/Kernels.lean`, for
  `α : F ⟶ G` between functors `C ⥤ D`, add `@[implicit_reducible, simps] NatTrans.ker α : C ⥤ D`
  with `obj X := kernel (α.app X)` and `map f := kernel.map … (α.naturality f).symm`, and dually
  `NatTrans.coker`. Base change along `R : C₁ ⥤ C₂` with a square `w : α ≫ t = s ≫
  R.whiskerLeft β` gives `NatTrans.kerMap α β R s t w : NatTrans.ker α ⟶ R ⋙ NatTrans.ker β` with
  `@[reassoc (attr := simp)] kerMap_app_ι`, and dually `cokerMap`. For a cokernel-preserving `P`,
  add `NatTrans.cokerCompIso P α` from `NatTrans.coker α ⋙ P` to
  `NatTrans.coker (Functor.whiskerRight α P)`, and, next to `PreservesCokernel.π_iso_hom`,
  `epi_map_cokernel_π : Epi (P.map (cokernel.π f))`. CFT's `cokerFunctorChange` is
  `cokerCompIso` followed by `cokerMap`.
- **Retires here.** `kerFunctor`, `kerFunctorChange` and `kerFunctorChange_app_ι` in
  `InflationRestrictionGroupChange.lean`; `cokerFunctor`, `epi_map_cokernel_π`,
  `cokerFunctorChangeApp`, `cokerFunctorChange` (with a `change`) and the two `map_cokernelπ_*`
  lemmas in `DimensionShiftFunctor.lean`.
- **Related PRs.** As of 2026-09-28, erdOne's open #37659 adds a different
  `ShortComplex.kerFunctor` and `cokerFunctor`, and `AlgebraicGeometry.Scheme.kerFunctor` exists,
  hence the `NatTrans.*` names; tell erdOne. Homing it in `Limits/Shapes/Kernels.lean` instead
  would collide with jjdishere's #44074 (open, WIP) and #44129 (draft) and dagurtomas's #43939
  (open).
- **Order.** Independent. Expect Joël Riou to ask why this does not go through `Limits.ker` on
  `Arrow D`. Mathlib has no functor `C ⥤ Arrow D` built from a natural transformation. Answer with
  a `with_implicit rfl` object test and the base-change API, and test whether a reducible
  arrow-lift would also reach `kernel (α.app X)` at implicit transparency.
- **Tested.** Untested in Mathlib. CFT's versions pass the §C14–§C15 cold build.
- **Test for the PR.** `(NatTrans.ker α).obj X = kernel (α.app X) := by with_implicit rfl`;
  `kerMap_app_ι` for multiplication by `r` on `𝟭 (ModuleCat R)`; the epi lemma for `tensorLeft M`.

### M29. Tag `ConnectData.cochainComplex` and `ConnectData.X` `implicit_reducible` (S, to do)

- **Change.** In `Mathlib/Algebra/Homology/Embedding/Connect.lean`, `@[implicit_reducible] def X`
  and `@[implicit_reducible, simps] def cochainComplex`, the only non-reducible layers of
  `tateComplex`; test `d` too. Upstream only if Mathlib's own flags go away. The follow-up (M,
  worth more) closes the file's TODO on degrees 0 and -1, via `sc' (-1) 0 1` and `sc' (-2) (-1) 0`:
  ```lean
  def homologyIsoZero :
      h.cochainComplex.homology 0 ≅ (ShortComplex.mk h.d₀ (L.d 0 1) h.d₀_comp).homology
  def homologyIsoNegOne :
      h.cochainComplex.homology (-1) ≅ (ShortComplex.mk (K.d 1 0) h.d₀ h.comp_d₀).homology
  ```
- **Retires here.** The local tag in `FiniteRepZeroModelTate.lean` (§C20). Possibly (untested) the
  flagged `tateSC0_f/g`, `tateSC1_f/g` in `Tate.lean`, whose `LowDegreeCore` the follow-up shrinks.
- **Related PRs.** None open (as of 2026-09-28). #43609 (Thmoas-Guan, co-authored by Edison)
  turned `ChainComplex.of` into an `implicit_reducible` def (+4.8 % `AlternatingFaceMapComplex`,
  +6.5 % `MooreComplex`). Joël asked for `CochainComplex.of` too; the author replied that this
  broke ContCohomology and that Edison suggested postponing. The PR was closed unmerged on
  2026-09-26, right after a merge-conflict label, with no stated reason.
- **Order.** S only once the module-copy test shows it frees flags; the test and bench are M. Read
  #43609's thread and talk to Joël Riou, the author of `Connect.lean`, first. The follow-up is
  needed by M30 and M18 (b).
- **Tested.** Untested; §C20 records only that the local tag compiles.
- **Test for the PR.** Strip the flags of module copies of `Connect.lean` and
  `TateCohomology/Basic.lean` (11 and 4 on 2026-09-28), leave-one-out, `!bench`. Probe `X` at
  `Int.negSucc 0`, since `-1` may fail to reduce at implicit transparency for unrelated reasons.

### M30. Coinvariants seam: a `Rep` norm map `A_G ⟶ A^G`, no tags (M, to do)

- **Change.** Leave `Representation.Coinvariants.mk`, `lift` and `Rep.coinvariantsMk` untagged.
  Mathlib is sealing this file and adding API lemmas (JX-Mo closed #44071, "make `Coinvariants` an
  abbrev", the day he opened it), and §C9 left `quotientToInvariants` untagged too. Add instead,
  next to `Rep.tateNorm` in `TateCohomology/Basic.lean`, `Rep.normCoinvariantsToInvariants A :
  (coinvariantsFunctor k G).obj A ⟶ (invariantsFunctor k G).obj A` (via `Coinvariants.lift`, or as
  a natural transformation), a `@[simp]` lemma sending the class of `a` to `A.ρ.norm a`,
  naturality, and `Rep.tateNorm` as its composite with `chainsIso₀`, `coinvariantsMk` and
  `cochainsIso₀`. Then `Ĥ⁰` and `Ĥ⁻¹` as its cokernel and kernel, on top of M29's follow-up.
  State all of it with Mathlib's functor objects; CFT's map targets `ModuleCat.of k A.ρ.invariants`.
- **Retires here.** In `Tate.lean`, the flag and `change` on `tateCoker0Iso_pi`, through the rebuild
  under Order. The API moves `normCoinvariantsToInvariants`, its `_coinvariantsMk` lemma and its
  `_naturality` (which has a `change`) upstream.
- **Related PRs.** As of 2026-09-28, Joël Riou's #43759 (open, maintainer-merge) makes `Rep.norm` a
  one-field structure and rewrites `Rep.tateNorm`; write the API against that spelling, after it
  lands. JX-Mo's #41808 (draft) and #44141 (open), and plp127's #43899 (open), also edit
  `Coinvariants.lean`.
- **Order.** First, with no Mathlib PR, rebuild CFT's `tateCoker0Iso` from
  `groupHomology.opcyclesIso₀`. Its `pOpcycles_comp_opcyclesIso_hom` has exactly
  `tateCoker0Iso_pi`'s shape, and the rebuild avoids the hand-made
  `rangeMkQ_quotEquiv := by ext x; rfl` where the seam sits. If the flag then goes, this seam needs
  nothing from Mathlib. The API goes with or after M29's follow-up and is a prerequisite
  for M18 (b). Coordinate with JX-Mo.
- **Tested.** Untested. §C20's seam probe recorded nothing specific to `tateCoker0Iso_pi`.

### M34. Tate cohomology and the norm over `[Finite G]` (M, coordinate first)

- **Change.** Bind `[Finite G]` and move the `Fintype` into the definition of `Representation.norm`,
  as `∑ᶠ g : G, ρ g` or as `letI := Fintype.ofFinite G; ∑ g : G, ρ g`, with new `norm_eq_sum` and
  `norm_apply` under `[Fintype G]`. Then `[Finite G]` for `Rep.norm`, `Rep.norm_apply`,
  `Rep.norm_comm`, `Rep.normNatTrans` and the Tate file's `variable` line. `Rep.tateNorm_eq` is
  reproved through `norm_eq_sum`, and the `FiniteCyclic` files keep `[Fintype G]` where they need
  `Fintype.card`. With `finsum` every unfold goes through `norm_eq_sum`; with `letI`,
  `rw [Representation.norm]` still works but exposes `Fintype.ofFinite`. Precedent: tb65536's #25997
  and #19109.
- **Where.** `section Norm` of `Mathlib/RepresentationTheory/Basic.lean`, `Rep/Basic.lean`,
  `Homological/TateCohomology/Basic.lean` and the three `FiniteCyclic` files. Nothing outside
  `RepresentationTheory` uses the norm or `tateCohomology`.
- **Retires here.** The `attribute [local instance 10000] Fintype.ofFinite` lines in `Annihilation`,
  `TateChangeOfGroup`, `TateCorGroupIso` and `TateCorNaturality`, which bridge to Mathlib's
  `[Fintype G]` Tate API. Those in `Shapiro` and `Deflation` serve CFT's own sums and instances, and
  stay. This debt predates PR #19. Port cost: about 29 sites (at 61fb401) unfold
  `Representation.norm` into a `Finset` sum and would move to `norm_eq_sum`.
- **Related PRs.** None found that changes the binder (as of 2026-09-28). #43759 (joelriou,
  maintainer-merge) rewrites the same `Rep.norm` and `Rep.tateNorm` lines and the `FiniteCyclic`
  files, so build on it. Textual overlaps: #41829 (felixpernegger), JX-Mo's `FiniteCyclic` PRs
  (#44141, #44265, #41808), #43899 (plp127).
- **Order.** After #43759. Coordinate with Yaël Dillies (co-author of Edison's #38553), JX-Mo, and
  felixpernegger on the merge order with #41829. M18 states its new lemmas with Mathlib's
  `[Fintype G]` and leaves the binder to this entry.
- **Tested.** Untested.
- **Test for the PR.** `tateCohomology A n` elaborates for `[Finite G]` (it fails today). With
  `[DecidablePred (· ∈ H)]` in scope, `tateCohomology (A : Rep R H) n` is the same term with and
  without `classical`.

### M35. Report the `Monoid ↥H` instance-path split from #40156 (M, coordinate first)

- **Change.** Stage 1 is a Zulip thread or GitHub issue with a Mathlib-only repro that never
  mentions this repo (§6B.8). Since #40156 (`be629e7a12`, 2026-09-02), `Monoid ↥S` for
  `S : Subgroup G` takes the default-priority `SubmonoidClass.toMonoid`, while `[Group H]` lemmas
  at `↥S` keep `Subgroup.toGroup S`. A `Rep k ↥S` statement that mixes the two makes the kernel
  reconcile two `fast_instance%` literals. Also report that the three "Prefer subclasses of
  `Monoid`" comments outlived the priority, and that `SubgroupClass.toGroup`/`toCommGroup` kept
  `priority := 75`. Stage 2, if maintainers agree, restores `(priority := 75)` on the
  `@[to_additive]` `SubmonoidClass.toMulOneClass`, `toMonoid` and `toCommMonoid`, or adds a
  higher-priority `Subgroup` route defeq to `(Subgroup.toGroup H).toMonoid`. Either needs
  `!bench` and says up front that it partly undoes a deliberate mitigation.
- **Retires here.** The statement floors of `isoExt_inv_naturality`,
  `groupCohomologyIsoExt_inv_naturality` and `groupCohomologyIsoExt_inv_extδ` in `Shapiro.lean`
  (12.7k, 31.2k and 30.5k kernel kHB; §C21, 2026-09-27), the detour in `map_subtype_eq_glue`, and
  the `roadmap.json` open item on these floors, without a CFT-wide priority.
- **Related PRs.** As of 2026-09-28, #40156 (JovanGerb, merged) is titled "reduce priority of
  `DivisionSemiring.toSemiring`". His merge comment calls it a net speedup although it slows some
  files, so a revert must beat it on `!bench`, and the report is the realistic deliverable.
  kbuzzard noted mixed effects, and JovanGerb said other instance orders are worth investigating.
  pechersky's #40785 (open, WIP) rewrites the bodies of these instances.
- **Order.** Independent. Ask JovanGerb before proposing a revert, and agree the order with
  pechersky. In CFT, restating or a CFT-wide priority stays Edison's call, and any priority change
  gets an up-front warning.
- **Tested.** CFT only (§C21). Shapiro's 30 → 58 s bisects to `be629e7a12`, reproduced by a second
  agent. `attribute [instance 75]` on the six `(Add)SubmonoidClass` instances CFT-wide removed
  99.7 % of that growth in a test; a full CFT build with it is untested. Restored only locally, it
  did not help (Part II §16). The MWE and a Mathlib `!bench` are untested.
- **Test for the PR.** `#synth Monoid S` (a `#guard_msgs` test once fixed), and the `[Kernel]` node
  of `groupCohomology.δ_naturality` at `Rep k S`, read with `trace.profiler.useHeartbeats` with and
  without `attribute [local instance 75]` on the three instances. Confirm it reproduces first.

## `Rep` duality and augmentation API

### M16. `Rep.leftRegular_ext` (S, to do)

- **Change.** In `Rep/Basic.lean` next to `leftRegularHom_hom_single`, a plain lemma at
  `[Ring k] [Monoid G]`, shaped like Mathlib's untagged `Rep.free_ext`:
  ```lean
  lemma leftRegular_ext {A : Rep k G} {f g : leftRegular k G ⟶ A}
      (h : f.hom (.single 1 1) = g.hom (.single 1 1)) : f = g
  ```
  Do not tag it `@[ext]`. `leftRegular` is an abbrev, so the tag would compete with `Rep.hom_ext`
  on every `ofMulAction k G G` hom. Prove it by injectivity of `leftRegularHomEquiv`, whose
  `toFun` evaluates at `single 1 1`.
- **Retires here.** `leftRegular_hom_ext` in `DimensionShift.lean`.
- **Related PRs.** None found (as of 2026-09-28). jjdishere's #44074 (open, WIP) and JX-Mo's
  #43649 (open) edit `Rep/Basic.lean`, textually only.
- **Order.** Independent, and a good first PR for this section.
- **Tested.** Untested in Mathlib. CFT compiles it at `[Ring k] [Monoid G]` (§C16).
- **Test for the PR.** `leftRegularHom A (f.hom (.single 1 1)) = f`, through `Rep.leftRegular_ext`.

### M20. `dualTensorHom` over a commutative ring, and its `Rep` iso (S, to do)

- **Change.** (a) In `Intertwining.lean`, generalise `Representation.Equiv.dualTensorHom` from
  `[Field k] [FiniteDimensional k V] [FiniteDimensional k W]` to `[CommRing k]
  [Module.Projective k V] [Module.Finite k V]` with `W` arbitrary. `dualTensorHomEquiv` and
  `Representation.dualTensorHom_comm` already allow it. (b) In section `MonoidalClosed` of
  `Rep/Basic.lean`, add `Rep.dualTensorIsoLinHom N M : (Rep.ihom N).obj (trivial k G k) ⊗ M ≅
  (Rep.ihom N).obj M` for finite projective `N`, modelled on `FDRep.dualTensorIsoLinHom`, with
  `_hom_hom_toLinearMap : … = dualTensorHom k N M := rfl`. Decide the object spelling (`ρ.dual` in
  Mathlib, `linHom N.ρ (trivial)` in CFT); a bridging `rfl` or iso may be part of the PR.
- **Retires here.** `ihomTrivialTensorFiniteFree_iso` and its `_hom_hom_toLinearMap` in
  `DimensionShift.lean`. The twin `tensorIhomTrivialFiniteFree_iso` becomes a one-liner.
- **Related PRs.** None open (as of 2026-09-28). The groundwork is merged: alreadydone's #40297
  and YaelDillies's #41479.
- **Order.** Independent. For (a), check that `FDRep` users still elaborate. (b) is nicer after
  M11, since the object spelling then unifies at implicit transparency.
- **Tested.** Untested in Mathlib. CFT's version compiles at `[CommRing k]
  [Module.Projective k N.V] [Module.Finite k N.V]` (§C16).
- **Test for the PR.** `dualTensorHom ρ σ` for `ρ : Representation k G (Fin 2 → k)` over a
  `CommRing k` that is not a field.

### M31. `Hom(-, V)` is exact for `k`-injective `V` and on `k`-split sequences (M, to do)

- **Change.** In section `MonoidalClosed` of `Rep/Basic.lean`, or a new `Rep/InternalHom.lean`:
  ```lean
  lemma Rep.shortExact_internalHom_flip_of_injective {S : ShortComplex (Rep k G)}
      (hS : S.ShortExact) (V : Rep k G) [Module.Injective k V] :
      (S.op.map (MonoidalClosed.internalHom.flip.obj V)).ShortExact
  ```
  and `_of_retraction` for `r : S.X₂ →ₗ[k] S.X₁` with `r ∘ₗ S.f.hom.toLinearMap = .id`, plus the
  section variant. Supporting pieces: `ModuleCat` instances saying that `internalHom.flip.obj Q`
  preserves epimorphisms and finite colimits for `[Injective Q]` and finite limits for all `Q`,
  and the iso "Hom into `V` commutes with `forget₂`" that the proof transports along.
- **Retires here.** `ihom_op_map_shortExact_of_injective`, the three `moduleCat_internalHomFlip_*`
  instances and `preShortComplex_shortExact_of_retraction` / `_of_section` in `DimensionShift.lean`;
  `ihomShortComplex_shortExact` and `_of_injective` in `IhomShortExact.lean`; and
  `ihomInto_forget₂_natIso` in `StandardResolution.lean` if it goes up with them.
- **Related PRs.** None found (as of 2026-09-28).
- **Order.** After M10 and M11, which unify `(ihom X).obj V` and `(Rep.ihom X).obj V`; the
  statements read better with `MonoidalClosed.pre` once M12 is in. First merge CFT's duplicate
  pair `ihomShortComplex_shortExact_of_injective` / `ihom_op_map_shortExact_of_injective` (§C16).
- **Tested.** Untested in Mathlib. CFT compiles these at `{k : Type u} {G : Type v}` (§C16).
- **Test for the PR.** Over `ℤ` with `V = ℚ/ℤ` (`CharacterModule` is injective), apply `Hom(-, V)`
  to `0 → ℤ → ℤ → ℤ/n → 0` as trivial `G`-modules.

### M32. Self-dualities and the `k`-linear dual functor (M, to do)

- **Change.** In section `MonoidalClosed` of `Rep/Basic.lean`, or a new `Rep/Dual.lean`.
  (1) `Rep.dualFunctor k G : (Rep k G)ᵒᵖ ⥤ Rep k G := MonoidalClosed.internalHom.flip.obj
  (trivial k G k)`, `@[implicit_reducible]`, with `rfl` lemmas `_obj` and `_map` (the map is
  `(MonoidalClosed.pre f.unop).app _`) and `PreservesZeroMorphisms`. (2) `Rep.ofMulActionDualIso S :
  ofMulAction k G S ≅ (ihom (ofMulAction k G S)).obj (trivial k G k)` for finite `S` with
  decidable equality. The regular case `dualLeftRegularIso` is `S = G`; upstream one and derive
  the other. (3) `Rep.dualUnitIso : (Rep.ihom (trivial k G k)).obj (trivial k G k) ≅
  trivial k G k`, evaluation at 1. If CFT's `leftRegularDualEquiv` is
  `(MonoidAlgebra.basis G k).toDualEquiv`, use `Module.Basis.toDualEquiv` and add no new equiv.
- **Retires here.** `leftRegularDualEquiv`, `dualLeftRegularIso` and `dualUnitIso` with their apply
  lemmas in `DimensionShift.lean`; `Rep.kLinearDualFunctor` (tag, `_obj`, `_map`, zero-morphisms
  instance) and `Rep.ofMulActionDualIso` in `DualStandardComplex.lean`. The compatibilities dual
  ε = N_G and dual N_G = ε (`dual_augmentationHom_eq_normElementHom` and its partner) follow once
  M33 lands.
- **Related PRs.** None found (as of 2026-09-28).
- **Order.** After M10, M11 and M12. `dualLeftRegularIso` and `ofMulActionDualIso` spell one fact
  twice in CFT; consolidate them before extracting. The dual functor needs its tag for the same
  spelling reasons as `Rep.ihom`.
- **Tested.** Untested in Mathlib. CFT compiles these at `{k : Type u} {G : Type v}` (§C16).

### M33. Augmentation ideal `I_G` and norm quotient `J_G` as `Rep`s (L, to do)

- **Change.** In a new `Rep/Augmentation.lean`: `Rep.augmentation k G : leftRegular k G ⟶
  trivial k G k` at `[Ring k] [Monoid G]`, defined via or proved compatible with
  `Rep.standardComplex.ε`, and `Rep.augmentationIdeal k G := kernel (augmentation k G)`;
  `Rep.normHom k G : trivial k G k ⟶ leftRegular k G` at `[Group G] [Finite G]`, and
  `Rep.normQuotient k G := cokernel (normHom k G)`. Both objects are `@[implicit_reducible]`. Add
  bases `augmentationIdealBasis` (images `[g] - [1]` for `g ≠ 1`) and `normQuotientBasis` (images
  `π[g]`) with `Module.Free` and `Module.Finite` instances, and the short exact sequences
  `augmentation_shortExact` (`0 → I_G → k[G] → k → 0`) and `norm_shortExact`
  (`0 → k → k[G] → J_G → 0`). Two PRs, `I_G` then `J_G`.
- **Retires here.** In `DimensionShift.lean`: `augmentationHom`, `augmentationIdeal`,
  `normElementHom` and `normQuotient` with their tags and simp lemmas; `restrictNeOne` /
  `extendNeOne`; the `augmentationIdealIncl` / `Equiv` / `Basis` and `normQuotient` basis blocks
  with their instances; `augmentation_shortExact` and `norm_shortExact`.
- **Related PRs.** None for the group-ring `Rep` (as of 2026-09-28). AntoineChambert-Loir's
  `Ideal.IsAugmentation` (#37744, merged; #37745 open) is ring-theoretic. An `Ideal.IsAugmentation`
  instance for `ker ε ⊆ k[G]` could be a bonus.
- **Order.** The largest piece. The duality compatibilities also need M16 and M32. Keep both tags,
  since §C16 found that dropping either one breaks both dual characterising lemmas. The
  `normQuotientBasis_apply` simp problem (`Rep.hV1` against `MonoidAlgebra`'s `AddCommMonoid`) may
  surface upstream; check it against sgouezel's #40421 (merged).
- **Tested.** Untested in Mathlib. CFT compiles these over any `[Ring k]`, with `I_G` free for any
  monoid `G` and `J_G` for finite `G` (§C16).
- **Test for the PR.** `Module.finrank k (Rep.augmentationIdeal k (Multiplicative (ZMod 3))) = 2`
  over a field, and `augmentation_shortExact` over `ℤ`.

## The #32840 cluster

### M23. Review #32840 from the downstream side (M, review an open PR)

- **Change.** Joël Riou's draft #32840 retires the old `Ext` API. It moves
  `ChainComplex.linearYonedaObj` to a new `Mathlib/Algebra/Homology/LinearYonedaObj.lean` with
  `implicit_reducible`, tags `linearYoneda`/`linearCoyoneda`, adds
  `extIsoHomologyLinearYonedaObj` and deprecates `isoExt`. Review it without naming this repo:
  - (a) Support the tags. The move drops the pin's `respectTransparency.types false` flag and its
    adaptation note on generated signatures, so ask for a check of `linearYonedaObj_X`/`_d`, and
    suggest `d_hom_apply` (M24). After M1, the new file may drop its flags on
    `linearYonedaObjXIso_hom_apply` and `linearYonedaObjIso`.
  - (b) The new iso has no naturality in `Y` and no δ-compatibility. Offer M36 and M38 as
    follow-ups in the new spellings (#44190's `linearExtFunctorObj`, `Ext.comp`, `extClass`).
  - (c) Mathlib has no coefficient functor for `linearYonedaObj` (M25).
  - (d) `Rep.barResolution.extIso` is deleted and `Rep.standardResolution.extIso` changes type.
    Ask for a deprecation or a "Deletions:" line.
  - (e) The `isoExt` deprecation names `extLinearEquivCohomologyClass`; suggest
    `extIsoHomologyLinearYonedaObj`, which has `isoExt`'s codomain.
- **Retires here.** The local tags on `linearYonedaObj` and `linearYoneda` in `ShapiroGlue.lean`'s
  attribute line, which `isoExt_inv_naturality_linear` also relies on (§C21). The bump that
  brings #32840 is a port of the old-API uses in `ShapiroGlue`, `Shapiro` and
  `CorestrictionResolutionMap` (`roadmap.json`, "Watch Mathlib #32840").
- **Related PRs.** As of 2026-09-28, #32840 is labelled WIP, blocked-by-other-PR and
  merge-conflict, and sits on #44190 and #44124 (joelriou, open, not drafts). #40520
  (Julian-Kuelshammer) and #41829 (felixpernegger), both open, touch the same files.
- **Order.** Umbrella for M24, M25, M36 and M38. #32840 is not review-ready (placeholder module
  docstring), so comment on #44190 now and hold #32840 comments, or raise them on Zulip. Agree
  with Joël who writes the follow-ups first. Re-measure the §C21 kernel cost after the port.
- **Tested.** Untested; #32840 has not been built against CFT.

### M24. `ChainComplex.linearYonedaObj_d_hom_apply` (S, coordinate first)

- **Change.** Add the applied simp lemma, or generate it with `simps! X d_hom_apply` as #32840
  does for `HomComplex`. Its right-hand side must be exactly `X.d j i ≫ f`, with no
  `Linear.leftComp`.
  ```lean
  @[simp] lemma ChainComplex.linearYonedaObj_d_hom_apply {α : Type*}
      [AddRightCancelSemigroup α] [One α] (X : ChainComplex C α) (A : Type*) [Ring A]
      [Linear A C] (Y : C) (i j : α) (f : X.X i ⟶ Y) :
      ((X.linearYonedaObj A Y).d i j).hom f = X.d j i ≫ f := rfl
  ```
- **Where.** Next to `ChainComplex.linearYonedaObj` in `Mathlib/CategoryTheory/Abelian/Ext.lean`;
  #32840 moves it to `Mathlib/Algebra/Homology/LinearYonedaObj.lean`.
- **Retires here.** The `erw [Linear.leftComp_apply]` in `corHomNormComplex`
  (`CorestrictionTransfer.lean`) and `standardCochainInvariantsIso` (`StandardResolution.lean`).
  With M25, the `simp [Linear.leftComp_apply _, …]` no_index trick in `linYonedaMap`.
- **Related PRs.** As of 2026-09-28, #32840 (joelriou, draft) has no `d_hom_apply`. No other PR.
- **Order.** Cheapest as a review suggestion on #32840 (M23 (a)); on master it would conflict
  with #32840's move. Under lean4#13557 (M43) a hand-written `:= rfl` also needs the tags that
  #32840 adds.
- **Tested.** Untested. §C22 traced the `StandardResolution` `erw`s to the instance path that
  `linearYonedaObj_d` produces, which `Linear.leftComp_apply` does not match.

### M25. A coefficient functor for `ChainComplex.linearYonedaObj` (M, coordinate first)

- **Change.** Build the map from Mathlib's own functor data, so it matches `linearYonedaObj` by
  `rfl`. Tag it `implicit_reducible` too; the name is a proposal.
  ```lean
  @[simps obj] def ChainComplex.linearYonedaObjFunctor {α : Type*} [AddRightCancelSemigroup α]
      [One α] (X : ChainComplex C α) (A : Type*) [Ring A] [Linear A C] :
      C ⥤ CochainComplex (ModuleCat A) α where
    obj Y := X.linearYonedaObj A Y
    map f := (HomologicalComplex.unopFunctor _ _).map ((NatTrans.mapHomologicalComplex
      (NatTrans.rightOp ((linearYoneda A C).map f)) _).app X).op
  ```
  Add `@[simp] linearYonedaObjFunctor_map_f` (`ModuleCat.ofHom (Linear.rightComp A (X.X i) f)`)
  with its `_hom_apply` form, an `Additive` instance (`Linear A` over a `CommRing` needs #40520),
  and `linearYonedaObjFunctor_map_shortExact` for `[∀ i, Projective (X.X i)]`, degreewise via
  `HomologicalComplex.shortExact_of_degreewise_shortExact`. Raise with Joël a bifunctor that is
  also functorial in the complex (it would cover CFT's `linYonedaObjMapIso` and
  `linYonedaPrecomp`).
- **Where.** Next to `ChainComplex.linearYonedaObj`, in #32840's new file if possible.
- **Retires here.** `linYonedaMap` (38 occurrences at 61fb401). `shResLinYonedaFunctor`,
  `resLinYonedaFunctor`, their `Additive` instances and `_map_shortExact` lemmas in
  `ShapiroGlue.lean`, each with a `respectTransparency` flag, and the local tags on the two
  functors in `Shapiro.lean` and `ShapiroGlue.lean`.
- **Related PRs.** As of 2026-09-28, none adds it. #32840 (joelriou, draft) adds only objectwise
  isos; #40520 (Julian-Kuelshammer, open) has the `Linear` instances.
- **Order.** M36, M37 and M38 need it. Ask Joël whether he wants it among his follow-ups; added
  to `Abelian/Ext.lean` now, #32840 would have to move it.
- **Tested.** Untested upstream. §C23 built `linYonedaMap` this way in CFT; it passes
  `with_implicit` with two tags, and all its uses compiled.

### M36. Coefficient naturality of `extIsoHomologyLinearYonedaObj` (M, coordinate first)

- **Change.** State it in #32840's API, with `[CommRing R]` for `linearExtFunctorObj`, plus the
  `inv` form and an elementwise `_hom_apply` form over `[Ring R]`. Names to be agreed with Joël.
  ```lean
  lemma ProjectiveResolution.extIsoHomologyLinearYonedaObj_hom_naturality {X : C}
      (P : ProjectiveResolution X) {Y Y' : C} (f : Y ⟶ Y') (n : ℕ) :
      (P.extIsoHomologyLinearYonedaObj Y n).hom ≫
          HomologicalComplex.homologyMap ((P.complex.linearYonedaObjFunctor R).map f) n =
        (Abelian.linearExtFunctorObj R X n).map f ≫ (P.extIsoHomologyLinearYonedaObj Y' n).hom
  ```
  The route needs no tags. Compute the iso on `P.extMk g m hm hg`, then use master's
  `ProjectiveResolution.extMk_comp_mk₀` and `extMk_surjective`. Do not propose tags on `Ext` or
  `ComplexShape.up`/`down`/`up'`/`down'`. An `isoExt` version before #32840 would meet pushback.
- **Where.** `Mathlib/Algebra/Homology/LinearYonedaObj.lean`, after #32840 and #44190.
- **Retires here.** `section IsoExtNaturalityLinear` in `ShapiroGlue.lean`, with its local tags on
  `Ext`, `HomologicalComplex.homologyFunctor` and `ComplexShape.up`/`down`/`up'`/`down'`, needed
  only because CFT unfolds the old `Ext`; then `isoExt_inv_naturality_general` with its
  default-level `hL := rfl`, `projRes_isoExt_inv_naturality` and
  `barResolution_extIso_hom_naturality`.
- **Related PRs.** As of 2026-09-28, #44190 (joelriou, open) adds `linearExtFunctorObj`. #44011
  (joelriou, open, labelled WIP, blocked-by-other-PR, merge-conflict) tags
  `HomologicalComplex.homologyFunctor` and retires that tag alone.
- **Order.** Needs #32840 (with #44190 and #44124) and M25. #32840's "more API for the new Ext is
  necessary" may cover this, so offer it to Joël as a follow-up or a review suggestion.
- **Tested.** Untested upstream. In CFT, each of those tags is needed by leave-one-out (§C21).
- **Test for the PR.** The elementwise form at `n = 0` and on `x := P.extMk g _ rfl hg`.

### M37. `groupCohomologyIso` naturality in coefficient and resolution (M, coordinate first)

- **Change.** Upstream only `Ext`-free statements, since #32840 deletes or deprecates every
  `Ext`-typed object the CFT lemmas mention. The bar-resolution collapse is M3.
  - Coefficient. The natural iso `cochainsFunctor k G ≅ (barComplex k G).linearYonedaObjFunctor k`
    (or `inhomogeneousCochainsIso_hom_naturality`), then:
    ```lean
    lemma groupCohomologyIso_hom_naturality (P : ProjectiveResolution (Rep.trivial k G k))
        {A B : Rep k G} (f : A ⟶ B) (n : ℕ) :
        (groupCohomologyIso A n P).hom ≫
            homologyMap ((P.complex.linearYonedaObjFunctor k).map f) n =
          map (MonoidHom.id G) f n ≫ (groupCohomologyIso B n P).hom
    ```
    Its `Ext` form, `groupCohomology.functor k G n ≅ (linearExtFunctor n).obj (op (Rep.trivial k
    G k))`, starts `Basic.lean`'s TODO on derived functors; offer it to Joël, or do it after
    #32840.
  - Resolution. For `φ : P.complex ⟶ Q.complex` with `φ.f 0 ≫ Q.π.f 0 = P.π.f 0`, the two
    `extIsoHomologyLinearYonedaObj` comparisons differ by `homologyMap` of precomposition with
    `φ`. `groupCohomologyIso_inv_eq_barResolution` and `_hom_eq_barResolution` follow.
  - Leave out the `_eq_trans` lemmas, which exist only for the old bodies' kernel cost (Part II
    §17); re-measure after #32840.
- **Where.** `Mathlib/RepresentationTheory/Homological/GroupCohomology/Basic.lean`, next to
  `groupCohomologyIso`; the resolution statement goes in #32840's `LinearYonedaObj.lean`.
- **Retires here.** Most of `ShapiroGlue.lean`'s naturality layer: the flagged
  `cochainsMap_comp_inhomogeneousCochainsIso_hom` (with a `change` and `rfl`),
  `groupCohomologyIsoExt_inv_naturality'`, `groupCohomologyIso_inv_naturality_general` and
  `map_eq_groupCohomologyIso`, plus `cochainsToBarLinYonedaNatTrans` and
  `groupCohomologyIso_inv_eq_barResolution`; `groupCohomologyIso_hom_eq_barResolution`
  (`CorestrictionResolutionMap.lean`); and `isoExt_comparison_eq_homologyMap`
  (`ExtResolutionComparison.lean`).
- **Related PRs.** As of 2026-09-28, #32840 (joelriou, draft, WIP) rewrites both defs and adds no
  naturality; #44190 (joelriou, open) adds `linearExtFunctor`. No other open PR adds these;
  joelriou's #43705, #43538 and #43224 and Julian-Kuelshammer's #40520 are adjacent.
- **Order.** Coordinate with Joël before opening any of it. Needs M25. Do M26 first or together,
  since its tags change these proofs.
- **Tested.** Untested. §C21's kernel data is CFT-side, on the old bodies.
- **Test for the PR.** Naturality at `P := Rep.standardResolution k G`, away from the bar case.

### M38. δ-compatibility of the `Ext` comparison and `groupCohomologyIsoExt` (L, coordinate first)

- **Change.** The comparison sends the Hom-complex connecting map to `x ↦ x.comp hS.extClass`.
  `R` is a `CommRing`; add an elementwise form. Names to be agreed with Joël.
  ```lean
  lemma ProjectiveResolution.extIsoHomologyLinearYonedaObj_hom_comp_δ
      (P : ProjectiveResolution X) {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
      (P.extIsoHomologyLinearYonedaObj S.X₃ n).hom ≫
          (P.complex.linearYonedaObjFunctor_map_shortExact R hS).δ n (n + 1) (by simp) =
        ModuleCat.ofHom (Ext.postcompOfLinear hS.extClass R X rfl) ≫
          (P.extIsoHomologyLinearYonedaObj S.X₁ (n + 1)).hom
  ```
  Corollary `groupCohomologyIsoExt_hom_comp_extClass` carries `groupCohomology.δ` to
  `Ext.postcompOfLinear hS.extClass`; it also needs M37's coefficient naturality. Both may hold
  only up to a sign such as `(n + 1).negOnePow`. Work the sign out from #43705's
  `extMk_comp_extClass'` and #32840's `((n * (n + 1)) / 2).negOnePow` twist in
  `linearYonedaObjXIso`.
- **Where.** #32840's `LinearYonedaObj.lean`; the corollary in
  `GroupCohomology/LongExactSequence.lean` or `Basic.lean`.
- **Retires here.** For general groups, `extδ` and `isoExt_inv_extδ` (`ShapiroGlue.lean`) and
  `groupCohomologyIso_inv_extδ` and `groupCohomologyIsoExt_inv_extδ` (`Shapiro.lean`). If the
  lemma carries a sign, CFT's δ-squares (such as `sh_comm_δ`)
  must absorb it, or CFT keeps `extδ`.
- **Related PRs.** As of 2026-09-28, #43705 (joelriou, open, labelled WIP, blocked-by-other-PR)
  has the chain-level formula; #43224 and #43538 (joelriou, open) are its injective siblings.
- **Order.** Needs #32840, #43705 and M25's short-exactness lemma. Joël is building this δ API,
  so propose it as his follow-up or ask first. Settle the sign before anything else.
- **Tested.** Untested upstream; CFT has only kernel measurements (§C21).
- **Test for the PR.** Over `ModuleCat ℤ`, `S = 0 → ℤ →(·2) ℤ → ZMod 2 → 0` and `X = ZMod 2` with
  its two-term free resolution; compare both sides at `n = 0` on an element to fix the sign.

## Proved here, wanted upstream (the sorry campaign, 2026-10-01)

Four general results the fills of §C24 proved from Mathlib ingredients; none exists at Mathlib `8de4fb72`.

### M45. Continuous sections of surjective morphisms of profinite groups (M, to do)

- **Change.** `exists_continuous_section_of_surjective_profinite`: a continuous surjective homomorphism
  of profinite groups has a continuous section (Serre, *Cohomologie galoisienne* I.1.2). Proof: Zorn on
  closed saturated transversals (`zorn_ge_nonempty₀`,
  `IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed`).
- **Where.** A new `Mathlib/Topology/Algebra/Group/Profinite.lean`. **Retires here.** The proof body of
  `CFT/ClassFormations/ProfiniteSurjectionSection.lean` (168 lines).

### M46. Normalized continuous sections for finite-kernel surjections of profinite groups (S, to do)

- **Change.** `nonempty_continuousNormalizedSection_of_finite_kernel`: a continuous surjection of
  profinite groups with finite kernel has a continuous section `s` with `s 1 = 1`, from a closed
  transversal and `Continuous.homeoOfEquivCompactToT2` (Part II §22). **Where.** With M45.
- **Retires here.** The section proof in `CFT/Foundations/ExtensionClassification.lean` (87 lines).

### M47. Characters separate closed subgroups of compact abelian groups (L, to do)

- **Change.** `exists_character_separating_closed_subgroup`: for a compact Hausdorff abelian group `H`,
  a closed `K : AddSubgroup H` and `x ∉ K`, a `χ : ContinuousMonoidHom (Multiplicative H) Circle`
  trivial on `K` with `χ x ≠ 1` — abelian Peter–Weyl from the compact self-adjoint spectral theorem,
  Arzelà–Ascoli and strong continuity of translation on `L²(Haar)`; the abstract step (a compact
  self-adjoint operator commuting with a strongly continuous unitary representation yields a character)
  is a lemma of its own. **Where.** A new `Mathlib/Analysis/Fourier/CharacterSeparation.lean`.
  **Retires here.** `CFT/ClassFormations/PontryaginSeparation.lean` (468 lines).

### M48. A compact abelian group of bounded exponent has trivial identity component (M, to do)

- **Change.** `connectedComponent_zero_eq_of_compact_boundedExponent` (equivalently: a connected compact
  abelian group is divisible), by the correlation-operator argument of Part II §22 — no Pontryagin
  duality. **Where.** With M47. **Retires here.** `CFT/ProfiniteCohomology/CompactBoundedExponent.lean`
  (488 lines).

## Lower priority and parked

### M39. 3×3 δ-anticommutativity for abelian categories, as a draft (L, coordinate first)

- **Change.** A draft PR for discussion (Part I §1.7), with M6's `transpose` and
  `ShortComplex.ShortExact.δ`, for `S : ShortComplex (ShortComplex (HomologicalComplex C c))` and
  `[Abelian C]`:
  ```lean
  (hcols : S.ShortExact) (hrows : S.transpose.ShortExact) (hij : c.Rel i j) (hjk : c.Rel j k) :
      hrows.row₃.δ i j hij ≫ hcols.col₁.δ j k hjk = -(hcols.col₃.δ i j hij ≫ hrows.row₁.δ j k hjk)
  ```
  It belongs beside the classical nine lemma. The element-level `Rep` proof does not transfer; an
  abelian proof would go through `SnakeInput` and `HomologySequenceLemmas`, or the mapping-cone
  route.
- **Where.** A new file under `Mathlib/Algebra/Homology/`, such as `ShortComplex/NineLemma.lean`.
- **Retires here.** `les_δ_δ_anticomm` and its transpose form would follow by mapping through
  `cochainsFunctor`. That retires `les_δ_δ_anticomm_aux`, the staircase lemmas, and most of the
  reason for M5 and M8 in CFT.
- **Related PRs.** None found (as of 2026-09-28). #43538 (joelriou) is adjacent.
- **Order.** Low priority, after M6. Ask joelriou on Zulip (homological algebra) before writing
  code.
- **Tested.** Untested.
- **Test for the PR.** For `C = ModuleCat R` and `c = ComplexShape.up ℕ`, recover the `Rep`
  corollary from the 3×3 diagram that `cochainsFunctor` produces.

### M40. Tag `HomologicalComplex.single` `implicit_reducible`, if that frees flags (M, to do)

- **Change.** Test first. In a copy of `Mathlib/Algebra/Homology/Single.lean`, tag
  `HomologicalComplex.single` `@[implicit_reducible]` (as #42648 did for
  `HomologicalComplex.eval`), strip its `set_option` lines, and build; check `SingleHomology.lean`
  and `Embedding/Connect.lean` too. Open the one-line tag PR only with the removals it enables.
- **Where.** `Single.lean` has 13 `set_option` lines on master `0c51c7e4c5`, the later ones on
  the `single₀` API (`fromSingle₀Equiv`, `toSingle₀Equiv`).
- **Retires here.** The local tag on `contractible_of_homotopyEquiv`
  (`ChainComplexConnectHomotopy.lean`).
- **Related PRs.** As of 2026-09-28, none tags it. #25848 (joelriou, draft) adds
  `toSingleEquiv`/`fromSingleEquiv` to the file; #44144 (Brian-Nugent, open) leaves `single` out.
- **Order.** Low priority, independent, and not from PR #19. Coordinate with joelriou.
- **Tested.** In §C5 (2026-08-18), removing the local tag broke both seam cases.
  Re-run that leave-one-out on the current pin first.
- **Test for the PR.** Whether the flags go. `((single V c j).obj A).X j = A` is no test, since
  the object is an `if` over an arbitrary `DecidableEq ι` and so not definitional even with the
  tag (Mathlib uses `singleObjXSelf`).

### M41. Survey Mathlib's backward-only `simps` lemmas to rank tag PRs (M, to do)

- **Change.** Tooling for choosing tag PRs; it is not a PR itself. A metaprogram over
  `import Mathlib` only keeps the theorems with `backward_defeq` and no `defeq`, maps each
  `simps`/`reassoc` lemma to its source def, counts per def and file, and cross-references
  `useBackward` flags via `trace.Meta.Tactic.simp.backwardDefEq` (lean4#13640). For each def it
  says whether `implicit_reducible` or `instance_reducible` fits. Rank defs by lemmas times flags
  freed, then open tag PRs one file at a time, as #44272 does. Sanity check:
  `HomologicalComplex.unopFunctor_obj` should be backward-only on master and drop out on #44272's
  branch.
- **Retires here.** Nothing directly (Part I §1.7). Part II §8 counted about 7,700 backward-only
  lemmas in CFT's import closure on 2026-09-27, 5,200 of them Mathlib's.
- **Related PRs.** As of 2026-09-28, kim-em's #37528, #40112 and #32989 closed stale. #36709
  closed over duplication and because master grew `instance_reducible`, hence the per-def tag
  choice. The active taggers include #44144 (Brian-Nugent) and #44011 (joelriou).
- **Order.** Low priority; after M1, the template PR, which will show how reviewers take this kind
  of change. Useful input for the `set_option`-removal workshop that #44272 was prepared for.
  First ask kim-em on Zulip whether a warning like #37528's is wanted. The next tag PRs are
  already listed (M11, M26, M29, M40); avoid overlapping the active taggers. The result depends
  on lean4#13557 (M43).
- **Tested.** Untested; how the §8 counts were produced is not recorded.

### M42. Tags on the standard-complex internals (L, parked)

- **Change.** No tag PR for `classifyingSpaceUniversalCover`, `Action.ofMulAction`,
  `LinearMap.ofClass` or `Representation.trivial`.
  - Mathlib intends a refactor. `Resolution.lean`'s TODO asks to remove `Action` from `Rep` and
    unify `Rep.standardComplex` with continuous cohomology. That takes
    `classifyingSpaceUniversalCover` and `Action.ofMulAction` off the path, and the file's two
    `unif_hint`s with them. It is L and starts on Zulip; Edison led the `Rep` refactor (#36127,
    #36341).
  - `LinearMap.ofClass` is the `@[coe]` of every `SemilinearMapClass`, renamed by grunweg in
    #43368 and #43376 (merged, about three weeks before 2026-09-28). A tag changes unfolding for
    every coerced linear map.
  - `Representation.trivial` is `1` and used everywhere.
- **Retires here.** Nothing until the refactor. At 61fb401 the §C20 sites keep their debt:
  `tateComplexStandardXIso_comm_seam`, `barCmp`, `fPos`,
  `completeStandardComplex.coaugmentation_mono`, `hCoaug`, and `hcomm` in
  `CompleteStandardHomIntertwiner.lean` (`roadmap.json`, "Default-level steps that wait on
  Mathlib tags").
- **Related PRs.** As of 2026-09-28, no open PR tags or refactors these.
- **Order.** Watch for an `Action`-removal refactor of `Rep.standardComplex`; then, and after any
  bump, re-probe the sites with `dashboard/tools/seamprobe.lean`. If Edison leads it, coordinate
  with JX-Mo (#43983, #41808, #43948, #44249, #44263, #44265). For data first, tag
  `classifyingSpaceUniversalCover` and `Rep.standardComplex` in a module copy of `Resolution.lean`,
  strip its flags, and leave-one-out.
- **Tested.** Only negative local tests (§C20). A local `LinearMap.ofClass` tag is not enough in
  `hCoaug`, and a local `Representation.trivial` tag fixes `hcomm`'s statement but not its
  `by simp`.
- **Test for the PR.** For the refactor, drop the `standardComplex` `unif_hint` and still prove
  `((Rep.standardComplex k G).X n).V = k[Fin (n + 1) → G]` by `with_implicit rfl`.

## Lean core, not Mathlib

### M43. Watch lean4#13557, strict `@[defeq]` with no auto-tag on `:= rfl` (S, Lean core)

- **Change.** Nothing to open; watch lean4#13557. Under it, a hand-written `:= rfl` gets only
  `@[backward_defeq]`, an explicit `@[defeq]` is checked at instance transparency, and
  `backward.inferDefEqOnRfl` (off by default) re-infers `@[defeq]` when the strict check passes.
  - Future-proof M1. The tagged defs' `simps` lemmas use the strict `inferDefEqAttr` path, which
    #13557 leaves alone. Check M9's round-trip lemmas `by with_implicit rfl` and give them an
    explicit `@[defeq]`.
  - Optionally, Edison comments on #13557 with a Mathlib-only example (no CFT). Downstream projects
    that cannot tag an upstream def lose every `:= rfl` twin that holds only at default
    transparency, so the migration note should point to upstream tags, and
    `backward.inferDefEqOnRfl` should stay. The core illustration below works today. Under
    #13557 it fails without `useBackward`, and an explicit `@[defeq]` on `f_eq` is rejected
    because `f` is semireducible.
    ```lean
    def f (n : Nat) : Nat := n + 0
    theorem f_eq (n : Nat) : f n = n := rfl
    example (n : Nat) : f n = n := by dsimp only [f_eq]
    ```
- **Where.** Lean's `src/Lean/DefEqAttrib.lean`. Lean master still validates leniently
  (`withDefault isDefEq <||> withTransparency .all isDefEq`), re-read 2026-09-28.
- **Retires here.** Nothing; it is a risk to track. `HomologicalComplex.unop_op`/`op_unop`
  (`ShapiroGlue.lean`) have no uses at 61fb401. §C23's `unopFunctor_obj'` twin would need
  `useBackward` (a new flag, Part I §6) or the upstream tags. A twin declared after local tags may
  pass the strict check (untested).
- **Related PRs.** As of 2026-09-28, lean4#13557 (Joachim Breitner) is open and idle since
  2026-05-06, with no successor. kim-em's Mathlib #40112, #32989 and #37528 are closed.
- **Order.** Land M1 first; upstream tags (also M29's §C20 tag; M42's are parked) make CFT
  independent of #13557. #13557 needs a rebase, and a dry run needs a fresh toolchain. Never
  mention CFT.
- **Tested.** Untested against #13557.

### M44. Report the kernel defeq-cache slowdown attributed to lean4#14806 (M, Lean core)

- **Change.** An optional lean4 issue, filed only if a Mathlib-free reproducer shows a large
  factor. #14806 is a soundness fix, so the issue asks for an order-independent speed-up.
  1. Compare a probe's `[Kernel]` heartbeats at Mathlib `85e3a25e00^` (last rc1) and
     `85e3a25e00` (#43012, rc2). Both are master commits with caches.
  2. Isolate #14806 from the range's other kernel commits (#14807, #14808, #14849, #14788,
     #14582), on `lean-pr-testing-14806` or an rc2 build with #14806 reverted.
  3. Minimise to core Lean if possible.
  4. Ask for the change below. It is inferred from the source; no doc states it.
     `lazy_delta_reduction_step` runs its same-head args-first check only for regular hints, so
     projection functions (`Prefunctor.obj`, `Quiver.Hom`, `CategoryStruct.comp`) never reach the
     exact-pair cache on their arguments. Extending the check to them keeps `is_def_eq` a
     function of its arguments.
- **Where.** lean4 `src/kernel/type_checker.cpp`, unchanged on Lean master. Cross-link the
  meta-issue lean4#14977 (a transitive defeq algorithm).
- **Retires here.** Nothing; 05e951c (§C21) already rewrote the proofs. A fix might speed up the
  modules §C21 left alone (`DimensionShift`, `StandardResolution`, `CorestrictionResolution`,
  `Deflation`); unmeasured.
- **Related PRs.** As of 2026-09-28, nothing reports a #14806 slowdown. lean4#14927 (Kha, draft)
  is the kind of order-independent kernel fix the team takes. Mathlib #43236 is the only Mathlib
  PR tying a slowdown to rc2.
- **Order.** Lowest priority, with low confidence and no direct gain. Do step 2 before filing.
  Frame it as performance feedback on a soundness fix (Leo de Moura, Kha, nomeata), and measure
  that the extension does not slow Mathlib elsewhere. Never mention CFT.
- **Tested.** In §C21, `ShapiroGlue` went 11 to 42 s at bump `9f225bd` with byte-identical
  sources, bisected to `85e3a25e00` and reproduced independently. #14806 is blamed by
  elimination, with no revert build; Mathlib #42599 added 2–9 % more kernel time. No core-only MWE
  exists.

## Dropped by the review

- **`Rep.coind` universe pins.** Nothing to open. Mathlib's `Rep.coind` and `resCoindHomEquiv`
  universes are intrinsic, and Mathlib pins them itself (`resCoindHomEquiv.{u}` in
  `GroupCohomology/Shapiro.lean`). JX-Mo's open Coinduced stack (#43948, #44249, #44265, as of
  2026-09-28) keeps `Rep.{max w t}`. CFT's `.{u,u,u,u}` pins are cheap and already in place. A
  lean4 issue about caching under postponed level constraints has no Lean-only repro, and the
  likely answer is "pin the universes".
- **`CharacterModule` ℤ-module diamond** (`instModule ℤ` against `AddCommGroup.toIntModule`). No
  Mathlib change is proposed. A precomposition `zsmul` on `CharacterModule` would not reach CFT's
  main sites, whose carriers are bundled `ModuleCat ℤ` and `Rep ℤ`. It would break the current
  definitional agreement with `A →+ AddCircle 1`, and the instance-diamond linter draft #38781
  would not flag it.
