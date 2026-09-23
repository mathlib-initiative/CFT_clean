# CFT_clean — technical debt: playbook, ledger, and log

**Status: living document.** This file records *how we work and what we have learned*. It does
**not** track current state — [`dashboard/SUMMARY.md`](dashboard/SUMMARY.md) is the single live
tracker, and it is generated.

| part | what it is | how it changes |
|---|---|---|
| **I. Playbook** | how we handle technical debt here | *curated* — sharpen rules in place, don't append |
| **II. Field notes** | Lean/Mathlib techniques that cost us something to learn | grouped by topic; add where it fits |
| **III. Log** | what we actually did — every campaign, every failure | *append-only*, newest last |

Last updated: **2026-08-31** (Lean `v4.34.0-rc2`, Mathlib master `bb682550`, after PR #10, the
routine bump of Part III §B2, the post-bump re-sweep of §C7, the `map_congr` de-duplication of §C8, and the `infTransCoeffIso`
profile of §C9).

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
2. **Make debt visible before paying it.** An amorphous "improve things" effort stalls; a priced,
   dependency-ordered queue does not. That is what the dashboard is for.
3. **Everything tracked here exists to be removed.** It is scaffolding from the port and the bump,
   not fixes. The exceptions are documented as exceptions (measured heartbeat budgets, the two
   deliberate `sorry`s).
4. **Fix bottom-up by dependency level.** `set_option` does not propagate through `import`, but
   the *pathology* originates in upstream definitions and downstream files re-suffer it. Fixing
   the root — restructure the def, add a reducibility seam or a `@[simp]` coefficient lemma — is
   what makes downstream flags droppable. Level 0 = imports no debt-carrying file.
5. **Blast radius breaks ties** within a level. High blast first: those removals cascade.
6. **Bundle removals by root cause, not by file.** One PR that installs a seam lemma and drops the
   15 flags it unblocks tells a reviewable story; 15 scattered one-flag PRs do not.
7. **Prefer deletion by upstreaming.** Mathlib PR #41144 was the single most effective cleanup in
   this repo's history: 808 lines of `Inflation.lean` became a ~250-line adapter, and the
   maintenance burden moved upstream. Debt that leaves the repo can never come back.
8. **Extract a `have` into a lemma when it does not mention the local structure.** A `have`
   inside a proof is invisible to the rest of the repo and cannot be searched, reused, or
   generalized. Hoisting it forces two useful questions — *does Mathlib already have this?* and
   *what is its natural generality?* — and the answers often improve the statement: four
   ℕ-indexed degree-`0` `have`s about resolutions became one lemma valid in **any complex shape
   and any degree**, once the search showed why (Part II §13, Part III §C5).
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
13. **Judge a removal under the build's options and by its exported signatures — never by exit
    code alone.** Two blind spots each produced a green per-file check and a broken tree (Part III
    §F10): `lake env lean` does **not** apply the lakefile's `[leanOptions]`, so a file elaborated
    that way runs at a different synth depth with the Mathlib linter set *off*; and a declaration
    can compile without its flag while its *statement* elaborates differently, which only a
    downstream file notices. The sweep tool (Part II §14) passes the options explicitly and hashes
    every declaration's `pp.all` type before and after; a removal that changes a hash is rejected
    even though the file compiles.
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
15. **Learn a reference's setup, not its proofs.** When pointed at another formalisation
    (CupProduct's anticommutativity file, §C11; rmhi/ctsToDiscrete's inflation, §C12), take the
    object construction and the statement shape and rebuild the proofs to this repo's standard.
    Its proofs carry its debt (both references needed `respectTransparency` flags); its setup
    carries the insight (build the finite layer from the topological module itself, with the
    subspace topology, and the ~40 lines of `letI`/`haveI` re-topologising disappear).
16. **A budget flag on a *definition* is a spelling problem, not a hard proof.** `maxHeartbeats`
    on `finiteLayerSystemCont` (a `Functor` structure instance) meant the object was built from
    the wrong side; the rewrite removed it, and the two ways of reintroducing it were both
    spellings — a postponed `OpenNormalSubgroup → Subgroup` coercion and an unpinned carrier
    universe (Part II §8). Before raising a budget on a `def`, print the profiler tree and look
    for `?m` where a coercion or a universe should be.

## 2. The campaign loop

A cleanup round runs the same way every time:

1. **Census first, and distrust it.** Strip comments before counting users; a naive `grep` finds
   phantom users (`cochainComplex` looked like it had ~25 — it had **0**; every hit was
   `.cochainComplex`, an unrelated Mathlib field) and misses real ones (two file-level flags were
   invisible because docstring prose contained `/-`).
2. **Pick the target by level, then blast radius** (Part I §4–5), or by cheapness when scouting.
3. **Let the compiler decide, not a heuristic.** The scoping conversion worked because each step
   was: remove, rebuild that module, re-add only where the compiler objects, iterate to
   convergence. A heuristic guess about which declarations "probably need" a flag would have been
   both wrong and unfalsifiable.
4. **Validate the tool on one case before running it on 84.** See Part III §F2: 25 of 36 "hard
   cases" in the scoping conversion were a bug in my insertion walker, not hard mathematics.
5. **Verify cold** (Part I §4), then update the ledger, regenerate the dashboard, and log the
   round in Part III.

## 3. Safety rules for bulk edits

Earned the hard way (Part III §F1 — a transform that commented out ~7,300 lines).

1. **Never write a text transform whose output feeds its own input condition.** Iterate over a
   frozen copy of the input; evaluate every condition against the original text.
2. **Snapshot before any bulk rewrite of uncommitted work** (`tar czf`, or commit to a branch).
   Git is only a safety net for work that is already in it.
3. **For a handful of known sites, edit them individually.** A global sweep to fix 3 lines is a
   bad trade — the sweep, not the sites, is where the risk is. This rule has now been broken twice,
   both times on a "tidy-up" that looked purely cosmetic (Part III §F1, §F9). Cosmetic is a
   property of the *intent*, never of the transform.
4. **Know which constructs are idempotent before collapsing them.** `simp`/`dsimp`/`unfold` lists
   are sets; `rw`/`erw` lists are sequences where repetition is meaningful.
5. **Validate a bulk repair against one known-good example and require an exact match** before
   letting it touch anything else.
6. **Verify by census, not by green build.** A build can pass while code has silently vanished;
   compare per-file declaration counts against a known-good baseline.
7. **Prefer a mechanical pass + compiler adjudication over agent-per-file edits.** One careful
   scripted rename that the compiler checks is more reliable than N independent editors.

## 4. Verification discipline

- **Only cold builds count.** `rm -rf .lake/build && lake build CFT`. Incremental builds re-emit
  diagnostics *only* for recompiled modules and under-report — this once produced "6 warnings"
  when the truth was 1159.
- **Read the log, not the exit code.** `lake build … ; echo "EXIT=$?"` makes the *shell* exit 0
  regardless. A wrapper reported success while the log said `EXIT=1`. Grep the log for `^error`
  and the final `Build completed successfully` line.
- **Error count is not a progress measure.** During the bump it went 127 → … → 6 → 247 while
  progress was strictly monotonic: each cleared module exposes dependents that had never been
  type-checked. **Count modules permanently cleared** instead.
- **Test removals one at a time**, rebuilding just that module, so a failure attributes cleanly.
- **Re-verify after doc-only edits too** if any code changed since the last cold build.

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

## 6. Reporting long-running work

- Long jobs need a **liveness signal that actually fires**. An armed schedule is not a working
  one: a 3-minute cron in one session never delivered a single tick because it only fires when the
  session is idle. A `Monitor` loop that pushes ticks proved reliable. Verify the mechanism
  delivers once, early — don't assume.
- Report the *terminal states you would act on*, not just the happy path. A watcher that greps
  only for the success marker is silent through a crash.
- State the real signal (module counts, diff size, process liveness), not "still working".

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
   alias already reached the Mathlib module transitively.
7. **Delete companion `_def` lemmas too.** A `rfl` lemma restating Mathlib's own definitional
   unfolding is the same duplication in another costume.
8. **Keep what is not an alias.** Partial applications that fix project-specific arguments are
   definitions, not renames — the fixed argument *is* the meaning. The tracker's "look-alikes"
   table names the ones already vetted.

# Part II — Field notes

## 8. Defeq & transparency

- **`show` beats `rw` when the pattern prints identically to the target.** Invisible instance-path
  differences block syntactic matching; `show`/`exact`/`Eq.trans`/`congrArg` work up to defeq.
  Install a spelling you control, then rewrite against your own term. `Eq.trans ?_ (Finset.sum_congr …)`
  gets under a `∑` binder where `rw` is eta-sensitive.
- **The strict-opt-in trap.** `set_option backward.isDefEq.respectTransparency true in` on a
  declaration *shadows* a file-level `false` for exactly that declaration. It caused the last 9
  bump errors and then survived as a dead line for a day. If a decl fails a `rw` whose pattern
  prints identically while the file has the flag, grep for `respectTransparency true`.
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

## 9. `set_option … in` placement — four parser traps

Each of these bit us at least once, three of them during automated insertion:

1. It goes **above** the docstring. Between docstring and declaration is a hard parse error
   (`unexpected token 'set_option'`).
2. Docstrings here often *end* on a `-- blueprint.tex … -/` line. A walker that checks for a
   leading `--` before checking for a trailing `-/` steps **into** the docstring, and the flag
   becomes inert prose. Check `-/` first.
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
  only then a scoped transparency flag.
- **Failure mode**: on deeply nested reshape objects `erw`'s `whnf` can **diverge** (measured:
  >250s at 4M heartbeats in the `ShapiroResidual` CRUX2 assembly). The structural alternative used
  there was a proof-internal `set_option backward.isDefEq.respectTransparency false in rw […]`,
  under which `kabstract` identifies the junctions directly and plain `rw` fires cheaply.

**Counted per rewrite (2026-08-31).** `erw [l1, l2]` is two defeq bridges, and they are not
equally guilty: the tracker counts each lemma as its own item, and
`dashboard/tools/sweep_erw.py` *proves* which ones need erw — for each call it greedily tries
each lemma as plain `rw` (rendering order-preserving splits like `erw [l1]; rw [l2] at h`,
wrapped under the 100-char linter budget so style noise cannot veto a verdict), accepts only
when the whole file recompiles under the build's options with an identical warning multiset,
and re-verifies accepted splits per file in combination. Verdicts for sites inside defs are
gated (`needs-downstream-check`): there the rewrite produces a *term*, and demoting it can
change that term up to defeq. `run` never touches the tree (scratch copies only); `apply`
rewrites verified sites and refuses a dirty tree. First full run: §C10.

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

## 12. Warning hygiene

The post-bump cleanup took **791 → 2** warnings. Recipes that generalize:

| kind | fix |
|---|---|
| `haveI`/`letI` on a Prop goal | `have`/`let` — but `Adjunction.rightAdjoint_preservesLimits` / `leftAdjoint_preservesColimits` need `haveI` or explicit `.{u, u}` universes |
| deprecated names | bulk-rename, then **let the build find statement flips** — `Equiv.apply_eq_iff_eq_symm_apply` → `Equiv.eq_symm_apply` flips orientation; one site needed `rw [← …]` |
| unused simp args | drop them — expect a fresh crop after any transparency change (the scoping conversion exposed 80) |
| unscoped `maxHeartbeats` | usually obsolete post-migration — 6 of 7 were deleted; scope the rest to one declaration |
| `simpa … using x` where `simp` suffices | plain `simp` (drop the `using` term) |
| unused section vars | `omit … in` **above** the docstring |
| Prop-valued `def` | `theorem`, and drop any `@[reducible]` (meaningless under proof irrelevance) |
| `Fintype` hypotheses flagged unused-in-type | weaken to `Finite` |

Four scoped `maxHeartbeats 400000` (three in `Shapiro.lean`, one in `Deflation.lean`) carry
in-source `-- measured >200000, <400000` comments. These are **measured costs, not guesses** —
re-measure only after the underlying transport is respelled.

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

**The `linter.flexible` warning wants `simp only`, not a narrower location.** Restricting
`simp … at *` to `at hij ⊢` does not silence it; the linter objects to a *flexible* tactic whose
output later tactics depend on. Only an explicit `simp only [...]` (or `suffices`) clears it.

**Read the goal, do not guess it.** `trace_state` before a `sorry`, then build the proof against
what is actually there, beats reconstructing from a commented-out draft — the draft here referred
to helper lemmas that had since been commented out and to a `set_option` that had been removed.

**Restore exploratory imports.** A bare `import Mathlib` (convenient while exploring) had replaced
`import Mathlib.Algebra.Homology.Single`; it is not Mathlib standard and costs build time.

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

## 15. Profiling one slow declaration by heartbeats

**Tool.** `python3 dashboard/tools/hbprof.py <file> <decl>` (Part I §13's option trap is handled:
it elaborates under the lakefile's `[leanOptions]`). It copies the file truncated after the
declaration, puts `#count_heartbeats in` + `set_option trace.profiler true` +
`trace.profiler.useHeartbeats true` + `set_option diagnostics true` in front of the declaration's
`set_option`/attribute/docstring stack, and aggregates the trace tree into: total heartbeats;
heartbeats **per tactic step**; instance-synthesis goals, top-level `isDefEq` problems and `whnf`
targets ranked by cost; and the `diagnostics` counters (which constants were unfolded, how often).
Nothing in the working tree is touched. Units: 1 = 1000 raw heartbeats = the unit of
`maxHeartbeats`, so a declaration reporting 31 630 uses 16 % of the default budget.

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

# Part III — Log

Append-only. Newest last. Each entry: what we set out to do, what happened, what it cost, and what
the next person should take from it.

## A. Port and baseline (2026-08, earlier sessions)

`CFT.Foundations` + its dependency closure (155 modules, ~11% of the source tree) extracted
verbatim from the main development at `4306230c0` and confirmed green on `v4.31.0`. **Why it
mattered:** without a verbatim green baseline, breakage introduced by the bump could not be
distinguished from breakage that was already there. Linter warnings then cleared 1159 → 2.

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
- **The tracker** (`dashboard/`): `generate.py` re-scans the tree, computes dependency levels and
  blast radius from the import graph, diffs origin against the pre-bump baseline, and emits both
  the interactive `index.html` and the GitHub-rendered `SUMMARY.md`, every item annotated.
- **Why `SUMMARY.md` exists**: the repo is private on a free plan, so GitHub Pages is unavailable
  and an access-controlled public URL is not possible. GitHub renders Markdown for exactly the
  audience that has read access, so the Markdown twin *is* the shareable link.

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

---

## Maintenance protocol

**After changing the debt itself:**

- `python3 dashboard/generate.py` — regenerates `SUMMARY.md` **and** `index.html`, recounts alias
  users, reports resolved annotations (prune them from `annotations.json` so it reads `0 resolved`),
  and surfaces new items as *needs triage*.
- `python3 dashboard/tools/sweep_set_options.py run`, then `apply` — retests every scoped flag for
  removability under the build's options with drift and timing checks (Part II §14). Run it after
  any upstream seam lands; it is resumable and only the changed files' verdicts move.
- Record *why* an individual item exists in `dashboard/annotations.json`, not here.
- Record a new alias verdict, exemption, or open item in `dashboard/roadmap.json`, not here.

**After learning something:**

- Sharpen a **Part I** rule in place — don't append a near-duplicate.
- Add a technique or trap to **Part II** where it fits.
- Append the campaign, and any failure, to **Part III**. *A failure entry is not complete without
  the rule it produced, and that rule must also land in Part I.*

**Always:**

- Cold-build before claiming any milestone (§4).
- **Never type a number here that `generate.py` computes.** Link to the tracker instead (§9, §F6).
  Numbers inside Part III log entries are historical records of a moment — that is fine, and they
  are never updated.
