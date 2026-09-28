# CFT_clean — technical debt: playbook, ledger, and log

**Status: living document.** This file records *how we work and what we have learned*. It does
**not** track current state — [`dashboard/SUMMARY.md`](dashboard/SUMMARY.md) is the single live
tracker, and it is generated.

| part | what it is | how it changes |
|---|---|---|
| **I. Playbook** | how we handle technical debt here | *curated* — sharpen rules in place, don't append |
| **II. Field notes** | Lean/Mathlib techniques that cost us something to learn | grouped by topic; add where it fits |
| **III. Log** | what we actually did — every campaign, every failure | *append-only*, newest last |

Last updated: **2026-09-26** (Lean `v4.35.0-rc3`, Mathlib `8de4fb7272`; latest entries: the
`Rep.hV2` priority, §C17, removing dead debt only where nothing absorbs it, §C18, the bump that
brought the priority upstream, §B3, the first whole-tree sweep after it, §C19, and seams for the
default-level steps that sweep left, §C20).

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
   what makes downstream flags droppable. For a `respectTransparency` flag the seam is concrete:
   the flag marks a plain `def` of ours sitting between two spellings of one object, and
   `@[implicit_reducible]` on that `def` removes the need (Part II §8). Try it before keeping,
   narrowing or adding any flag. The way to find the `def` is to strip every flag, compile once,
   and run leave-one-out over candidate tags. `attribute [local implicit_reducible]` on a Mathlib
   `def` is the fallback, for statements that genuinely mix two Mathlib spellings. In §C16, five
   global and three local tags replaced all 17 flags of one file. Level 0 = imports no
   debt-carrying file.
5. **Blast radius breaks ties** within a level. High blast first: those removals cascade.
6. **Bundle removals by root cause, not by file.** One PR that installs a seam lemma and drops the
   15 flags it unblocks tells a reviewable story; 15 scattered one-flag PRs do not.
7. **Prefer deletion by upstreaming.** Mathlib PR #41144 was the single most effective cleanup in
   this repo's history: 808 lines of `Inflation.lean` became a ~250-line adapter, and the
   maintenance burden moved upstream. Debt that leaves the repo can never come back.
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

    **A third blind spot: the removal compiles because something else now does its work.** A
    `change`, `show` or `erw` is a *visible* definitional-unfolding step. Delete it (or weaken
    `erw` to `rw`) and the proof may still compile. The reason can be that a later
    `exact`/`rfl`/`refine`/`apply` now unfolds plain definitions at default transparency. Inside
    a declaration flagged `respectTransparency false`, the reason can also be that the flag now
    does it. Edison's standard (§C18): that hides the debt, it does not remove it. A removal
    counts only if it passes the absorber test (Part II §8). If it would need a repair, such as a
    new `exact`, a `have` restating an equation up to defeq and then used by `rw`, or a type
    ascription, the debt stays. In §C18 this rejected 65 of 121 candidates that all compiled.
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
   Git is only a safety net for work that is already in it. Better still, do experimental work
   where the owner's tree cannot be touched: a separate clone (§C16 used
   `/home/edison/.cache/cft-dual`). In delegated work, every command names that clone by absolute
   path, because an agent's shell starts in the owner's repo and returns there between calls.
   Probe files live outside the clone: `lake env lean --root=<scratch> <scratch>/Probe.lean`
   compiles against the clone's oleans without leaving untracked files. Parallel agents each get
   their own scratch directory. A claim that a tree is clean names the tree and comes from
   `git -C <tree> status --short` run on its own, never from output that also covers another tree
   (Part III §F12).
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
  and the final `Build completed successfully` line. In per-file `lean` output, errors print as
  `<file>:l:c: error(lean.unknownIdentifier): …`, so a pattern on `error: ` misses every error
  that carries a code (Part III §F11). Count diagnostics from `lean --json` by `severity`, or
  match `error(\([^)]*\))?:`. Before trusting any harness, feed it one input that is known to
  fail and check that it says so (§2.4).
- **Compare warnings with the documented target, not only with the last build.** A warning that
  arrives with a bump is inherited by every later baseline, so "identical to the previous build"
  keeps passing while the tree drifts from its stated state (the README's two `sorry` warnings).
  69 header-linter warnings sat unnoticed for 12 days this way (Part III §F16). After a bump, list
  the warnings by message and account for each one that is not a deliberate `sorry`.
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
  one. A 3-minute cron in one session never delivered a single tick (§F4). In the VSCode session
  a cron never fires at all, idle or not, and it never wakes the agent (§F13). **Do not use a
  cron for progress reports here.** Right after launching the work, arm a `Monitor`: it emits a
  line for each real event (a workflow journal entry, a build finishing) and a heartbeat every
  180 s with concrete state. Re-arm it when it expires, and stop it when the work ends. Verify the
  first tick arrives, early — don't assume. If a memory note or index line says otherwise, the
  note is stale: fix it in the same turn.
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
      tactic-level `set_option … in` accepts a tactic sequence.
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
  - **In a flagged declaration, state lemmas in the goal's spelling.** With `respectTransparency
    false`, a plain `rw` compares a coercion's type arguments at reducible transparency, while the
    flag-on check uses `.implicit`. A lemma stated over `Representation.Coinvariants.mk` therefore
    misses a goal spelled through `Rep.coinvariantsFunctor`.
    - Either state the lemma over `((Rep.coinvariantsMk k G).app A).hom a`, or normalize first with
      `dsimp only [<the simps lemma>]`.
    - Conversely, `with_implicit rw` can match where a plain `rw` fails, because its `kabstract` runs
      at `.implicit`. So always compile the unwrapped text too.
  - **Goal identity.** `set_option pp.all true in trace_state` elides deep subterms as `⋯`, so
    equal dumps prove nothing.
    - Compare a structural hash instead: `Expr.hash` of the instantiated target and of every
      hypothesis type.
    - When O and D are separate elaborations, close over the context first (`mkForallFVars`),
      because fvar ids differ.
    - The dashboard's `sigcheck.lean` hashes `pp.all` strings, which elide as well. The §C18
      whole-environment check hashed `Expr`s, types and proof-erased values, private
      declarations included.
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
  `@[implicit_reducible]` on our own `def` between the two spellings (§8; §C16's tagging
  commit alone took `DimensionShift` from 12 `erw` to 2 and 31 `change` to 21) → only then a scoped
  transparency flag.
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
**Its acceptance test is compile-only, and that is not enough (§C18).** Inside a declaration
flagged `respectTransparency false`, a demoted `rw` can match only because the flag unifies
implicit arguments at default transparency. That moves the `e` into the flag. Before applying a
verdict in a flagged declaration, re-test it with the flag switched on for that one tactic (§8,
absorber test).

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
| `linter.style.header`: "module doc-string … first command after the imports" | move the `/-! … -/` block directly under the imports; an `attribute [local instance] …` line and the comments that explain it go right after it (Mathlib #40347 started flagging this; §F16) |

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

## 16. Coefficients: prove over a general ring, specialise at the consumer

Learned on `DimensionShift.lean` (Part III §C16), where the dual clause and the duals of `I_G`
and `J_G` had been proved over ℤ only. This was the reason Edison gave: "we do not need ZDual at
all, everything should work over a general CommRing; this is why group cohomology is not set up as
a ℤ-module".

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
  - `(ind A).ρ.norm x τ = …` written over ℤ.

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
- `Rep.hV2` carries instance priority 1100 in Mathlib itself (#44219, in since §B3; it was staged
  here as `CFT/ForMathlib/RepresentationTheory/Rep/Basic.lean`, §C17). `ModuleCat.isModule` has the
  same priority. A hand-written `Module ℤ` binder over a `Rep ℤ` carrier therefore elaborates with
  `hV2` and matches the API. Never scope such a priority locally: `attribute [local instance 1100]
  Rep.hV2 in` on one declaration changes its statement's instance, and a caller in another file
  fails with `failed to synthesize Module.Finite ℤ ↑B`.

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

Log: §C21.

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
