# CFT_clean — technical debt: playbook, ledger, and log

**Status: living document.** This file records *how we work and what we have learned*. It does
**not** track current state — [`dashboard/SUMMARY.md`](dashboard/SUMMARY.md) is the single live
tracker, and it is generated.

| part | what it is | how it changes |
|---|---|---|
| **I. Playbook** | how we handle technical debt here | *curated* — sharpen rules in place, don't append |
| **II. Field notes** | Lean/Mathlib techniques that cost us something to learn | grouped by topic; add where it fits |
| **III. Log** | what we actually did — every campaign, every failure | *append-only*, newest last |

Last updated: **2026-08-25** (Lean `v4.34.0-rc2`, Mathlib master `bb682550`, after PR #10 and the
routine bump of Part III §B2).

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
- **Coercion vs underlying map**: goals spell `↑(quotQuotHom h)` where lemmas use `quotQuotMap h`.
  Defeq, so **`exact` bridges what `rw` cannot**.
- **`HEq` transport without `eqToHom`.** When a propositionally-identity map appears in *types*,
  state the helper with the maps as **variables** so `subst` applies:

  ```lean
  lemma heq_of_res_eq {φ ψ : H →* G} (e : φ = ψ)
      (f : TopRep.res φ X ⟶ Y) (g : TopRep.res ψ X ⟶ Y)
      (hfg : ∀ x, f.hom.toContinuousLinearMap x = g.hom.toContinuousLinearMap x) : f ≍ g := by
    subst e
    exact heq_of_eq (TopRep.hom_ext (ContIntertwiningMap.toContinuousLinearMap_injective
      (ContinuousLinearMap.ext hfg)))
  ```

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

## D. Infrastructure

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
