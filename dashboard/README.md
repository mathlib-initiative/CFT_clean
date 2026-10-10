# Technical debt dashboard

Interactive tracker for the debt this repo exists to remove: `set_option` scaffolding and
defeq-bridging `erw` sites (the whole-tree `sorry`/axiom census now reads 0). Open [`index.html`](index.html) in a
browser — it is fully self-contained (no server, no network). [`SUMMARY.md`](SUMMARY.md) is its
GitHub-rendered twin: viewable in the GitHub UI by everyone with read access to the repo, no
checkout needed. The playbook, the ledger, and the log of past campaigns and failures live in
[`../TechDebt.md`](../TechDebt.md).

## What it shows

- **Every occurrence** with file:line (linked to GitHub), the covered declaration, scope
  (file-level vs `… in`-scoped), and origin (bump-added vs pre-existing port debt, diffed
  against the pre-bump baseline `bc6ec4e`).
- **Why it exists** and **how to fix it** — curated per-occurrence analysis from
  [`annotations.json`](annotations.json): root cause, concrete removal strategy, difficulty
  (S/M/L), and whether plain removal is worth testing immediately (⚡ quick win).
- **What to fix first** — dependency levels computed from the CFT import graph
  (level 0 = imports no debt-carrying file), blast radius (transitive importers), and
  per-file "after:" blockers. `set_option` does not propagate through imports; the ordering
  matters because the defeq pathology originates in upstream *definitions*
  (see `TechDebt.md` for the playbook and past campaigns).
- **`erw` rewrites** — every default-transparency rewrite is tracked as a tactic-level debt item
  with an auto-generated annotation (`TechDebt.md` §10 has the removal recipe). Counted **per
  rewrite** since 2026-08-31: `erw [a, b]` is two items, because each lemma is its own defeq
  bridge — and `dashboard/tools/sweep_erw.py` tests each one for demotion to plain `rw`.
- **`change` sites (soft)** — every `change` tactic restates its goal up to a definitionally
  equal spelling; tracked as a *soft* class (severity `soft`, its own colour and filter,
  excluded from the strict total): recommended cleanup, not strict debt.

## The two curated inputs

The generator scans the tree for *facts*; everything requiring judgement lives in two hand-written
files it joins in:

- **`annotations.json`** — per-occurrence analysis (root cause, fix strategy, difficulty, quick-win
  flag), keyed `module::option=value::decl` so it survives line drift.
- **`roadmap.json`** — which declarations are pure aliases over Mathlib, which look like aliases
  but must be kept, what is deliberately exempt, and what is open. **No counts are stored here** —
  the generator recounts alias users from the tree on every run (comments excluded), so the queue
  cannot go stale about numbers.

## Seam measurements (`seam-baseline.json`, `remeasure/`)

`seam-baseline.json` lists the hidden `ours` seams the 84 pre-existing modules already had on
2026-09-29 (rule 2's inherited debt; **shrink-only**). It is not a complete census: the run was
partial for 44 modules, and the `needs[:12]` truncation hid seams with large load-bearing sets.
Since 2026-10-01 the gate does not depend on the list being complete — it also exempts any
declaration whose source text is byte-identical to the merge base
(`scripts/port_gate_check.py`'s `inherited_theorem`), which is inherited debt by construction.

`remeasure/<Module>.json` records a full re-measurement of such a module together with the gate's
verdict per theorem (`<Module>.seams.json` is the raw seamcheck output it was computed from), one
file per module so parallel workers never touch the same file. The first entry,
`CFT.ProfiniteCohomology.Deflation` (2026-09-30, 44 min, 160 Prop-typed declarations): 40 hidden
`ours` seams where the baseline lists 6, 12 declared-but-unannotated ones — and **0 charged**,
because all of them are unchanged since the merge base. That is the evidence for leaving the
baseline alone rather than growing it.

`tools/seamcheck.py` caches complete per-module measurements (`--cache`, default `auto`). The key is lake's
`depHash` for the module as of its last build (source plus every transitive import, Mathlib included), the
.olean bytes now on disk, the live source, the checker's own hash and the `--assume` list, and the cache is
read or written only while `lake build --no-build <Module>` exits 0 (a partial build leaves dependents'
traces stale while `lean` already loads the new import), so a module is re-measured exactly when something
it depends on changed — never on a count kept by arithmetic. **Trust rule:** every worker runs as the same user, so a
cache record is a claim, not a measurement. Gates invoked by the orchestrator (the validation gate in the
worker's worktree, the pre-merge gate in the staging clone) run with `--cache none` and measure for
themselves — `scripts/port-gate.sh` decides by the absence of `TEND_WORKTREE_ID`, which only worker
sessions carry; the staging clone additionally never reads the shared directory. Worker sessions may use
the shared `<tend root>/.seamcache`, where a stale or forged record can mislead only that worker's own run.
The slab finalize's slab-level report run is cache-free too, because the PR is merged on its numbers.

## Port seams (`definitions/`, `definitions.json`, `slabs/`)

The cft → CFT_clean port (`PORT_STANDARD.md` rules 2–4) adds a debt kind the scanners above cannot see: a
*seam*, a proof step that typechecks only because a `CFT.*` definition unfolds (`tools/seamcheck.py`).
`definitions/<Fully.Qualified.Name>.json` holds one verdict per definition (`tagged` / `api-lemma` /
`restructured` / `deferred` / `difficult`, with `tried`, `reason`, `task`, `date`); `definitions.json` is the
legacy dict the directory supersedes, and `generate.py` reads both exactly as the gate's `load_ledger()` does.
`slabs/slab-NN.json` is written by slab NN's finalize task — the machine-readable twin of
`tasks/sources/slab-NN-report.md`: `{"slab", "date", "modules", "theorems_checked", "hidden_ours_charged",
"declared_ours", "tags_landed", "report", "pr", "source"}`, where `date` is the day the slab-level seamcheck
was run, `modules` counts the modules that landed, the optional `modules_measured` the (possibly larger) set the
seamcheck covered, `source` names the command and output file the numbers come from, and `pr` is filled when
the PR is cut. `generate.py` renders all of this as the "Port seams" section of `SUMMARY.md` and one tile in
`index.html`; the inherited-seam launch count and module denominator are recomputed from the commit that added
`seam-baseline.json`, never stored.

## Regenerating

```
python3 dashboard/generate.py
```

Re-run after any cleanup lands. The scanner re-reads the tree, so removed options disappear
automatically (annotations left behind are listed as *resolved*), and new un-annotated
occurrences show up under *needs triage*. `--json` dumps the raw scan instead.

`annotations.json` is the hand-curated half: keyed by `module::option=value::decl` (robust
to line drift), so it survives unrelated edits. Update an entry when its analysis changes;
delete nothing — resolved keys are pruned on the next annotation pass.
