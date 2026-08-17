# set_option debt dashboard

Interactive tracker for the `set_option` scaffolding (and the two deliberate `sorry`s) that
this repo exists to remove. Open [`index.html`](index.html) in a browser — it is fully
self-contained (no server, no network).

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
  (see `BUMP_SET_OPTIONS.md` for history).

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
