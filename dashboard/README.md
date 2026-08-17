# Technical debt dashboard

Interactive tracker for the debt this repo exists to remove: `set_option` scaffolding, the two
deliberate `sorry`s, and defeq-bridging `erw` sites. Open [`index.html`](index.html) in a
browser — it is fully self-contained (no server, no network). [`SUMMARY.md`](SUMMARY.md) is its
GitHub-rendered twin: viewable in the GitHub UI by everyone with read access to the repo, no
checkout needed. Doctrine, history, and the removal playbook live in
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
  (see `TechDebt.md` for doctrine and history).
- **`erw` sites** — every default-transparency rewrite is tracked as a tactic-level debt item
  with an auto-generated annotation (`TechDebt.md` § erw has the removal recipe).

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
