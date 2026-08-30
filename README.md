# CFT_clean

A reduced extraction of the `CFT.Foundations` development and its dependency
closure, maintained as a small self-contained Lean package so that Mathlib and
toolchain bumps are tractable.

## Why this repository exists

The main CFT development is roughly 1400 Lean modules. Bumping Mathlib there
means absorbing breakage across the entire tree in one step. `CFT.Foundations`
together with its transitive dependencies is **155 modules — about 11% of the
source tree** — and is otherwise self-contained, so it can be bumped and cleaned
in isolation.

Two pieces of work were planned here, in this order:

1. ~~**Bump** — move off `leanprover/lean4:v4.31.0` / Mathlib `v4.31.0`.~~
   Done — now on `v4.34.0-rc1` / Mathlib master `e0c7e5b5`.
2. **Cleanup** — retire the accumulated debt in Foundations. In progress; every
   remaining item is tracked (see below).

The ordering was deliberate: most of the overrides were toolchain-version
artifacts, and cleaning before bumping would have meant redoing the work
against the new toolchain — which the bump confirmed (several flags and 6 of 7
heartbeat budgets became removable for free).

## Technical debt tracker

- **[Live summary](dashboard/SUMMARY.md)** — rendered by GitHub for everyone
  with read access to this repository; regenerated together with the dashboard.
- **Interactive dashboard** — open `dashboard/index.html` from your checkout in
  any browser (fully self-contained, no server): per-item cause, fix strategy,
  dependency-ordered fix queue, filters.
- **[TechDebt.md](TechDebt.md)** — how we handle technical debt: the playbook,
  the Lean/Mathlib techniques we have collected, and a log of every campaign and
  failure. It holds no counts — those belong to the tracker above.

Regenerate both after any change: `python3 dashboard/generate.py`.

- **[AFTK.md](AFTK.md)** — field notes on `lake exe aftk` (semantic tech-debt scan, `rdeps`
  blast radius, the proof daemon), its gotchas, and how its results compare with this tracker.
- **Flag sweep** — `python3 dashboard/tools/sweep_set_options.py run` then `apply` retests every
  scoped `set_option … in` for removability (compiles under the build's options, no new warnings,
  no change to any exported signature, not much slower); see `TechDebt.md` Part II §14.
- **`CFT/ForMathlib/`** — declarations staged for Mathlib (mirrored path, Mathlib names, PR number in
  the header); each file is deleted on the bump that contains its PR. See `TechDebt.md` Part III §D.
- **Heartbeat profile of one declaration** — `python3 dashboard/tools/hbprof.py <file> <decl>` prints
  heartbeats per tactic step, the costliest instance/defeq/`whnf` problems and the `diagnostics`
  counters, without touching the file (TechDebt.md Part II §15).
- **Build benchmarks** — the bors-style table: for every landing (and every pull request, as a
  sticky comment), which modules got faster or slower against the base, by how much, and what
  happened to peak memory. The CI build is instrumented (`dashboard/tools/lean-timed.py` around every
  `lean`), one measurement per commit lives in `dashboard/bench/`, and
  [`dashboard/BENCH.md`](dashboard/BENCH.md) is the history. `python3 dashboard/tools/bench.py build`
  measures a checkout on your own machine (the low-noise version); `compare BASE HEAD` prints the
  table. TechDebt.md Part II §17 has the noise floors and the traps.
- **Change radar** — [`dashboard/RADAR.md`](dashboard/RADAR.md) has one *computed* entry per landing
  on `main`: the benchmark table above, then debt before → after, every debt site the landing added,
  declarations added/removed/moved, Mathlib and toolchain moves; newest first, plus an Atom twin
  `dashboard/radar.atom`. CI appends the same entry to every run's job summary and previews it on
  each pull request; nothing is posted outside GitHub while the repository is private.
  `python3 dashboard/tools/radar.py` (also run by `generate.py`); TechDebt.md Part II §16.

## Status

**Bumped and fully scoped.** Cold build: 0 errors, 2 warnings (the two
deliberate `sorry`s). No file-level `set_option` remains — every override is
scoped to the single declaration the compiler confirmed needs it, and `erw`
tactic sites are tracked as debt alongside them.

| file | pinned to |
| --- | --- |
| `lean-toolchain` | `leanprover/lean4:v4.34.0-rc1` |
| `lakefile.toml` | Mathlib `master`, `leanOptions` identical to source |
| `lake-manifest.json` | Mathlib `e0c7e5b5` and all transitive dependency revisions |

## Scope

| path | files | note |
| --- | ---: | --- |
| `CFT/Foundations/` | 138 | the target of the cleanup |
| `CFT/ProfiniteCohomology/` | 15 | dependency closure only — not the full 79 in the source repo |
| `CFT/HomologicalAlgebra/HomologyIsoSc.lean` | 1 | |
| `CFT/Foundations.lean` | 1 | aggregator |

Note that the aggregator imports 135 of the 138 `CFT.Foundations.*` modules
directly; `ExtResolutionComparison`, `RestrictedStandardComplex` and
`SylowTransfer` are reached only transitively through their importers. All 138
are in the build closure, but the aggregator is not an exhaustive index.

Module paths are preserved exactly (`CFT.Foundations.*`, `CFT.ProfiniteCohomology.*`),
so the port requires no import rewriting and diffs against the source repository
stay meaningful. The `CFT/ProfiniteCohomology.lean` aggregator is deliberately
**not** ported, as it imports all 79 modules of that namespace.

## Intended workflow

1. ~~Port the modules verbatim and confirm `lake build` is green on v4.31.0.~~
   Done — this is the reference baseline. Without it, breakage introduced by the
   bump could not be distinguished from breakage that was already present.
2. ~~Bump the toolchain and Mathlib on a branch; land once green.~~
   Done — `v4.34.0-rc1` / Mathlib master, cold build green.
3. ~~Convert every file-level `set_option` to a per-declaration `set_option … in`,
   compiler-driven, so the debt is precise and individually testable.~~ Done.
4. Retire the scoped overrides, `erw` bridges, and the two `sorry`s, working in
   dependency order — roots first, so that fixing an upstream definition can
   relieve the downstream files that inherit its elaboration cost. The fix
   queue, levels, and per-item strategy live in the
   [technical debt tracker](dashboard/SUMMARY.md).

## Building

```sh
lake exe cache get   # fetch the prebuilt Mathlib olean cache
lake build
```

## Provenance

Extracted verbatim from the CFT development at commit `4306230c0`. The source
files carry `Copyright (c) 2024 CFT contributors` headers reading "Released under
Apache 2.0 license as described in the file LICENSE", but no `LICENSE` file
exists in either this repository or the source one. One should be added.
