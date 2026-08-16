# CFT_clean

A reduced extraction of the `CFT.Foundations` development and its dependency
closure, maintained as a small self-contained Lean package so that Mathlib and
toolchain bumps are tractable.

## Why this repository exists

The main CFT development is roughly 1400 Lean modules. Bumping Mathlib there
means absorbing breakage across the entire tree in one step. `CFT.Foundations`
together with its transitive dependencies is **154 modules — about 11% of the
source tree** — and is otherwise self-contained, so it can be bumped and cleaned
in isolation.

Two pieces of work are planned here, in this order:

1. **Bump** — move off `leanprover/lean4:v4.31.0` / Mathlib `v4.31.0`.
2. **Cleanup** — retire the accumulated `set_option` overrides in Foundations.

The ordering is deliberate. 143 of the 192 overrides in the source working tree
are `backward.isDefEq.respectTransparency false`, a Lean backward-compatibility
flag whose necessity is defined entirely by the toolchain version; another 20 are
hand-calibrated `maxHeartbeats` / `synthInstance.maxHeartbeats` thresholds
measured against v4.31.0 elaboration costs. Cleaning before bumping would mean
redoing most of that work against the new toolchain.

## Status

**Scaffolding only.** No Lean source has been ported yet. This repository
currently pins the build configuration to the state of the source development so
that the eventual port lands on a known-good, reproducible baseline:

| file | pinned to |
| --- | --- |
| `lean-toolchain` | `leanprover/lean4:v4.31.0` |
| `lakefile.toml` | Mathlib `v4.31.0`, `leanOptions` identical to source |
| `lake-manifest.json` | copied verbatim from source — Mathlib `fabf563a7c95` and all transitive dependency revisions |

`CFT.lean` is a placeholder root module. It becomes `import CFT.Foundations` at
port time, which is what makes the 154 modules the default build target.

## Scope once ported

| path | modules | note |
| --- | --- | --- |
| `CFT/Foundations/` | 138 | the target of the cleanup |
| `CFT/ProfiniteCohomology/` | 15 | dependency closure only — not the full 79 in the source repo |
| `CFT/HomologicalAlgebra/HomologyIsoSc.lean` | 1 | |

Module paths are preserved exactly (`CFT.Foundations.*`, `CFT.ProfiniteCohomology.*`),
so the port requires no import rewriting and diffs against the source repository
stay meaningful. The `CFT/ProfiniteCohomology.lean` aggregator is deliberately
**not** ported, as it imports all 79 modules of that namespace.

## Intended workflow

1. Port the 154 modules verbatim and confirm `lake build` is green on v4.31.0.
   This commit is the reference baseline — without it, breakage introduced by the
   bump cannot be distinguished from breakage that was already present.
2. Bump the toolchain and Mathlib on a branch; land once green.
3. Retire `set_option` overrides, working in dependency order — roots first, so
   that fixing an upstream definition can relieve the downstream files that
   inherit its elaboration cost.

## Building

```sh
lake exe cache get   # fetch the prebuilt Mathlib olean cache
lake build
```

## Provenance

Extracted from the CFT development. Source files carry
`Copyright (c) 2024 CFT contributors` / Apache-2.0 headers; a matching `LICENSE`
file should accompany the first source-bearing commit.
