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

Two pieces of work are planned here, in this order:

1. **Bump** — move off `leanprover/lean4:v4.31.0` / Mathlib `v4.31.0`.
2. **Cleanup** — retire the accumulated `set_option` overrides in Foundations.

The ordering is deliberate. Of the 210 overrides across 39 modules, 143 are
`backward.isDefEq.respectTransparency`, a Lean backward-compatibility flag whose
necessity is defined entirely by the toolchain version, and 21 are hand-calibrated
`maxHeartbeats` / `synthInstance.maxHeartbeats` thresholds measured against
v4.31.0 elaboration costs. Cleaning before bumping would mean redoing most of
that work against the new toolchain.

| option | count | modules |
| --- | ---: | ---: |
| `backward.isDefEq.respectTransparency` | 143 | 27 |
| `linter.unusedFintypeInType` | 19 | 4 |
| `maxHeartbeats` | 14 | 6 |
| `linter.unusedSectionVars` | 7 | 6 |
| `synthInstance.maxHeartbeats` | 7 | 5 |
| `maxRecDepth` | 6 | 4 |
| `backward.defeqAttrib.useBackward` | 6 | 1 |
| `linter.unusedDecidableInType` | 3 | 3 |
| `linter.unusedSimpArgs` | 3 | 3 |
| `maxSynthPendingDepth` | 2 | 1 |

## Status

**Baseline ported, unmodified.** The modules below are byte-identical copies of
the source development at commit `4306230c0`, and `CFT.lean` is
`import CFT.Foundations`, which makes them the default build target. Neither the
bump nor the cleanup has started — no `set_option` has been touched.

The build configuration is pinned to the source development so that the baseline
is reproducible:

| file | pinned to |
| --- | --- |
| `lean-toolchain` | `leanprover/lean4:v4.31.0` |
| `lakefile.toml` | Mathlib `v4.31.0`, `leanOptions` identical to source |
| `lake-manifest.json` | copied verbatim from source — Mathlib `fabf563a7c95` and all transitive dependency revisions |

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
2. Bump the toolchain and Mathlib on a branch; land once green.
3. Retire `set_option` overrides, working in dependency order — roots first, so
   that fixing an upstream definition can relieve the downstream files that
   inherit its elaboration cost. The import graph over the 138 Foundations
   modules is acyclic and 8 levels deep; the six roots carrying overrides are
   `Tate`, `StandardResolution`, `ChangeOfGroup`, `ChainComplexConnectHomotopy`,
   `DiagonalHomEquivComp` and `TotalComplexAssembly`.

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
