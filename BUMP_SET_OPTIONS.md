# Bump scaffolding: `set_option`s added during the v4.34.0-rc1 / Mathlib-master bump

> **Tracking has moved to [`dashboard/index.html`](dashboard/index.html)**
> (`python3 dashboard/generate.py` to refresh). This file remains the narrative history
> of the bump; the dashboard is the live per-occurrence tracker.

**Status: living document — regenerate after every build round.**
Last updated: 2026-08-16, against Mathlib master `e0c7e5b5`, Lean `v4.34.0-rc1`.

This repo exists to *remove* `set_option`s. The ones listed here were added deliberately to get
the tree compiling after the bump, on the understanding that they are debt to be unwound — not
fixes. Nothing here should survive into a "clean" state.

## Totals

| | count |
|---|---|
| `set_option`s at the merged baseline `bc6ec4e` | 231 |
| `set_option`s now | 253 |
| **added by the bump** | **+22, across 19 files** |

Breakdown of the 22:

| option | n | why it was added |
|---|---|---|
| `backward.isDefEq.respectTransparency false` | 19 | Mathlib's `MonoidAlgebra` refactor and general defeq drift made proofs that relied on reducible-transparency unification fail. Adding this cleared **41 errors and emptied 9 modules** in one pass. |
| `maxHeartbeats 1600000` | 3 | Timeouts that were *symptoms* of the `MonoidAlgebra` mismatch — Lean burning heartbeats on unifications that can never succeed. |

## Dependency relationships

**These 19 modules do not import one another.** Verified against the CFT import graph: the
induced subgraph on this set has no edges, so every entry is independent and they can be
unwound in any order.

That is a genuine contrast with the pre-bump census (`cft-set-option-fix-order`), where the
`set_option`-carrying files formed an 8-level dependency ordering and had to be cleaned
bottom-up. No such constraint applies here.

The useful ordering is therefore **blast radius** — how many CFT modules transitively import
each one. Removing an option from a high-blast-radius module is the most valuable and the most
likely to cascade.

| downstream modules | file | options added |
|---:|---|---|
| 85 | `CFT/Foundations/StandardResolution.lean` | respectTransparency |
| 83 | `CFT/Foundations/Tate.lean` | respectTransparency |
| 73 | `CFT/Foundations/ChangeOfGroup.lean` | respectTransparency, **maxHeartbeats** |
| 58 | `CFT/Foundations/LongExactSequence.lean` | respectTransparency |
| 58 | `CFT/Foundations/ChainComplexConnectHomotopy.lean` | respectTransparency |
| 55 | `CFT/Foundations/IhomShortExact.lean` | respectTransparency |
| 54 | `CFT/Foundations/CompleteResolutionComparison.lean` | respectTransparency |
| 49 | `CFT/Foundations/DiagonalHomEquivComp.lean` | respectTransparency, **maxHeartbeats** |
| 42 | `CFT/Foundations/ExtResolutionComparison.lean` | respectTransparency |
| 39 | `CFT/ProfiniteCohomology/TateCohomologyZero.lean` | respectTransparency |
| 37 | `CFT/Foundations/RestrictedFree.lean` | respectTransparency, **maxHeartbeats** |
| 14 | `CFT/Foundations/StandardComplexGroupIso.lean` | respectTransparency |
| 9 | `CFT/Foundations/GroupHomologyIsoComparison.lean` | respectTransparency |
| 4 | `CFT/Foundations/TotalComplexAssembly.lean` | respectTransparency |
| 4 | `CFT/Foundations/HomologyGroupIso.lean` | respectTransparency |
| 3 | `CFT/ProfiniteCohomology/NegativeStandardComplex.lean` | respectTransparency |
| 3 | `CFT/Foundations/ShapiroGlueHomology.lean` | respectTransparency |
| 2 | `CFT/Foundations/ShapiroIndIsoFold.lean` | respectTransparency |
| 1 | `CFT/Foundations/InvariantsIhom.lean` | respectTransparency |

All are file-level, inserted immediately after the import block.

## Removal priorities

1. **The 3 `maxHeartbeats` first.** They are the weakest entries: each was added to a module that
   *also* has unresolved or newly-resolved `MonoidAlgebra` work, and the timeout was a symptom of
   that mismatch rather than a genuine cost. Once a module's `MonoidAlgebra` migration is complete,
   drop the heartbeat bump and confirm — it may simply no longer be needed. `RestrictedFree` and
   `DiagonalHomEquivComp` are both now green and are the immediate candidates.
2. **Then the high-blast-radius transparency options**, `StandardResolution` (85) and `Tate` (83)
   first — those are also level-0 in the original pre-bump census, so effort there pays twice.
3. **Test removal one file at a time.** These options are independent, so a removal that fails
   tells you exactly which module still depends on lax transparency, with no confounding.

## Method note

Counts come from **cold** builds only (`rm -rf .lake/build`). An incremental build re-emits
diagnostics solely for modules it recompiles and will under-report; that mistake produced a
"6 warnings" figure earlier in this project when the true number was 1159.

## Regenerating this table

Diff `set_option` occurrences against the baseline commit and recompute the import closure:

```
git ls-tree -r --name-only bc6ec4e CFT          # baseline file list
grep -rn '^\s*set_option' CFT --include=*.lean  # current occurrences
```

Blast radius = number of CFT modules whose transitive `import CFT.*` closure contains the file.
Beware cycle-guarded memoisation when computing that closure — it silently truncates and reports
every module as independent.

## Update — migration round 2 (2026-08-16, later)

Fourteen modules have since been migrated off the `MonoidAlgebra` refactor. **Seven of them are
now green *and* still carry a bump-added transparency flag**, making them the first candidates for
removing the option again — the flag may have been masking the `MonoidAlgebra` mismatch rather than
a genuine defeq need:

| module | still needed? |
|---|---|
| `CFT/Foundations/Tate.lean` | test removal — blast radius 83 |
| `CFT/Foundations/CompleteResolutionComparison.lean` | test removal |
| `CFT/Foundations/DiagonalHomEquivComp.lean` | test removal (also has maxHeartbeats) |
| `CFT/Foundations/ExtResolutionComparison.lean` | **probably genuine** — its 3 errors were *purely* transparency, cleared by the flag alone with no proof changes |
| `CFT/Foundations/RestrictedFree.lean` | test removal (also has maxHeartbeats) |
| `CFT/Foundations/StandardComplexGroupIso.lean` | test removal |
| `CFT/ProfiniteCohomology/NegativeStandardComplex.lean` | test removal |

Procedure: delete the option, `rm -rf .lake/build`, rebuild that module alone
(`lake build CFT.Foundations.X`). These options are mutually independent, so a failure attributes
cleanly to the module under test.

The 3 `maxHeartbeats` remain the weakest entries — all three sit on modules whose timeouts were
symptoms of the `MonoidAlgebra` mismatch, which is now fixed in `RestrictedFree` and
`DiagonalHomEquivComp`.

---

## Update — end of first bump session (2026-08-16)

**Census is now +54, not +22.** Current total 285 `set_option`s vs 231 at the merged baseline
`bc6ec4e`: 65 modules carry `backward.isDefEq.respectTransparency false` (46 of them added by the
bump), and 6 carry `maxHeartbeats 1600000`.

### The flag sweep must be ITERATED, not run once

This was the single highest-yield action of the bump, and it had to be re-run **eight times**.
Reason: a module only becomes visible to the compiler once its dependencies build, so each round of
fixes exposes modules that were never in the previous round's candidate list. Procedure per round:

1. `rm -rf .lake/build && lake build CFT.Foundations`
2. list the failing modules
3. add the flag to any that lack it (file-level, right after the imports — **not** scoped with `in`)
4. rebuild and repeat

Two traps, both hit in practice:
- **Scoped vs file-level.** A reviewer once narrowed `Induced.lean`'s flag to
  `set_option ... in` on one declaration; ~10 previously-suppressed errors returned instantly.
- **Well-meaning removal.** Reviewers told "this repo exists to remove `set_option`s" deleted the
  flag from three modules. These 46 are load-bearing bump scaffolding — **do not remove them until
  the tree is green**, then unwind deliberately.

### Error count is not a progress measure

Counts went 127 → 122 → 81 → 41 → 7 → 15 → 24 → 12 → 6 → 247 while progress was monotonic.
Each cleared module exposes its dependents, which have never been type-checked. **Count modules
permanently cleared instead** — roughly 40 by the end of this session.

### Known blocker requiring a design decision

`CFT/ProfiniteCohomology/Inflation.lean` (101 errors) depends on `I`, `Iobj` and the `MultiInd`
namespace, which lived in `Mathlib/Algebra/Category/ContinuousCohomology/Basic.lean`. That file was
**deleted by Mathlib PR #41144** (authored by this repo's owner), which rebuilt continuous cohomology
on `TopRep` in `Mathlib/RepresentationTheory/Homological/ContCohomology/`. The replacement does not
provide those names. Repointing the import is NOT sufficient — `Inflation` needs porting onto the new
`TopRep` API, which is a design task, not a mechanical migration.

---

## Update — second bump session (2026-08-16, later)

**Census is now +97, not +54.** Total 328 `set_option`s vs 231 at the merged baseline `bc6ec4e`:
**83 modules** carry `backward.isDefEq.respectTransparency false` (64 bump-added), 30
`maxHeartbeats`, 9 `maxRecDepth`.

### State of the bump

| | |
|---|---|
| errors at the start of this session | 136 across 7 modules |
| errors now | **102** — of which **101 are `Inflation.lean`** (blocked, see below) |
| genuinely remaining mechanical errors | **1** (`TateCorHomComplexRelabel.lean:296`) |
| modules taken from failing to green this session | **~40** |

### The flag sweep ran to round 16

Each round of fixes exposes modules that were never type-checked before, so the sweep is not
done until a full build stops surfacing new failing modules. Rounds 9–16 added the transparency
flag to 26 further modules and cleared roughly half of every batch outright.

### `MonoidAlgebra` migration recipes that generalised

Beyond the eleven mirrors already listed, these shapes recurred across ~25 modules:

- `Finsupp.lmapDomain k k f` → **`MonoidAlgebra.mapDomainLinearMap k k f`**, and
  `Finsupp.lmapDomain_apply, Finsupp.mapDomain_single` → **`MonoidAlgebra.mapDomainLinearMap_single`**.
- `Finsupp.lhom_ext' fun c => …` → **`MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring …`**.
  There is **no** `MonoidAlgebra.lhom_ext` (only the primed form).
- `Finsupp.induction_linear` → `MonoidAlgebra.induction_linear`, **but check the nesting**: in
  `α →₀ MonoidAlgebra k G` the *outer* stays `Finsupp` and only the *inner* changes.
- `Finsupp.smul_single, smul_eq_mul, mul_one` → **`MonoidAlgebra.smul_single', mul_one`**.
- `Representation.ofMulAction_apply` was **renamed to `Representation.coeff_ofMulAction`**
  (`(ofMulAction k G H g f).coeff h = f.coeff (g⁻¹ • h)`); the old name is a deprecated alias.
- `CategoryTheory.Limits.cokernel.congr` → **`cokernelIsoOfEq`**, which takes *only the proof*
  (dual to the `kernel.congr` change).
- **No linear mirror exists for `Finsupp.lcomapDomain`.** Where one is needed, sandwich it:
  `(coeffLinearEquiv k).symm.toLinearMap ∘ₗ Finsupp.lcomapDomain f hf ∘ₗ (coeffLinearEquiv k).toLinearMap`,
  then **name the composite** and prove one `@[simp] …_coeff … := rfl` lemma. Every downstream
  proof then goes through coefficients and stays short. Retyping `Finsupp.linearCombination`-based
  maps is easier: only the *domain* needs `∘ₗ (coeffLinearEquiv k).toLinearMap`.

### Sites that must stay `Finsupp` — the over-conversion tell

A blanket `single` → `MonoidAlgebra.single` sweep over-converts. Two reliable tells:

- **`failed to synthesize Semiring ↑A`** — the coefficient lives in a `Rep` carrier, not a
  semiring, so that `single` is a genuine `Finsupp`.
- Anything feeding **`Finsupp.linearCombination`**, **`Finsupp.llift`** or **`Finsupp.lcomapDomain`**
  stays `Finsupp`. `Rep.standardComplex.ε` now *is* `linearCombination ∘ₗ coeffLinearEquiv`, so a
  `change` written with `Finsupp.single` is still correct (and defeq) there.
- A bare-`single` regex also silently rewrites **`| single s r =>` case names** in
  `induction … with`. Exclude `| ` from the pattern.

### `show` beats `rw` when the pattern prints identically to the target

Several failures had the form *"Did not find an occurrence of the pattern"* where the pattern and
the target **printed character-for-character the same**. These are invisible instance-path
differences. `rw`/`simp` match syntactically and cannot cross them; `show`, `exact`, `Eq.trans`
and `congrArg` work up to defeq and can. The fix is always to **install a spelling you control**:

```lean
-- instead of fighting `rw`
show <the reduced form you want> = _
rw [<lemma>]        -- now matches your own term
```

This resolved `DimensionShift` (×3), `CompleteResolutionRestrictedLift`, `TateNegModel` and
`CompleteResolutionComparisonExplicit`. The same trick as `Eq.trans ?_ (Finset.sum_congr …)` gets
you *under a `∑` binder*, where `rw` is eta-sensitive and fails.

### `Finsupp.single_apply_left` is the workhorse for injective reindexing

`single (f x) y (f z) = single x y z` for injective `f`. Three separate goals of the form
`single (g * x) 1 τ = single x 1 (g⁻¹ * τ)` or `single (ι a) 1 (ι e) = single a 1 e` fell to it
immediately after `Finsupp.single_apply` had been reported *unused* by the linter.

### `set_option … in` placement — the rule that bit twice more

`set_option … in` and `omit … in` go **above** the declaration's docstring. Placing either between
the docstring and the declaration is a **hard parse error** (`unexpected token 'set_option'`).
I re-made this mistake in newly written code; the insertion helper must walk *up* past the `/--`.

### Known blocker requiring a design decision (unchanged)

`CFT/ProfiniteCohomology/Inflation.lean` (101 errors) depends on `I`, `Iobj` and the `MultiInd`
namespace, deleted by **Mathlib PR #41144** (authored by this repo's owner), which rebuilt
continuous cohomology on `TopRep`. Verified this session that **no other module** in the tree
uses those names — `Deflation.lean` and `InflationRestriction.lean` looked related but were pure
`MonoidAlgebra` work and are now green. `Inflation` is the *only* module needing a port.

### The one remaining mechanical error

`CFT/Foundations/TateCorHomComplexRelabel.lean:296` —
`rw [relabelStandardHomComplexXIso_eq]` cannot fire because the occurrence sits eta-contracted
inside `HomologicalComplex.Hom.isoOfComponents (relabelStandardHomComplexXIso e B)`, and
`HomologicalComplex.comp_f` will not reduce `(f ≫ g).f i` there because the composite carries
`Preadditive.preadditiveHasZeroMorphisms` rather than the instance the lemma is stated at.
`isoOfComponents_hom_f` has an `autoParam` that `aesop` cannot discharge here. The likely fix is a
local helper lemma stating the degreewise component with the commutation proof supplied
explicitly, rather than another tactic permutation.


---

## FINAL — the bump is green (cold build, `Build completed successfully (2876 jobs)`)

| | |
|---|---|
| Lean | `v4.31.0` → **`v4.34.0-rc1`** |
| Mathlib | tag `v4.31.0` → **master `e0c7e5b5`** (1406 commits) |
| errors | 127 → **0** |
| warnings | 791 (all cosmetic: 486 `Try this`, 152 deprecations, 67 unused simp args, 52 long lines) |
| `sorry` | **2** — the two deliberate ones, unchanged from the baseline |
| diff | 95 files, +1543/−1707 (**net −164 lines**) |

Verified with a **cold** build (`rm -rf .lake/build`), not an incremental one.

### Final `set_option` census

| | count | baseline `bc6ec4e` |
|---|---:|---:|
| total | **321** | 231 |
| modules with `backward.isDefEq.respectTransparency false` | 84 | 19 |
| `maxHeartbeats` | 31 | — |
| `maxRecDepth` | 9 | — |

**+90 net.** These are bump scaffolding, not fixes; unwind them per the priorities above now
that the tree is green.

### The trap that cost the most at the end

Three declarations carried a **pre-existing** `set_option backward.isDefEq.respectTransparency
true in` — an opt-in to *strict* transparency that **shadows the file-level `false`** for exactly
that declaration. They were no-ops before the bump (there was no file-level flag then), so they
looked innocuous, and they were the sole cause of the last 9 errors in
`TateCorHomComplexRelabel` and `TateCorGroupIso`. **When a file has the flag and one declaration
still fails on a `rw` whose pattern prints identically to the target, grep the file for
`respectTransparency true`.**

### `Inflation.lean`: deleted, not ported (808 → ~250 lines)

Mathlib PR #41144 (this repo owner's) did not merely move continuous cohomology — it
**upstreamed the whole of `Inflation.lean`'s machinery**:

| was, in CFT | now, in Mathlib |
|---|---|
| `Ipull` | `ContRepresentation.coind₁Res` / `coind₁ResMap` |
| `pull` | `ContinuousCohomology.resolutionMap` |
| the chain-map property (the file's "only thing deferred") | `ContinuousCohomology.resolutionMap_comp_d` |
| `invariantsComplexPullback` / `continuousGroupPullbackCochains` | `ContinuousCohomology.cochainsMap` |
| the cohomology-level inflation | `ContinuousCohomology.map` |
| `invRes` | `TopRep.invariantsResMap` |

So the file was rewritten as a thin adapter supplying only the two *coefficient* morphisms
(`coeffInf`, `coeffInfl`) plus functoriality. `TopologicalModels` moved from
`Action (TopModuleCat k) G` to `TopRep k G` to match; `FiniteLayerCocone` needed only the
functor-style → object-level change `(continuousCohomology k G n).obj X` ⟶ `continuousCohomology n X`.

### The technique that unlocked the `TopRep` transport

`quotQuotMap (le_refl U)` is only *propositionally* the identity, and the coefficient morphisms'
**types** mention it, so the transport needs `HEq`. Computing `eqToHom` on elements for `TopRep`
is painful (`TopRep.Hom.hom` yields a `ContIntertwiningMap`, so `eqToHom_map` does not apply).
The way through is to state the helper with the two group homomorphisms as **variables**, which
makes `subst` available and removes `eqToHom` from the picture entirely:

```lean
lemma heq_of_res_eq {φ ψ : H →* G} (e : φ = ψ)
    (f : TopRep.res φ X ⟶ Y) (g : TopRep.res ψ X ⟶ Y)
    (hfg : ∀ x, f.hom.toContinuousLinearMap x = g.hom.toContinuousLinearMap x) : f ≍ g := by
  subst e
  exact heq_of_eq (TopRep.hom_ext (ContIntertwiningMap.toContinuousLinearMap_injective
    (ContinuousLinearMap.ext hfg)))
```

Both coefficient-transitivity facts then reduce to `fun _ => rfl`.

Companion rule: the goal spells restrictions through the coercion `↑(quotQuotHom h₂)` while the
lemmas use `quotQuotMap h₂`. These are defeq, so **`exact` bridges them and `rw` cannot** — the
last two errors were fixed purely by switching `rw [map_congr …]` to `exact map_congr …`.

---

## Warning cleanup (cold build: `Build completed successfully (2876 jobs)`)

**791 → 2 warnings**, the 2 being the pre-existing deliberate `sorry`s
(`ExtensionClassification.lean:1646`, `CompleteStandardHomIntertwiner.lean:501`).

| kind | n | fix |
|---|---:|---|
| `haveI`/`letI` on a Prop goal | 486 | `have`/`let` |
| deprecated names | 152 | mechanical rename (see caveat) |
| unused `simp` argument | 67 | dropped from the simp set |
| line > 100 chars | 56 | wrapped |
| `show` used to change the goal | 13 | `change` |
| unscoped `maxHeartbeats` | 7 | **6 were obsolete — deleted**; 1 scoped to `ChangeOfGroup.conj_mul` |
| `simpa` where `simp` suffices | 3 | `simp` (drop the `using` term) |
| unused section variables | 3 | `omit … in` (above the docstring) |
| Prop-valued `def` | 3 | `theorem` (and drop the meaningless `@[reducible]`) |

`maxHeartbeats` fell 31 → 25; total `set_option`s 321 → **315**.

### Deprecation renames are not always statement-preserving

`Equiv.apply_eq_iff_eq_symm_apply` → `Equiv.eq_symm_apply` **flips the orientation**
(`f x = y ↔ x = f.symm y` became `y = e.symm x ↔ e y = x`). One call site needed
`rw [← Equiv.eq_symm_apply]`; two others already matched the new orientation. Apply
deprecation renames in bulk, then let the build find the ones whose statement moved.

### Three `haveI` must stay `haveI`

`have :=` cannot infer universe levels for `Adjunction.rightAdjoint_preservesLimits` /
`leftAdjoint_preservesColimits`; pin them with `.{u, u}` to use `have`.

---

## Scoping conversion — no file-level `set_option` remains (2026-08-17)

All **94** file-level `set_option`s (92 known + 2 the scanner had missed, see below) were
converted to per-declaration `set_option … in`, compiler-driven: delete the file-level line,
rebuild the module, re-add the scoped flag only where the compiler objects, iterate to
convergence, bottom-up by dependency level. Cold build afterwards:
`Build completed successfully (2876 jobs)`, 0 errors, 2 warnings (the deliberate `sorry`s).

| | |
|---|---|
| file-level flags converted | 94 (82 `respectTransparency`, 10 linter, 2 scanner-missed) |
| flags deleted outright (no decl needed them) | 5 modules — `DiagonalHomEquivComp`, `RestrictedFree`, `CompleteStandardTermHomTensorDuality`, `ShapiroStdChangeOfGroup`, `NormKernelChangeOfGroup` |
| scoped sites the compiler confirmed | ~370 new (596 total scoped options in the tree) |
| stray `respectTransparency true in` trap | **removed** (`TateCorHomComplexRelabel`) — its decl elaborates fine under the default |
| unused simp args exposed by strict elaboration | 80, all dropped |

### The drift mechanism — why naive scoping breaks downstream

A declaration that compiles *without* the flag can still **elaborate differently** than it did
under the file-level flag (different instance paths inside its statement). Any later proof whose
`rw`/`simp` pattern must match that statement syntactically then fails, in the same file or a
downstream one, and no flag on the *failing* decl helps — the flag must go on the **drift
source** (the def/lemma whose statement the pattern mentions). Diagnosed case study:
`DimensionShift`'s `shiftUp` family vs `DimensionShiftFunctor`. When a consumer file that
*never had* the flag re-elaborates against drifted imports, per-decl restoration cannot
reproduce the old world and the consumer proof needs a (small) respelling instead —
one case: `ShapiroResidual.tateSh_hom_comp_iso`.

### Three parser traps for automated `set_option … in` insertion

1. Docstrings here often close on a line like `-- blueprint.tex … -/`. Naive walkers treat it
   as a line comment and insert *inside* the docstring (silently inert prose) or below it
   (hard parse error).
2. `set_option … in` above a `/-! … -/` module-doc block binds to the **doc block**, which is
   its own command — the following theorem elaborates bare. Silent no-op.
3. Docstring prose containing `/-` as a substring (e.g. "degrees -2/-1") breaks naive
   block-comment tracking; two file-level flags were invisible to the scanner because of this
   (`NegativeStandardComplex`, `TateCohomologyZero`). Comment openers must be matched at token
   boundaries only.

---

## INCIDENT — a self-feeding text rewrite commented out 7,300 lines

While fixing 3 wrapped-comment continuations, a global pass with the rule *"if the previous
line is a `--` comment and this one is not, prefix it with `--`"* fed its own output back as
the next iteration's "previous line" and cascaded across **150 files / ~7,300 lines**,
turning code into comments. 1083 errors, on **uncommitted** work.

**Recovery (fully successful).** The damage only ever *added* `-- ` prefixes, so the pre-bump
baseline `bc6ec4e` is an oracle:

- commented line present verbatim in the baseline → genuine comment, keep;
- its *un*-commented form present in the baseline → code, restore;
- neither (i.e. a line the bump had modified) → keyword classifier, then the compiler.

That recovered 7,108 lines from git and 193 from the classifier, keeping 7,439 genuine
comments. Validated against a hand-repaired file first — it reproduced that fix byte-for-byte
**before** being allowed to touch anything else. Verified afterwards by a per-file declaration
census against the baseline: net −21, entirely explained by the deliberate `Inflation` rewrite
(−25) plus 4 added helpers.

**Rules taken from this:**
1. **Never write a text transform whose output feeds its own input condition.** Iterate over a
   frozen copy of the lines, or match on the original text only.
2. **Snapshot the worktree (`tar czf`) before any bulk rewrite of uncommitted work** — not after.
3. For a handful of known sites, edit them individually. A global sweep to fix 3 lines is a
   bad trade.
4. **Validate a bulk repair against one known-good example and require an exact match** before
   applying it broadly.
