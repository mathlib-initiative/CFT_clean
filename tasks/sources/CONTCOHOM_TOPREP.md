# The `Action (TopModuleCat k) G` → `TopRep k G` continuous-cohomology subsystem

> **RULED 2026-09-30 (Edison): option (b).** Mathlib #41144 is merged; follow Mathlib's `TopRep` / object-level `continuousCohomology` API. Names, hypotheses and content preserved; statements reshaped only along the §2 table; duplicates of upstream deleted and recorded per module in `tasks/sources/reshaped_modules.json` (`dropped`); no new module names to dodge rule 5. Mechanism: PORT_STANDARD rule 5 and `scripts/port_gate_check.py sigdiff` (RESHAPED output for the reviewer). §5–§6 below are the options as they stood before the ruling.


Decision memo for `tasks/port-profinitecohomology-l01-2-1.yaml` (session 3, 2026-10-01,
worktree_000037). All numbers below were **measured** in this worktree against `port-source`
(cft main `79bc17893`) and the pinned Mathlib `8de4fb72`; the commands are given so they can be
re-run.

## 1. What happened

Mathlib #41144 upstreamed cft's `CFT/ProfiniteCohomology/ContinuousCohomologyBasic.lean` as
`Mathlib/RepresentationTheory/Homological/ContCohomology/{Basic,Functoriality,LowDegree,Sha}.lean`
(+ `Mathlib/RepresentationTheory/Continuous/TopRep.lean`), **restructured**: the coefficient
category `Action (TopModuleCat k) G` became the structure `TopRep k G`, and the functor-level
`continuousCohomology k G n : Action (TopModuleCat k) G ⥤ TopModuleCat k` became the object-level
`continuousCohomology (n : ℕ) (A : TopRep k G) : TopModuleCat k`.

`CFT_clean`'s **merge base** (not this port) already followed that restructure:

| module | `port-source` | `CFT_clean` main | what changed |
|---|---:|---:|---|
| `ProfiniteCohomology/ContinuousCohomologyBasic.lean` | 214 lines | **deleted** | it *is* Mathlib's file now (79319596f) |
| `ProfiniteCohomology/Inflation.lean` | 798 lines, 42 decls | 135 lines, 7 decls | rebuilt on Mathlib #41545 (1d0cd6c82) |
| `ProfiniteCohomology/TopologicalModels.lean` | 108 lines | 78 lines | `discreteModel : Rep k G → TopRep k G` (was `→ Action (TopModuleCat k) G`); `fixedRepTop` dropped |
| `ProfiniteCohomology/FiniteLayerCocone.lean` | 151 lines | 150 lines | same declaration names, **reshaped statements** |

`FiniteLayerCocone` is the precedent that matters — `git diff` of the two versions shows the whole
rebase idiom in one file:

```
-  obj U := (continuousCohomology k (G ⧸ (U.unop : Subgroup G)) n).obj (fixedRepTop A U.unop)
+  obj U := continuousCohomology n ((relInvariantsFunctor k (U.unop : Subgroup G)).obj (discreteModel A))
-  pt := (continuousCohomology k G n).obj (discreteModel A)
+  pt := continuousCohomology n (discreteModel A)
```

i.e. **declaration names preserved, statements reshaped along the correspondence table**.
(`git show port-source:CFT/ProfiniteCohomology/FiniteLayerCocone.lean > /tmp/x; diff -u /tmp/x CFT/ProfiniteCohomology/FiniteLayerCocone.lean`)

## 2. Correspondence table (re-verified at Mathlib 8de4fb72)

| old (`port-source`, local) | new (Mathlib `8de4fb72`) |
|---|---|
| `Action (TopModuleCat k) G` | `TopRep k G` (`Continuous/TopRep.lean:31`, a *structure*) |
| `ContinuousCohomology.Iobj rep` | `TopRep.coind₁` / `ContRepresentation.coind₁` |
| `ContinuousCohomology.I k G` | `TopRep.coind₁Functor k G` (`TopRep.lean:248`) |
| `ContinuousCohomology.const` | `TopRep.coind₁ι` (`TopRep.lean:258`) |
| `MultiInd.functor k G n` (functor) | `TopRep.resolutionX X n` (**object-level**, `ContCohomology/Basic.lean:54`) |
| `MultiInd.d`, `MultiInd.complex` | `TopRep.d` (60), `TopRep.resolution` (90); shifted: `resolution'X/'d/'` (94/98/105) |
| `ContinuousCohomology.invariants k G` | `TopRep.invariantsFunctor k G` |
| `ContinuousCohomology.homogeneousCochains k G` (functor) | `TopRep.homogeneousCochains X` (object-level, 113) |
| `continuousCohomology k G n` (functor) | `continuousCohomology n X` (object-level abbrev, 131) |
| `Inflation.Ipull` | `ContRepresentation.coind₁ResMap` / `TopRep.resolutionMap` (`Functoriality.lean:50`) |
| `Inflation.pull` | `ContinuousCohomology.resolutionMap φ f` (Functoriality 50) |
| `Inflation.invRes`, `invariantsComplexPullback` | `TopRep.invariantsResMap`, `ContinuousCohomology.cochainsMap` (Functoriality 103) |
| `continuousGroupPullbackCochains` | `ContinuousCohomology.cochainsMap φ f` (103); `_comp` (121), `_id` (113) |
| `continuousGroupPullbackCochains` on homology | `ContinuousCohomology.map φ f n` (148); `map_id` (158), `map_comp` (163), `π_map` (153) |
| `fixedRepTop A U` | `(relInvariantsFunctor k U).obj (discreteModel A)` (as used by the landed `FiniteLayerCocone`) |

**The group-pullback engine that `port-source`'s 798-line `Inflation.lean` builds by hand is
upstream**: `Mathlib/.../ContCohomology/Functoriality.lean` has `resolutionMap`, `cochainsMap`,
`cocyclesMap`, `map` along `φ : H →ₜ* G` with `f : res φ X ⟶ Y`, plus the `_id` / `_comp` /
`_comp_d` / `π_map` lemmas. That is why `CFT_clean` main could delete 35 of its 42 declarations.

## 3. Blast radius (measured 2026-10-01)

`git grep -l -E "ContinuousCohomology\.(I|Iobj|const|MultiInd|invariants|homogeneousCochains)|continuousGroupPullbackCochains|fixedRepTop|\bIpull\b|\binvRes\b" port-source -- 'CFT/**/*.lean'`
→ **48 modules, 21 026 lines**. Three of them are already landed here in rebased form
(`TopologicalModels`, `Inflation`, `FiniteLayerCocone`); the remaining **45 are unported** and are
spread over ~35 open port tasks:

| module (port-source) | lines | code sites | owning task |
|---|---:|---:|---|
| `ProfiniteCohomology/ContinuousCohomologyTransport.lean` | 634 | 74 | port-profinitecohomology-l01-2-1 |
| `ProfiniteCohomology/ColimitBridge.lean` | 1752 | 71 | port-profinitecohomology-l02-1 |
| `ProfiniteCohomology/ContinuousRestriction.lean` | 424 | 39 | port-profinitecohomology-l06-1 |
| `ProfiniteCohomology/MixedTargetCocone.lean` | 1166 | 32 | port-profinitecohomology-l11-2 |
| `ProfiniteCohomology/MixedLayerRes.lean` | 467 | 21 | port-profinitecohomology-l10-2 |
| `ProfiniteCohomology/ResSylow.lean` | 751 | 18 | port-profinitecohomology-l09-2 |
| `ProfiniteCohomology/FiniteLayerResSquare.lean` | 556 | 16 | port-profinitecohomology-l07-2 |
| `ProfiniteCup/CompatPosLayerModelBridgeLayerModel.lean` | 364 | 15 | port-profinitecup-l33-1 |
| `ProfiniteCohomology/ContinuousCohomologyTransportInf.lean` | 159 | 14 | port-profinitecohomology-l02-1 |
| `ProfiniteCohomology/ContinuousInflationDelta.lean` | 383 | 10 | port-profinitecohomology-l09-1 |
| `ProfiniteCohomology/ContinuousInducedAcyclic.lean` | 670 | 10 | port-profinitecohomology-l04-1 |
| `ProfiniteCohomology/ContinuousInfResUSideColimitConjIntrinsic.lean` | 681 | 8 | port-profinitecohomology-l34-1 |
| `ProfiniteCohomology/ContinuousChangeCompat.lean` | 188 | 8 | port-profinitecohomology-l07-1 |
| `ProfiniteCohomology/MixedTargetColimitIso.lean` | 633 | 7 | port-profinitecohomology-l25-1 |
| `ProfiniteCohomology/ContinuousInfResFixedRep.lean` | 281 | 7 | port-profinitecohomology-l41-1 |
| `ProfiniteCohomology/FiniteGroupCohomology.lean` | 549 | 5 | port-profinitecohomology-l03-1 |
| … 29 further modules with 1–4 sites each | | | l03-2, l05-1, l07-3, l08-1, l10-1, l23-1, l24-1, l31-1, l32-1, l36-1, l38-1, l39-1, l40-1, l41-1, port-classformations-l08-1/l24-1, port-profinitecup-l27-2/l31-1 |

(Full list: `tasks/sources/contcohom_topterp_modules.txt`. "code sites" = matches outside obvious
comment lines; a few of the 1-site modules only mention the names in prose.)

## 4. Why the retirement map cannot carry this

`scripts/port_gate_check.py sigdiff` applies the map as a **name-for-name textual substitution**
on the `port-source` text before comparing signatures (`re.sub(r"(?<![\w.])<removed>(?![\w'])", <replacement>, src)`).
Three of the four kinds of change here are outside that mechanism:

1. **Category change in binders.** Every declaration of `ContinuousCohomologyTransport` quantifies
   over `B : Action (TopModuleCat k) Q`. `Action (TopModuleCat k) Q → TopRep k Q` is not a rename
   of one identifier (`Action` alone must not be rewritten), so no map row can express it.
2. **Functor-level → object-level.** `(continuousCohomology k G n).obj X ⇒ continuousCohomology n X`
   and `(MultiInd.functor k G n).obj X ⇒ resolutionX X n` reorder and drop arguments.
3. **Definitional reshaping.** `fixedRepTop A U ⇒ (relInvariantsFunctor k U).obj (discreteModel A)`.
4. Only a handful of rows (`ContinuousCohomology.invariants → TopRep.invariantsFunctor`,
   `ContinuousCohomology.I → TopRep.coind₁Functor`) are textually expressible — and adding *those*
   would be laundering: the two functors have different domain categories, so the rewritten
   signature would pass `sigdiff` while the statement changed. Per PORT_STANDARD §2/§5 that is
   exactly what a map row must not do.

So option (a) of the task description (**"treat the whole family as a retirement-map family"**) is
**not available**. This was already the conclusion of session 2; §1 and §3 above add the reasons
that make it structural rather than incidental.

## 5. The options, with measured costs

**(b) Rebase onto the upstream API** — reshaped statements, declaration names preserved, exactly as
`CFT_clean` main did for `FiniteLayerCocone`/`TopologicalModels`/`Inflation`.
*Cost*: 45 modules / 21 026 lines touched, but the rebase is mostly *deletion*: the 798-line
`Inflation` engine is upstream (§2), so modules whose sites are `pull`/`continuousGroupPullbackCochains`
calls shrink. The headline deliverable of `ContinuousCohomologyTransport`
(`continuousCohomologyResNatIso` / `continuousCohomologyTransport`, ~430 of its 634 lines) is, on the
upstream API, `ContinuousCohomology.map φ e.inv n` with the inverse from `map_comp`/`map_id` — the
entire `MultiInd`-tower induction (`continuousCohomologyIPull`, `…FunctorPull`, `…FunctorPull_comm`,
`…ComplexPull`, `…HomogeneousCochainsPull`, ~300 lines) disappears, and the "bridge to the
group-pullback engine" half becomes vacuous because both sides are now the same upstream `cochainsMap`.
*Spike, run in this worktree* (`lake env lean .lake/spike_transport.lean`, not committed — it cannot
land before the ruling):

* `ContinuousCohomology.map (cmh φ) e.inv n : continuousCohomology n B ⟶ continuousCohomology n A`
  for `φ : P ≃ₜ* Q`, `e : A ≅ TopRep.res (φ : P →* Q) B` **typechecks as written** (one line,
  with `cmh φ := ContinuousMonoidHom.toContinuousMonoidHom φ`). The whole `MultiInd`-tower
  induction of `port-source` (`continuousCohomologyIPull`, `…FunctorPull`, `…FunctorPull_comm`,
  `…ComplexPull`, `…HomogeneousCochainsPull`, ≈300 lines) is not needed on the upstream API.
* The coefficient round trip `res φ.symm (res φ B) ≅ B` is **6 lines** (identity `ContinuousLinearMap`,
  intertwining side goal by `simp`, `hom_inv_id`/`inv_hom_id` by `TopRep.hom_ext; rfl`) — it
  typechecks; it is the exact analogue of `port-source`'s `continuousCohomologyResRoundTrip`.
  `res φ.symm (res φ B) ⟶ B` is **not** inhabited by `𝟙` (measured: type mismatch), so the glue is
  genuinely needed, as it was before.
* What does **not** come for free: the two inverse laws. After `← ContinuousCohomology.map_comp`
  the goal is `map ((cmh φ).comp (cmh φ.symm)) (… ≫ roundTrip.hom) n = 𝟙`, and rewriting with
  `(cmh φ).comp (cmh φ.symm) = ContinuousMonoidHom.id Q` fails — the coefficient morphism's type
  depends on the group hom (`Tactic 'rewrite' failed … the target expression is not type-correct
  under the 'implicit' transparency level`). The dependent congruence this needs — the upstream
  analogue of `port-source`'s `cgpc_congr` — **is three lines and compiles** (measured):
  `theorem ccMap_congr (h : φ = ψ) (f) (g) (hfg : HEq f g) (n) : map φ f n = map ψ g n := by
  subst h; cases hfg; rfl` (the name `map_congr` is already taken at root; rename). What is still
  open in the spike is only the bookkeeping step of simplifying the coefficient composite
  `(resFunctor ψ).map e.inv ≫ (resFunctor ψ).map e.hom ≫ roundTrip.hom` underneath `map`'s
  dependent argument — `rw [← Functor.map_comp_assoc]` does not fire there, so it wants the
  `eqToHom`/`conj_eqToHom_iff_heq` route `port-source` also used.

**Update (session 4, 2026-10-02): the deliverable is written and compiles.**
`tasks/sources/drafts/ContinuousCohomologyTransport.lean` (254 lines incl. docs, verified with
`lake env lean`, no `sorry`/`set_option`/warning) contains `continuousCohomologyResRoundTrip`,
`continuousCohomologyHomogeneousCochainsPull` (+ `_hom`, `_naturality`, `_square`),
`continuousCohomologyCochainsTransport`, `continuousCohomologyResNatIso`,
`continuousCohomologyTransport` and `resSquareCoeff` — i.e. every declaration of `port-source`'s
634-line module that has a consumer elsewhere in the tree (checked by `git grep` over
`port-source`: the five `MultiInd`-tower declarations have none).  The open bookkeeping step
above is **not needed**: merging with `cochainsMap_comp` and closing with a *cochain-level*
congruence `ContinuousCohomology.cochainsMap_congr` (the continuous twin of Mathlib's
`groupCohomology.cochainsMap_congr`, landed in
`CFT/ForMathlib/RepresentationTheory/Homological/ContCohomology/Functoriality.lean` by that
session) avoids the `eqToHom`/`HEq` route entirely.  The file is *not* in `CFT/` because of the
rule-5 blocker below; it is ready to copy the moment the ruling and the allowlist exist.

Estimate for the headline deliverable of `ContinuousCohomologyTransport` on the upstream API:
**≈40–60 lines** replacing ≈430, with the second half ("bridge to the group-pullback engine",
`continuousCohomologyFunctorPull_hom_eq_pull`, `…HomogeneousCochainsPull_hom_app`) vacuous, because
both sides are then literally the same upstream `cochainsMap`. `…HomogeneousCochainsPull_square`
(group-side naturality) survives as a real statement, stated with `cochainsMap`.

*Blocker*: rule 5. `sigdiff` charges new files against `port-source`; every reshaped signature is
reported `gone`/`new`. The ruling must come with a mechanism — the cheapest is a per-file
**reshaped-subsystem allowlist** consumed by `cmd_sigdiff` (e.g. `tasks/sources/reshaped_modules.json`,
one entry per module with the reason and the correspondence-table reference), so the reviewer still
sees each reshaped statement but the gate does not block the slab. Note `cmd_sigdiff` already skips a
file with no `port-source` counterpart, so writing the deliverables under *new module names* would
silently dodge the check — that is the wrong way to get there and should be explicitly forbidden.

**(c) Re-add the Action-based stack under non-clashing names** (only `_root_.continuousCohomology`
actually clashes with Mathlib; the `ContinuousCohomology.*` namespace does not).
*Verdict after measuring: not viable.* It would preserve `port-source` statements only for modules
that never meet the landed TopRep-based code; but `discreteModel` (the entry point of the whole
profinite story, used by `DiscreteContinuousComparison`, `ColimitBridge`, `MixedTarget*`, …) is
already `TopRep`-valued at the merge base, and `ContinuousCohomologyTransport`'s second half is
stated against `Inflation.continuousGroupPullbackCochains`, which does not exist here (35 of 42
declarations of that module were deleted in main). Landing (c) therefore means re-adding ~1 000
lines duplicating a Mathlib-upstreamed theory *and* bridging it to the landed one along
`TopRep.TopRepEquivActionTop`, for 45 modules. Strictly more work than (b) and it re-creates the
duplication that main deleted.

**(d) Park the subsystem.** 45 modules / 21 026 lines never land; everything downstream of
`ColimitBridge` (the profinite colimit story and the `ClassFormations` users `InvMap`,
`CofinalH1ZeroResFormation`) goes with it.

## 6. Recommendation (worker's, for Edison)

Take **(b)**, scoped as a subsystem rather than per module:

1. Rule that for these 45 modules the statement specification is `port-source` **modulo the
   correspondence table of §2** — the same reshape main already performed on the three landed
   modules — with declaration names, hypotheses and mathematical content preserved; nothing may be
   dropped or weakened beyond what the table forces.
2. Add the gate mechanism of §5 (per-file allowlist + reviewer-visible diff), so the reshape is
   *recorded* instead of invisible.
3. Re-derive `ContinuousCohomologyTransport` and `DiscreteContinuousComparison` first (this task),
   since they are the API the other 43 consume, and re-measure: if the transport deliverable really
   collapses to `ContinuousCohomology.map`, most of the 21 026 lines shrink rather than move.

## Appendix: the spike (reproduce with `lake env lean <file>`; `.lake` is gitignored, so it is inlined here)

```lean
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

open CategoryTheory TopRep

universe u v
variable {k : Type u} {P Q : Type v} [Ring k] [TopologicalSpace k]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

noncomputable def cmh (φ : P ≃ₜ* Q) : P →ₜ* Q := ContinuousMonoidHom.toContinuousMonoidHom φ

noncomputable def roundTrip (φ : P ≃ₜ* Q) (B : TopRep k Q) :
    res ((cmh φ.symm : Q →ₜ* P) : Q →* P) (res ((cmh φ : P →ₜ* Q) : P →* Q) B) ≅ B where
  hom := ofHom ⟨ContinuousLinearMap.id k B.V, fun g => by ext x; simp [cmh]⟩
  inv := ofHom ⟨ContinuousLinearMap.id k B.V, fun g => by ext x; simp [cmh]⟩
  hom_inv_id := by apply TopRep.hom_ext; rfl
  inv_hom_id := by apply TopRep.hom_ext; rfl

theorem map_congr {R : Type v} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    {φ ψ : R →ₜ* Q} (h : φ = ψ) {X : TopRep k Q} {Y : TopRep k R}
    (f : res (φ : R →* Q) X ⟶ Y) (g : res (ψ : R →* Q) X ⟶ Y) (hfg : HEq f g) (n : ℕ) :
    ContinuousCohomology.map φ f n = ContinuousCohomology.map ψ g n := by
  subst h; cases hfg; rfl

noncomputable def transport (φ : P ≃ₜ* Q) (n : ℕ) {A : TopRep k P} {B : TopRep k Q}
    (e : A ≅ res ((cmh φ : P →ₜ* Q) : P →* Q) B) :
    continuousCohomology n B ≅ continuousCohomology n A where
  hom := ContinuousCohomology.map (cmh φ) e.inv n
  inv := ContinuousCohomology.map (cmh φ.symm)
    ((resFunctor ((cmh φ.symm : Q →ₜ* P) : Q →* P)).map e.hom ≫ (roundTrip φ B).hom) n
```

`cmh`, `roundTrip` and `ccMap_congr` compile; `transport`'s `hom` and `inv` elaborate. The only
step left open in the spike is the coefficient bookkeeping inside the two inverse laws (§5).
