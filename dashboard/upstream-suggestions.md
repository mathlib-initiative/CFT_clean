# Suggested upstream (Mathlib) changes — the L0 `respectTransparency` debt that has no *local* lever

**Status: LOCAL tracking document, not yet filed upstream.** A running list of Mathlib changes that
would let CFT_clean retire `respectTransparency` flags (and related defeq debt) which the local
`implicit_reducible` seal **cannot** reach. Maintained alongside `dashboard/g20-l0-catalogue.md` (the
§G21 L0 lever-candidate catalogue) on the held `debt/g20-build-certifiable` branch (PR #58).

**Filing policy (catalogue §7, binding).** Do **not** open a Mathlib PR from this list on spec. Each
entry must first acquire an **in-tree Mathlib beneficiary** (a Mathlib decl, not just a CFT one, that
the change improves) — a reducibility/API ask with only a downstream-project beneficiary gets deflected
by maintainers. Entries here are *candidates for design*, ranked by how much CFT L0 debt they would
unblock. Edison greenlights before anything leaves the repo.

---

## 0. What does NOT belong here — sealed locally, no upstream change needed

The §G21 breakthrough ([[implicit-reducible-lever-reach]]) is that `attribute [local implicit_reducible]
<carrier> in` on an **upstream named `def`/`abbrev`** is accepted by Lean and seals the flag, build-
certified — **no Mathlib change required**. So the following are **not** upstream asks (filing them would
be wrong); they are handled by the per-carrier reshape PRs on #58:

`Rep.quotientToInvariantsFunctor` (landed, §G21), `CharacterModule` (landed, §G22), `CategoryTheory.ihom`
(landed, §G23 — 3 sealed, 2 of the catalogue "sole" rows were DEAD easy-removals),
`groupCohomology.shortComplexH0` (landed, §G24 — 2 sealed, both sole rows LEVER-WIN),
`FiniteGrp.of` (landed, §G25 — 2 sealed, both sole rows LEVER-WIN, plain bundled-category constructor),
`groupCohomology` (landed §G26 single-carrier + §G27/§G28 multi-carrier — 2 single-carrier sole rows + 4 of its 6
multi-carrier in≤3 bundle rows sealed, all LEVER-WIN; **only 2 remain** counted debt, the `groupCohomology.functor`
/ `tateComplexFunctor`-touching ones), `isoOfQuasiIsoAt`, `HomotopyEquiv.ofIso`, `HomologicalComplex.homologyMapIso`
(landed §G28 as co-carriers in 3-carrier seals — all plain `def`s, sealable, no upstream change needed),
`Rep.ihom` (landed §G20 Cycle 6), `HomologicalComplex.single`, `Rep.barResolution` (landed §4 + §G27 multi-carrier).
The boundary is **plain `def` vs structure-projection**
— only the latter (below) needs upstream help.

---

## 1. Structure projections / bundled-structure fields — `attribute [local implicit_reducible]` is REJECTED

These are the genuinely-unreachable carriers (build-certified §G21 §3): Lean refuses the local
`implicit_reducible` attribute on a structure projection, so there is no local seal. The `.implicit`
defeq blocker is a projection field (`.X` / `.d` / `.hom` / `.op`), and the `respectTransparency` flag
is load-bearing (V2 red) — it stays as counted debt until an upstream change makes the projection
reduce at reducible/implicit transparency, or provides a reducible bridge lemma.

| carrier (Mathlib) | kind | CFT blocker example | candidate upstream change | Mathlib beneficiary |
|---|---|---|---|---|
| `HomologicalComplex.op` (+ `.X`, `.d`) | opposite-complex structure + projections | `standardCochain` → `(HomologicalComplex.op …).X` (V1 red both forms) | reducible `@[simp]` unfolding lemma for `(op K).X n` / `(op K).d` to `K.X _` / `K.d _` usable by `rfl` at reducible transparency, or a `@[reducible]` def alias | any opposite-category homology proof (broad) |
| `Functor.mapHomologicalComplex` | bundled functor on complexes | Tate/complex naturality squares | reducible accessor lemma for `(F.mapHomologicalComplex _).obj`/`.map` components | `Functor.mapHomologicalComplex` API users |
| `MonoidalClosed.pre` | bundled internal-hom precomposition | `ihom`/internal-hom naturality seams | reducible component lemma for `MonoidalClosed.pre` | monoidal-closed category users |
| `ConcreteCategory.hom` | forgetful-coercion projection | module/rep concrete-category defeqs | reducible `ConcreteCategory.hom` coercion lemma | all `ConcreteCategory` reasoning |
| `Quiver.Hom` | hom-type projection | hom-type defeq under bundled wrappers | (hard — core quiver field) likely needs a reducible wrapper, not a field change | category-theory core |
| `CategoryStruct.id` / `CategoryStruct.comp` | id/comp projections | identity/composition defeqs in long diagram chases | reducible unfolding usable at reducible transparency, or stronger `simp` normal form | category-theory core |

**Caveat (do not over-promise):** making a structure projection literally `@[reducible]` is unusual and
can destabilize unification elsewhere; the realistic ask is usually a **reducible bridge/unfolding lemma**
the proof can `rw`/`rfl` through at reducible transparency, not a reducibility change to the field itself.
Each entry needs a spot-design before filing. Site counts are per the catalogue §6 needs-frequency tail
(`HomologicalComplex.homologyFunctor` 133, `tateComplexFunctor` 112, `tateCohomologyFunctor` 105 are the
high-frequency bundled heads that recur across these projection seams) — **to be pinned per carrier**
before any upstream ask.

---

## 2. Category-law / reflexivity defeqs — no carrier to tag

V2 red (load-bearing) but the `.implicit` blocker is a `comp_id` / `id_comp` / `Eq.refl`-headed
category law, not a named carrier — `seamcheck --assume <anything>` still FAILs, and there is nothing to
seal. Example cluster: `ResCupCompat` `profiniteCup_compat_res` &c. (§G20 RT-triage pilot: LEVER-REFUTED
0/3; real block = reflexivity defeq). **Candidate upstream change:** stronger `@[simp]`/defeq normal
form for the relevant category laws so the goal closes at reducible transparency without the flag — but
this is diffuse and low-yield; likely stays counted debt. Pin the exact laws before proposing anything.

---

## 3. `groupCohomology.functor` — NOT-CLEAN-SEAL (proof over-solves)

V2 red, and `attribute [local implicit_reducible] groupCohomology.functor in` **is accepted**, but the
seal makes a downstream tactic over-solve (`groupCohomology.functor@Compat:598` → `637:7: No goals to be
solved`). Retirable locally only with per-decl proof surgery (greenlight-gated), **not** a pure one-line
seal. Carrier leverage (catalogue §5): 4 sole / 8 in≤3 / 16 total; mirror `groupHomology.functor`
projected the same (1 sole / 14 total). **Candidate upstream change:** an API shape for
`groupCohomology.functor` / `groupHomology.functor` whose stored term is defeq-clean at reducible
transparency (so the flag is unneeded without the over-solve). Needs a Mathlib beneficiary + design;
until then, per-decl proof surgery is the only local route and is held.

---

## 4. `DEFAULT-FAIL` seams — no transparency lever at all

Where default transparency *also* cannot close the defeq (`seamcheck` DEFAULT-FAIL), no reducibility
lever — local or upstream — helps; these need a genuinely different stored term. Not an upstream-
reducibility ask. Recorded here only so they are not mistaken for projection cases. (Reducibility
levers `implicit_reducible`/`local irreducible` cannot clear a DEFAULT-FAIL, see
[[intrinsic-seam-keep-flag-in-source]].)

---

## Provenance & next steps

- Source: `dashboard/g20-l0-catalogue.md` §3 (build-certified NON-sealable set) + the §G20 RT-triage
  pilot (`dashboard/g20-triage-pilot.md`) + the per-site surgery #1 finding (upstream `Rep.ihom` — now
  moot, sealed locally §G20 Cycle 6).
- **Next:** as each per-carrier reshape PR lands (CharacterModule → ihom → …), any carrier that turns
  out NON-sealable (projection / category-law / proof-brittle) gets appended here with its pinned site
  count and a concrete candidate change. Before filing ANY entry upstream, find the in-tree Mathlib
  beneficiary and get Edison's go.

<!-- links: [[implicit-reducible-lever-reach]] [[l0-actual-removal-landscape]] [[intrinsic-seam-keep-flag-in-source]] [[verify-debt-reduction-before-claiming]] -->
