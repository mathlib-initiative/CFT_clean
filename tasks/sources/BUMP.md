# BUMP.md — the Mathlib master migration cookbook

**This is the primary reference for the bump phase. Read it before diagnosing any error.**

CFT moved from **Lean v4.31.0 / Mathlib `fabf563a`** (the `v4.31.0` tag, 2026-06-15) to
**Lean v4.35.0-rc2 / Mathlib `b0df0c4b`** (master, 2026-09-20): **2326 upstream commits over three
months**, concentrated in exactly the stack CFT is built on — `RepresentationTheory`,
`Algebra.Homology`, and group (co)homology. CFT imports 245 distinct Mathlib modules, 59 of them
in that churn zone.

The dependency bump itself is **already committed**. Nobody should run `lake update`, touch
`lakefile.toml` / `lean-toolchain` / `lake-manifest.json`, or try to re-resolve anything.

## Why this file exists

There are on the order of a few dozen distinct upstream changes behind a few hundred broken
modules. Each one should be diagnosed **once** and then applied the same way everywhere. A worker
who invents a second, different translation for a change already catalogued here has made the
library less consistent, not more repaired.

So: **look here first, and follow what you find.** If the cookbook is wrong, say so in your
`final_result` summary rather than quietly diverging.

## The specification is `prebump-baseline`, not the blueprint

```bash
git show prebump-baseline:CFT/Part/Module.lean      # what the module said before the bump
git diff prebump-baseline -- CFT/Part/Module.lean   # what you have changed
```

Statements must survive the migration unchanged up to mechanical API translation. Proofs are free.
`blueprint.tex` and `skeleton.md` are *not* the specification this phase; consult them only to
understand what a declaration is for.

## Adding an entry

Do **not** edit this file directly — sixteen workers appending to one file conflict on every merge.
Write your findings to a new file `tasks/sources/bump-notes/<your-task-id>.md`, in the format
below. A consolidation task folds those notes into this file periodically.

```markdown
## `Mathlib.Old.Name` → `Mathlib.New.Name`
- **Symptom:** the error message you saw, verbatim and short.
- **Cause:** what changed upstream (cite the Mathlib declaration or file).
- **Translation:** the replacement, with a one-line before/after.
- **Seen in:** CFT/Part/Module.lean
```

## Repair order follows the import DAG

CFT's import graph is **101 levels deep** and severely funnel-shaped:

| Module | modules downstream of it |
|---|---|
| `CFT.Foundations.CochainComplex` | 1134 |
| `CFT.Foundations.ChangeOfGroup` | 1105 |
| `CFT.HomologicalAlgebra.HomologyIsoSc` | 1062 |
| `CFT.Foundations.Tate` | 1060 |
| `CFT.Foundations.StandardResolution` | 1053 |

A module cannot be meaningfully repaired before its imports are green — until then its errors are
just "unknown identifier" noise from upstream. `scripts/bump-broken/` records which state each
module is in:

- **`DIRECT`** — has its own errors. Actionable now.
- **`BLOCKED`** — only fails because something it imports fails. Not actionable; if you are
  assigned one, report `blocked` and name the upstream module.

## The catalogue

*(Populated by the recon wave and by consolidation of `tasks/sources/bump-notes/`. Entries are
grouped by upstream area. Last consolidation: `bump-final-green` session 10, 2026-09-21.)*

<!-- BEGIN CATALOGUE -->

*Consolidated 2026-09-21 by `bump-catalogue-consolidate` from the recon-wave notes
(`bump-recon-{homology-api,monoidalgebra,continuouscohomology,simp-normal-form,instances-and-misc}`
and their children). Every entry was verified by at least one green module repair at `b0df0c4b`.
Second consolidation 2026-09-21 by `bump-final-green` (session 2): folded the 16 repair-wave notes
(`bump-catalogue-consolidate-{1..7,6-1,6-1-1,6-1-3}`, `bump-final-green-{1,1-1,1-2,1-3,2}`,
`bump-recon-simp-normal-form-7`) into A.1 (verified-shapes table), B.1-B.3, D.1, D.3, D.4, E.1 and the census.*
Entries are grouped by upstream area; within an area, by frequency. Headline: the majority of the
census's errors were **one Lean-core change** (A.1), not Mathlib; the dominant Mathlib change is
**B.1** (`MonoidAlgebra` became a structure).*

### How to read a broken module (triage order)

1. Is there a `Note: The target expression is not type-correct under the `implicit` transparency
   level` under the error, or is a `rw`/`simp` pattern *visibly present* in the goal but "not
   found", or does an instance that trivially exists fail to synthesize? → **A.1**. Cheapest
   probe: add a file-wide `set_option backward.isDefEq.respectTransparency.types false` and
   `set_option backward.isDefEq.respectTransparency false`, rebuild; whatever remains is a genuine
   Mathlib change.
2. Does the error mention `MonoidAlgebra k G` vs `G →₀ k`, `Finsupp.single … expected MonoidAlgebra`,
   `Function expected at a but this term has type MonoidAlgebra`, a stuck `Module ?m`/`OfNat ?m 1`,
   or a `(deterministic) timeout at whnf` at column 0 of a `theorem`? → **B.1**.
3. `Unknown constant`/`Unknown identifier` → look it up in **D**/**E**/**F** below, then grep
   `.lake/packages/mathlib/Mathlib/`. Do not guess.
4. `no such file or directory … ContinuousCohomology/Basic.lean` or `bad import` → **C.1**.

---

## A. Lean core (v4.31.0 → v4.35.0-rc2)

### A.1 `backward.isDefEq.respectTransparency` (+ `.types`, `.instanceSearchTypes`) now default `true`
- **Symptom (any of):**
  - `Tactic rewrite failed: Did not find an occurrence of the pattern …` while the pattern is
    *visibly present* in the goal, usually followed by `Note: The target expression is not
    type-correct under the implicit transparency level … Full error: Application type mismatch:
    The argument φ has type ↑M →ₗ[k] ↑V but is expected to have type ↑((ihom M).obj V)`;
  - `Type mismatch: After simplification, term … has type @Eq ((tateComplex A).X (-1) ⟶ …) … but is
    expected to have type @Eq ((tateSC0 A).X₁ ⟶ (tateSC0 A).X₂) …` (on a `simpa using`), or two
    sides differing by `≫ 𝟙 _`;
  - `simp made no progress` / `simp only [NatTrans.comp_app, …]` silently not firing on one side;
  - `unsolved goals … ⊢ f = f ≫ 𝟙 ((homologyFunctor _ _ n).obj X)` (`Category.comp_id` no longer
    fires because the object is `F.obj X` rather than `X.homology n`);
  - `failed to synthesize instance … AddCommMonoid (↥(ModuleCat.Hom.hom (d₀₁ A)).ker ⧸ …)`,
    `Module.Finite ℤ (Shrink.{0} B)`, `Mono (singleObjCyclesSelfIso (up ℕ) 0 (K.X p)).inv`,
    `IsIso (resDiagCongr e (n + 1)).hom`, `(ComplexShape.Embedding.mk' …).IsRelIff` — an instance
    that trivially exists, on a term whose parts came from different unfoldings of one object;
  - `typeclass instance problem is stuck Category.{?u, ?v} ?m`;
  - `invalid 'calc' step, failed to synthesize Trans instance Trans Eq Eq ?m` when adjacent steps
    live in `↑F` and `F.ρ.asModule`;
  - `(deterministic) timeout at whnf` **from an `erw`** chain (see translation 6 caveat).
- **Cause:** Lean `src/Lean/Meta/ExprDefEq.lean`: `backward.isDefEq.respectTransparency`,
  `.respectTransparency.types` and `.instanceSearchTypes` flipped `false → true`. Implicit and
  instance-implicit arguments are unified at the new `.implicit` transparency (reducible +
  `@[instance_reducible]` + `@[implicit_reducible]`) instead of being bumped to `.default`; the
  type of a metavariable and the type of the term assigned to it are compared the same way. Every
  place CFT relied on a **semireducible** `def` unfolding inside an implicit argument, a binder
  type, or a rewrite motive now fails to unify. Full elaboration (`exact`, `change`, `have : T :=
  e`, term mode) still runs at `default` and is unaffected. Mathlib itself carries ≈7 000
  `set_option backward.isDefEq.respectTransparency[.types] false in` at `b0df0c4b`. The two
  options are independent; one does not imply the other.

  Defeqs CFT leaned on, all `default`-only (grep your module for these shapes):
  | defeq relied on | where seen |
  |---|---|
  | `K.sc' i j k` / `homologyFunctor.obj` / `Functor.comp.obj` / `opFunctor`,`unopFunctor` / `ProjectiveResolution.π.f 0` target | `Tate`, `ExtResolutionComparison`, `ShapiroGlueHomology`, `GroupHomologyIsoComparison` |
  | `(ComplexShape.down ℕ).symm ≡ up ℕ` (`HomologicalComplex.op` of a chain complex) | `StandardResolution` (`standardCochain`). **Not** `DualStandardComplex` — its errors were all B.1 (`basisSingleOne`), the recon's attribution was wrong |
  | `↑((Rep.ihom M).obj V) ≡ (M.V →ₗ[k] V.V)` | `IhomShortExact`, `InvariantsIhom`, `RelativeTNCoeffId`, `HomologyDualityFunctor` |
  | `Rep.res (MulEquiv.refl H) B ≡ B`, `Rep.res (e₁.trans e₂) C ≡ Rep.res e₁ (Rep.res e₂ C)` | `HomologyGroupIso`, `HomologyGroupIsoBase` |
  | `((ChainComplex.single₀ C).obj X).X 0 ≡ X` | `GroupHomologyIsoComparison` |
  | `↑(cokernel f) ≡ ↑(contShiftUp A)`; `↑(contInd A) ≡ C(G, A)` (`Rep.of`-wrapped carriers) | `ContinuousDimensionShift`, `ContinuousInducedLayerAcyclic` |
  | `K ≤ N.comap (MonoidHom.id Γ) ≡ K ≤ N`; `subgroupOf`/`OpenNormalSubgroup` coercions in `QuotientGroup.map_mk` | `NestedInvariants`, `UniversalNormLimits`, `ProfinitePSylowRetraction` |
  | `Representation.asModule ρ ≡ V` | `CompleteResolutionComparison`, `TateCohomologyZeroNat` |
  | `(barComplex k G).X 0 ≡ Rep.free k G (Fin 0 → G)` (`ChainComplex.of`), `barComplex k G ≡ (barResolution k G).complex` | `CorestrictionBar`, `HomologyRestrictionShapiroFBDelta`, `TotalComplexAssembly` |
  | `CochainComplex.of` endpoints (`contCochainComplex A`, `contCochainSubmodule`) | `ContinuousExtensionClass`, `FunctorLimit` |
  | `MultiInd.functor k P (n+2) ≡ MultiInd.functor k P (n+1) ⋙ I k P` (recursive def) | `ContinuousCohomologyTransport` |
  | `TopModuleCat` coercion `↑X.V` vs `↑X.V.toModuleCat` (see C.2) | `Inflation`, `DiscreteContinuousComparison`, `ColimitBridge` |
  | `Rep.toModuleMonoidAlgebra` unfolding in `Functor.map_preimage` | `CompleteResolutionComparison` |
  | `ChainComplex.linearYonedaObj_d` under `ModuleCat.Hom.hom (_ ≫ _)` | `CorestrictionTransfer` |
  | `AddCommGroup.toIntModule` vs `Shrink.instModule`; `Submodule.hasQuotient` vs `QuotientAddGroup.instHasQuotient` | `UniversalNorms`, `TateCohomologyZero` |
  | `standardComplex`/`xIso = Iso.refl` endpoints for `IsIso (iso).hom` | `StandardComplexGroupIso` |
  | `((ChainComplex.single₀ C).obj A).X 0 ≡ A ≡ ((CochainComplex.single₀ C).obj A).X 0` (baked into a hypothesis `hseam`); `X L K n ≡ h.chainComplex.X n` (`ConnectData.chainComplex` def field) | `ChainComplexConnectHomotopy` |
  | `colimMap α ≡ colim.map α` (`colimMap_eq` is `rfl` but `rw` no longer unfolds it) | `WhiskerEvalColim` |
  | `↑(charModuleFunctor.obj M) ≡ CharacterModule ↑M.unop` **and** its `Module` instance (`(charModuleFunctor.obj M).isModule` vs `CharacterModule.instModule`) | `HomologyDualityFunctor` |
  | `nestedObj`/`MultiInd.functor`/`homogeneousCochains` unfoldings on `discreteModel`; `↧↥(contCochainSubmodule A n)` vs `(contCochainComplex A).X n` in `@IsIso` | `ColimitBridge`, `FiniteDiscreteComparison`, `FiniteGroupCohomology`, and 8 more in that funnel |
  | `tateComplex M` (`abbrev`) vs `(tateComplexConnectData M).cochainComplex`, with differing `HasHomology` instances | `TateNegHomologyIsoSc` |
  | `↑(asProfiniteGrp X) ≡ Multiplicative X` (`asProfiniteGrp X := ProfiniteGrp.of (Multiplicative X)`, a `def`) inside a `show`; `quotientLimit X` (a `def`) vs the unfolded `ProfiniteGrp.limit` subtype in `rw [quotientLimit_pow_val]` | `ProfinitePSylowRetraction` |
  | `restIndCoeff A H ≡ C(G ⧸ H, A)` in `rw [IsLocallyConstant.iff_exists_open]`; `coindExtra` unfolding before `Functor.map_comp` | `ContinuousInducedAcyclic` |
- **Translation (proofs only; statements are never affected). Pick by symptom, in this order of
  preference:**
  1. **Instantiate the lemma explicitly** so elaboration (still at `default`) does the
     unification: `rw [ihomPrecomp_hom]` → `rw [ihomPrecomp_hom i V φ]`; `rw [Φlin_apply]` →
     `rw [Φlin_apply (N.ρ g n)]`; `simp [QuotientGroup.map_mk]` → `simp [QuotientGroup.map_mk K N
     (MonoidHom.id Γ) hKN]`; `rw [Representation.mem_invariants]` →
     `refine (Representation.mem_invariants _ _).mpr ?_` (`ρ` is explicit now; instantiating only
     `ρ` is *not* enough when `?v`'s type is the mismatch); `rw [quotientLimit_pow_val]` →
     `refine (quotientLimit_pow_val X _ m U).trans ?_` (the `?g` metavariable's type
     `quotientLimit X` vs the anonymous constructor's unfolded subtype). A chain of `rfl`-lemmas
     (`LinearMap.comp_apply`, `dualCoinvToFixed_coe`, `Rep.ihom_obj_ρ_apply`,
     `Representation.trivial_apply`) that `rw` can no longer thread through a carrier → one
     `change` to the definitional normal form + `exact congrArg φ harg`. Pin explicit arguments of a term so all
     sub-terms are elaborated against the same presentation
     (`Submodule.Quotient.equiv (normSubmodule A) (LinearMap.range S.moduleCatToCycles) …`).
  2. **Give the instance as a term**, not via search: `haveI : Module.Finite ℤ (Shrink.{0} B) :=
     Module.Finite.shrink`; `infer_instance` → `exact (resDiagCongr e (n + 1)).isIso_hom`;
     `exact IsIso.inv_eq_of_hom_inv_id h` → `exact @IsIso.inv_eq_of_hom_inv_id _ _ _ _ _
     (iso).isIso_hom _ h`. A `have : IsIso … := …` does **not** help (search still cannot match
     the `have`d type). If the instance is needed inside a *statement*, add the same `haveI` to
     the statement (`Prop`, so the statement is unchanged up to proof irrelevance).
  3. **`change` the goal** to the intended type right after the `rw` that produced a
     "not type-correct" goal (`change Mono (iso.inv ≫ cyclesMap νp 0 ≫ (D.X p).iCycles 0)`), or
     state the pointwise goal instead of rewriting a composite (`change (g).hom ((f).hom x) = …`
     instead of `rw [Rep.hom_comp]`; `change X.d j i ≫ N _ φ = …` instead of `simp only
     [ModuleCat.hom_comp, ChainComplex.linearYonedaObj_d]`; `change r (i.hom.toLinearMap m) = m`
     for a mixed `asModule` goal). Pin binder types **at the binder**, which is where the
     elaborator assigns a type: `set ybar : (contShiftUp A).V := π.hom y`;
     `rintro ⟨(f : A.V →ₗ[k] k), hf⟩`; `LinearMap.ext fun (φ : (coinvariantsRep A N).V →ₗ[k] k) => …`.
     A *later* ascription `(f : A.V →ₗ[k] k) a` on an element of `↑((Rep.ihom M).obj V)` is a
     no-op that only *checks* the defeq and leaves `f` at the `ihom` carrier — then `Function
     expected at f` because the `DFunLike` instance search runs at `instances` transparency
     (`RelativeTNCoeffId`). Conversely drop a type ascription on `set` when a later `rw [← hx]`
     fails (`UniversalNorms`). Do not `show` a goal in a form that forces re-elaboration through
     a `def`-wrapped carrier (`failed to synthesize HAdd (Additive (Multiplicative X ⧸ …))` at a
     `show` inside `map_add'`): if the field is definitional (`ofAdd_add`, `QuotientGroup.mk_mul`,
     `ofMul_mul` are all `rfl`), write `map_add' a b := rfl` (`ProfinitePSylowRetraction`).
  4. **Replace `simpa using h` / `rw`-closing-steps by a term** when the two sides differ only by a
     `default`-defeq: `(by simpa using comm)` → `(comm.trans (Category.comp_id _).symm)`;
     `rw [LinearMap.comp_apply]` as the closing step → `rfl`; a `calc` mixing `↑F` and
     `F.ρ.asModule` → `have T0 … T3` and `exact T0.trans (T1.trans (T2.trans T3))`; a chain of
     `simp only [Iso.trans_hom, …, homologyMap_comp]; exact (Category.assoc _ _ _).symm` → one
     explicit `exact ((congrArg (· ≫ γ.inv) (F.map_comp α.hom β.inv)).trans (Category.assoc _ _ _)).symm`.
     Where a categorical identity exists, use it instead of the carrier
     (`rw [ihomPrecomp, ihomPrecomp, ihomPrecomp, MonoidalClosed.pre_map, NatTrans.comp_app]; rfl`).
     When `simp only […]` leaves two sides that differ only by an `abbrev` unfolding or a
     `Prop`-valued instance (`HasHomology`) mismatch, append `; rfl` — the kernel check is still at
     `default`. When the mismatch is in an **instance** argument (`synthesized type class instance is
     not definitionally equal to expression inferred by typing rules`), explicit instantiation
     (`exact LinearMap.zero_apply φ`) does **not** help either; strip the wrappers with `simp only
     [unop_zero, ModuleCat.hom_zero, CharacterModule.dual_zero]` and finish with `rfl`.
  5. **`set_option backward.isDefEq.respectTransparency false in`** and/or
     **`set_option backward.isDefEq.respectTransparency.types false in`** on the declaration, when
     the defeq is baked into a **definition or statement** rather than a proof step (`standardCochain`
     is *defined* through `(standardComplex k G).op`; `tateSC0` through `sc'`; `barResolution`
     seams; `homogeneousCochains = … ⋙ restrictionFunctor`). This is the Mathlib-sanctioned knob.
     Placement: **above the docstring** (`set_option … in` / `/-- … -/` / `theorem`); between the
     docstring and the keyword is a parse error (`unexpected token 'set_option'; expected 'lemma'`),
     and so is placing it after a `-- blueprint.tex` comment that follows a docstring. Stack it after
     any `omit … in`. Put a one-line `-- BUMP:` comment on the first use. Convention: ≤ 4 affected
     declarations → per-declaration; many (Tate.lean had 17) → one file-wide
     `set_option backward.isDefEq.respectTransparency.types false` right after `open`, with a
     `/- BUMP … -/` comment. Per-declaration is preferred because it shows which lemmas are
     load-bearing. The option also works on `instance` and `noncomputable def` declarations; in
     the `ColimitBridge` funnel (11 modules, 25 declarations) it was the *only* edit needed. Do **not** try to "fix" `.types` failures with `erw`/`change`/`show` one site at
     a time: it produces a different proof at every site, and the option is exactly what Mathlib does.
  6. **`erw` for a single step** whose pattern is present but unifiable only at `default`
     (`rw [el, em]; erw [qm_qm, qm_qm]`; `erw [← Category.assoc, hnat, Category.assoc]`;
     `rw [Functor.map_comp]; erw [Functor.map_preimage]` — `Functor.map_preimage (F := …)` does
     **not** work; `erw [HomologicalComplex.homologyMap_comp]; rw [hc₁map, …]`). **Caveat:** `erw`
     can `whnf`-explode on heavy seams — `(deterministic) timeout at whnf` on `homologyMap_comp`
     across the bar-resolution seam and on `ihom.ev`/`tensorHomEquiv` terms — then use 4 or 5.
     One lemma per `erw` call: a combined `erw [a, b, c]` got a stuck `Module ?m` instance.

  **Verified shapes (second consolidation, 2026-09-21; every one repaired green).** Each row is a
  recurring symptom, the translation number above it maps to, and the exact script that worked.
  | shape / symptom | translation | script | seen in |
  |---|---|---|---|
  | `rw [lemma]` fails although the lemma is *fully instantiated*: the note is about an argument of the **goal** (a `have` type elaborated at `default` carries a seam such as `(𝒮.map π₁).X₂ ≡ 𝒮.X₂.X₁`). Translation 1 cannot help — the wall is in the motive, not the lemma. | 4 | `rw [cochainsMap_id_f_apply]; exact hc'` → `exact (cochainsMap_id_f_apply _ _ c').trans hc'` | `LongExactSequence` (`les_δ_δ_anticomm`) |
  | `simp only [ModuleCat.hom_add, LinearMap.add_apply]` silently no-ops on `(a ≫ b + c ≫ d).hom x` ("simp argument unused"), then a later `rw` mismatches `groupCohomology (𝒮.map π₁).X₁` vs `groupCohomology 𝒮.X₃.X₁`: the `+` took its type from the first summand. | 3+4 | `refine ((LinearMap.add_apply _ _ _).trans (congrArg₂ (· + ·) comp1 comp2)).trans ?_` then `change π X (n+2) (cocyclesMk u hu) + π X (n+2) (cocyclesMk t ht) = 0`; the old `rw [← map_add, …]` tail then works | `LongExactSequence` |
  | `rw [Rep.comp_apply]` — `Did not find … (ConcreteCategory.hom (?f ≫ ?g)) ?a` in a goal printing `Rep.Hom.hom (f ≫ w) x` (B.4: `Rep.comp_apply` is stated via the `ConcreteCategory` coercion); `rw [Rep.hom_comp]` also fails when a factor is a `set` variable in a `linearYonedaObj` carrier. | 3 | `rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]` when carriers agree (Mathlib's pattern, `Homological/Resolution.lean:367`); otherwise `change Rep.Hom.hom w (Rep.Hom.hom (corBarComponent …) (single τ (MonoidAlgebra.single (rep q) 1))) = _` | `CorestrictionResolutionMap` |
  | a CFT `@[simp]` lemma stated with the `ConcreteCategory` coercion (`rw [corResolutionMap_f]`) does not fire on a `ModuleCat.Hom.hom (….f i) w` goal when `w` is a `set` variable | 1 | `rw [corResolutionMap_f A H rep hrep i w]` | `CorestrictionResolutionMap` |
  | `QuotientGroup.map_mk'` / `map_mk` / `congr_mk` with a `subgroupOf`/`comap`/`OpenNormalSubgroup`-coerced hypothesis (`U.subgroupOf H ≤ U.subgroupOf H` expected `… ≤ Subgroup.comap H.subtype U`; `↥⊤` vs `↥(topOpenNormal).toSubgroup`) | 1 | `rw [QuotientGroup.map_mk' (N := U.subgroupOf H) U H.subtype le_rfl]`; `rw [QuotientGroup.map_mk (V.subgroupOf W) (U.subgroupOf W) (MonoidHom.id W) hle] at hmap` (one copy per distinct `x`); `rw [QuotientGroup.congr_mk (U.subgroupOf (topOpenNormal : OpenNormalSubgroup G).toSubgroup) U Subgroup.topEquiv _ (Quotient.out s)]`, with `← QuotientGroup.out_eq' s` instead of `← Quotient.out_eq' s` so the element is syntactically `QuotientGroup.mk (out s)` | `CorestrictionLimit:372`, `UniversalNormLimits:442,:721`, `NestedInvariants` |
  | `simp only [Iso.trans_hom, asIso_hom, Functor.mapIso_hom, tateComplexFunctor_map]` leaves `(asIso (relabelTate e B) ≪≫ (tateComplexFunctor k H₁).mapIso φ).hom = relabelTate e B ≫ tateComplex.map φ.hom` (all arguments "unused") outside a file carrying `.types false` | 4 | the equation is definitional: `have h1 : … := rfl` | `TateCohomologyZeroNat`, `TateNegOneNaturality` |
  | `calc` across `(tateComplex X 0) ⟶ …` vs `(inhomogeneousCochains X 0) ⟶ …` (or the degree `-1` / `inhomogeneousChains … 0` seam): `Trans Eq Eq ?m` | 4 | `have T1 T2 T3; exact T1.trans (T2.trans T3)`, spelling out the RHS of the `by rw [relabelChains_comp]` step | `TateCohomologyZeroNat`, `TateNegOneNaturality` |
  | `rw [LinearMap.range_codRestrict]` on `S.moduleCatToCycles.range` (submodule `?p` typed at `↑A` vs `↑S.X₂`) | 4 | `refine (LinearMap.range_codRestrict (LinearMap.ker (normShortComplex A).g.hom) (normShortComplex A).f.hom _).trans ?_; exact congrArg (Submodule.comap (…).subtype) (range_d₁₀_eq_coinvariantsKer A)` | `TateNegOneNaturality` |
  | a **statement** equates `ModuleCat.ofHom (Submodule.mapQ …)` (between `ModuleCat.of k (…)`) with a composite in `modifiedHomologyZero A ⟶ modifiedHomologyZero B` (a `def`); first `rw [← Iso.eq_inv_comp]` fails | 5 | per-declaration `set_option backward.isDefEq.respectTransparency false in` above the docstring (the sibling `tateCohomologyIsoOfCompatiblePair_zero_conj` carried it pre-bump); also delete the A.3 trailing `rfl` after `rw [Category.assoc, …, reassoc_of% sq3, sq4]` | `TateNegOneNaturality`, `TateNegOneCoeffNaturality` |
  | `failed to synthesize (ComplexShape.Embedding.mk' …).IsRelIff` from `instance : (embLE N).IsRelIff := by dsimp only [embLE]; infer_instance` (D.4 follow-up; Mathlib puts the option on `(embeddingUpIntLE p).IsRelIff`) | 2 | write the one-field `Prop` instance: `instance (N : ℕ) : (embLE N).IsRelIff where rel' _ _ h := h` (for a non-trivial `iff`: `(iff _ _).2 h`) | `TotalComplexQuasiIso:226` |
  | `rw [dif_neg …]` on a `dite` whose branch type is a `def`-wrapped `X 0` (`(outerTrunc1 …).X 0` vs `(stupidTrunc …).X 0`) | 3 | do not unfold the morphism; the source/target is a zero object: `exact (isZero_outerTrunc1_X_zero …).eq_of_src _ _` | `TotalComplexQuasiIso:1698` |
  | `rw [dif_neg h, comp_zero]` — `Did not find ?m ≫ 0` after the `dif_neg` produced the `0` (instance path reached only by unfolding) | 4 | `rw [dif_neg (by omega)]; exact comp_zero` (likewise `exact zero_comp`) | `TotalComplexQuasiIso:1164` |
  | `simp only [Iso.trans_hom, Iso.trans_inv]` not firing on `(a ≪≫ eqToIso _).hom` after unfolding `stupidTruncXIso`/`restrictionXIso` (middle object `(K.restriction e).X i` vs `K.X (e.f i)`) | 6 | `erw [Iso.trans_hom, Iso.trans_inv]; simp only [Category.assoc]; rfl` | `TotalComplexQuasiIso:905` |
  | `rw [cochainEquiv_apply]` fails with `ModuleCat.carrier.{u,u} ((inhomogeneousCochains _).X n)` vs `ModuleCat.carrier.{u,0} ((((restrictScalars _).mapHomologicalComplex _).obj _).X n)` | 1 | `rw [cochainEquiv_apply A H n x]` with the **element** spelled out — a bare `_` does **not** help; do this rewrite before any `Rep.tateNorm_eq` that unfolds the argument | `FiniteRepZeroModelCochain`, `FiniteRepZeroModelTate` |
  | `Shrink.{0} A.V` vs `↑(Rep.res H₀.subtype (ModelRep A))` carrier: `LinearMap.sum_apply`, `Finsupp.lsum_single`, `LinearEquiv.symm_apply_apply`, `map_zero` not firing | 1/6 | `LinearMap.sum_apply _ (fun g => (Rep.res … (ModelRep A)).ρ g) (φ.symm a)`; `exact (modelCarrierEquiv A).symm_apply_apply (F g₀)`; `exact (cochainEquiv A H j).map_zero`; one `erw [Finsupp.lsum_single]` | same two modules |
  | `simp only [tateComplex_d_ofNat, CochainComplex.of_d]` leaves `inhomogeneousCochains.d … m = inhomogeneousCochains.d … m` | 4 | append `; rfl` | `FiniteRepZeroModelTate` (4 sites) |
  | a seam baked into a **definition's type**: `completeSeam : X₀ ⟶ (dualStandardComplex k H).X 0` is *defined* as `ε ≫ μ` with `μ` landing in the `ihom` carrier; after `rw [completeSeam]` every `rw [Category.assoc]`/`[Rep.hom_comp]`/`[Iso.comp_inv_eq]`/`[Functor.map_comp]` fails | 3/4 (no option) | `change ((standardComplex k H).d 1 0 ≫ completeAugmentation k H) ≫ completeCoseam k H = 0`; `change (completeCoseam k H).hom.toLinearMap ((completeAugmentation k H).hom.toLinearMap x) = …`; `rw [Iso.comp_inv_eq]` → `refine (Iso.comp_inv_eq _).mpr ?_`; `rw [Functor.map_comp]` → `erw [Functor.map_comp]`; `rw [εToSingle₀, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]` → `rw [εToSingle₀]; exact ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _`; `convert key using 2` now leaves two `rfl` residues (`(ihom.coev _).app A = (ihom.adjunction _).unit.app A`, `(ihom _).map (λ_ A).hom = …`) → `all_goals rfl` | `CompleteResolutionSeam`, `CompleteResolutionSeamNorm`, `CompleteStandardBarComparison`, `CompleteStandardComplexContractible` |
  | `rw [Rep.standardComplex.d_apply]` with the pattern visible: `σ : Fin (n + 2) → H` vs the lemma's `Fin (n + 1 + 1) → G` (Mathlib's own `d_apply` carries `.types false`); translation 1 inside `rw` is **not** enough | 4 | `refine hrfl.trans ((Rep.standardComplex.d_apply (k := k) (G := H) (n := n) (MonoidAlgebra.single σ (1 : k))).trans ?_)` | `Cup/DiagonalBasis` (`termIso_conj_d_single`) |
  | `rw [← append_smul_apply]` (`Fin.append (h • a) (h • b) j = h • Fin.append a b j`) under a `termEntries`-indexed tuple: `Fin (termEntries ↑p + q)` vs `Fin ((p + 1) + q)` (`termEntries` is a `def`), `?j` unassignable | 4 | `refine Eq.trans ?_ (append_smul_apply h σ (h⁻¹ • τ) _); rw [smul_inv_smul]` — expect the same wherever a `Fin.append`/`Fin.cons` lemma is rewritten under `termEntries` (`Cup.DiagonalDifferential*`, `DiagonalChain*`) | `Cup/DiagonalPlusMinus` |
  | `rw [dualStandardComplex_xIso_inv_hom_apply, dualStandardComplex_d_hom_apply, …]` fails at the second lemma (`↑((dualStandardComplex k H).X n)` vs `Module.Dual k k[Fin (n+1) → H]`); `erw` on `dualStandardComplex_d_hom_apply` whnf-times-out (the `ihom`/`pre` seam) | 1/4 | compute the composite in one term step (`xIso` descriptions and `Rep.hom_comp` are `rfl`): `have key : ((xIso n).inv ≫ d n (n+1) ≫ (xIso (n+1)).hom).hom (MonoidAlgebra.single c 1) = (MonoidAlgebra.basis _ k).toDualEquiv.symm (LinearMap.comp ((MonoidAlgebra.basis _ k).toDual (MonoidAlgebra.single c 1)) (standardComplex.d k H (n+1))) := congrArg (MonoidAlgebra.basis _ k).toDualEquiv.symm (dualStandardComplex_d_hom_apply n ((xIso n).inv.hom (MonoidAlgebra.single c 1)))`, then `rw [key, LinearEquiv.symm_apply_eq, Module.Basis.toDualEquiv_apply]`; `pre_app_hom_apply'`: `rw [← ihomPrecomp_hom]; rfl` → the term `ihomPrecomp_hom i X φ` | `DualStandardComplexDifferential` |
  | plain `simp` no longer proves `d = xIso.hom ≫ (xIso.inv ≫ d ≫ xIso'.hom) ≫ xIso'.inv` on `dualStandardComplex` (simp first unfolds `d` via `dualStandardComplex_d` to `(pre _).app _`, then `Iso.hom_inv_id` fails on the `ihom` objects) | — | `simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]` (do not let simp unfold `d`) | `DualStandardComplexGroupIso` (`hd₁`/`hd₂`) |
  | `rw [Rep.hom_comp_toLinearMap, …, Rep.res_map_hom_toLinearMap]; simp only [LinearMap.comp_apply]` across a `resDualDiagCongr` composite leaves the factors under `∘ₗ`; the following `erw [dualStandardComplex_xIso_hom_hom_apply]` misses | 3+1 | one `change` to the pointwise composite, writing the `res`-transported factor as `(dualStandardComplex_xIso k G₂ 0).hom.hom` (`Rep.resMap_hom_apply` is `rfl`), then `rw [dualStandardComplex_xIso_hom_hom_apply (k := k) (H := G₂) 0 ((completeAugmentation k G₂).hom.toLinearMap)]` (`_inv_hom_apply` rewrites unannotated) | `CompleteStandardComplexGroupIso` (`relabelCompleteSeamSquare_norm_covector`) |
  | `rw [LinearMap.flip_apply, TensorProduct.curry_apply]` on `(TensorProduct.curry φ).flip 1 (MonoidAlgebra.single e 1)`: `MonoidAlgebra.single e 1 : k[Fin 1 → G]` vs the `(standardComplex k G).X 0` carrier (`((classifyingSpaceUniversalCover G).obj (op [0])).V`) | 1/4 | rewrite with the closed functional identity, proved by `ext` where the binder gets the carrier type: `have hfun : (TensorProduct.curry (completeSeamTensor k G).hom.toLinearMap).flip (1 : k) = (completeAugmentation k G).hom.toLinearMap := by ext y; rw [LinearMap.flip_apply, TensorProduct.curry_apply, completeSeamTensor_hom_tmul]; exact mul_one _` then `rw [hfun]` — or, when both lemmas are `rfl`, delete the `rw` and let the following `change` state the unfolded form | `DualStandardComplexRelabelIso` (`completeCoseam_one_eq`), `CompleteResolutionSeamNorm` (`completeSeam_functional`) |
  | `rw [Set.mem_preimage, Set.mem_singleton_iff]` on `b ∈ f ⁻¹' {⟨x (OrderDual.toDual U), _⟩}` (`ofDual (toDual U) ≡ U` is an `Equiv` application) | 4 | `refine Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (Subtype.ext ?_))` | `FlexibilityProduct:388` |
  | statement-level carrier defeq `(resOpenNormalSubgroup W V hVW).toSubgroup ≡ V.subgroupOf W` where explicit instantiation fixes the first `rw`s but the sum expansion (`(∑ g, ρ g) a`) hits the `AddCommGroup.toIntModule` vs `(invariants …).module` diamond (`Module ℤ _` is *synthesized* from `a`'s binder type) | 5 | per-declaration option before the docstring; original proof unchanged. Tried and abandoned: explicit instantiation; `have hL : ∀ b : …` generalisation (instance diamond) | `ResWLayerFixedRepBridge:191` |
  | `simpa using h` across `Subgroup.subtype` in `Representation.mem_invariants`: `((ρ.comp W.subtype) ⟨w, hw⟩) φ = φ` vs `(ρ w) φ = φ`, simp did nothing (a `letI : Module ℤ (homRep M C).V` in scope adds a second module path) | 4 | the two sides are `rfl`: `exact …` | `ProfiniteCup/HomLayerFinGen:122` |
  | file-wide option threshold, data point | 5 | `AcyclicResolution`: 17 sites in 16 declarations, all `default`-defeq seams (`sc'`, `homologyFunctor.obj`, `(barComplex k G).X 0`, `invariantsFunctor.obj`), already 20 per-declaration uses pre-bump → one file-wide `set_option backward.isDefEq.respectTransparency false` after `open`; `.types` tested separately and **not** required | `AcyclicResolution` |
- **Seen in:** essentially every categorical module; explicitly `Tate` (17 declarations,
  `.types`), `ExtResolutionComparison`, `ShapiroGlueHomology`, `ShapiroGlue` (13 of 36 errors),
  `StandardResolution`, `IhomShortExact`, `InvariantsIhom`, `GroupHomologyIsoComparison`,
  `HomologyGroupIso`, `ContinuousDimensionShift`, `NestedInvariants`, `TateCohomologyZero`,
  `UniversalNorms`, `TotalComplexAssembly`, `ShapiroIndIsoFold`, `CompleteResolutionComparison`,
  `CorestrictionBar`, `CorestrictionTransfer`, `StandardComplexGroupIso`, `Inflation`,
  `DiscreteContinuousComparison`, `ContinuousCohomologyTransport`, `FunctorLimit`,
  `ContinuousExtensionClass`, `ContinuousInducedLayerAcyclic`, `HomologyRestrictionShapiroFBDelta`.
  Repaired in the second recon wave: `ChainComplexConnectHomotopy` (statement-level, option),
  `HomologyGroupIsoBase`, `HomologyDualityFunctor`, `TateNegHomologyIsoSc`, `ColimitBridge`,
  `FiniteDiscreteComparison`, `FiniteGroupCohomology`, `Colimit`, `JointSurjectivity`,
  `RestrictionColimit`, `ContinuousRestriction`, `LayerTransportColimHomology`,
  `UContCochainLayerColim`, `ContinuousChangeCompat`, `ContinuousCochainShortExact`, `WhiskerEvalColim`.
  Third wave, option-free: `RelativeTNCoeffId`, `ProfinitePSylowRetraction`; with the option:
  `ContinuousInducedAcyclic`. Fourth wave (the DIRECT list of the first consolidation census, all
  green): `UniversalNormLimits` (+ `FlexibilityProduct`, `ResWLayerFixedRepBridge`, `HomLayerFinGen`),
  `LongExactSequence`, `TotalComplexQuasiIso`, `FiniteRepZeroModelCochain` (+ `FiniteRepZeroModelTate`),
  `TateCohomologyZeroNat` (+ `TateNegOneNaturality`, `TateNegOneCoeffNaturality`),
  `CorestrictionResolutionMap` (+ `CorestrictionLimit`, `FiniteLayerResSquare:87,:313` — option only),
  `CompleteResolutionSeam` funnel, `DualStandardComplexDifferential`, `DualStandardComplexGroupIso`,
  `AcyclicResolution` (file-wide option), `CompleteResolutionTateBridge` (6 per-declaration options),
  `CompleteStandardComplexGroupIso`, `DualStandardComplexRelabelIso`, `CompleteStandardComplexRelabelIso`,
  `Cup/DiagonalBasis`, `Cup/DiagonalDifferential`, `Cup/DiagonalPlusMinus`.

  **A.1 addenda (third consolidation, 2026-09-21; folded from 60 repair-wave notes).** No new upstream
  change — these are recurring *sub-symptoms* of the same option flip and the script that cured each.
  | sub-symptom | translation | script | seen in |
  |---|---|---|---|
  | **Third knob.** `\| zero => simp` / `\| add … => simp only [map_add, hp, hq]` in a `Coinvariants.induction_on` / `TensorProduct.induction_on` / `Finsupp.induction_linear` / `MonoidAlgebra.induction_linear` cascade stops with `⊢ (…) ((Coinvariants.mk …) 0) = 0`, even under both other options. `rw [map_zero]` fires. | 5 | `backward.isDefEq.respectTransparency.instanceSearchTypes` (default `true`, `ExprDefEq.lean:120`) makes an instance metavariable's type (`[Zero M]` of `ZeroHomClass`) be checked at `.instances`; the `0` lives at the `TensorProduct`/`Finsupp` instance, the hom's domain at the `Rep` carrier's `hV1`. File-wide `set_option backward.isDefEq.respectTransparency.instanceSearchTypes false` next to `.types false`; residual `zero` cases → `simp only [map_zero]` / `simp only [tmul_zero, map_zero]` / `simp only [Finsupp.single_zero, tmul_zero, map_zero]` (inner `zero` of `MonoidAlgebra.induction_linear` is `Finsupp.single x (0 : k[G])`, so `Finsupp.single_zero`). | `HomologyRestrictionShapiroDesc` (9 declarations) |
  | `.types false` alone vs `respectTransparency false` alone: **independent** — probe each separately and take the smaller. A pre-bump `set_option backward.isDefEq.respectTransparency true in` does **not** opt the declaration into `.types`. | 5 | `Deflation` (17 declarations) was green with `.types` alone; the plain option alone left two A.3 `No goals` at `deflation_negOne_*`. `CompleteStandardHomComplex` reshape / `restrictedTateComplex` seams (`(completeStandardHomComplex B).X i` vs `((linearYoneda …).mapHomologicalComplex (down ℤ).symm).obj (….complex.op)).X i`) need `.types false`. | `Deflation`, `CompleteStandardHomCrossConnectData`, `TateChangeOfGroup` (9 errors, `.types` alone), the whole Tate-profinite layer (`TateProfiniteZeroInvLim`, `TateProfiniteGrpLC`, `TateTransitionContinuity`, …), the ClassFormations flexibility layer, `InflationRestriction` funnel, `DeflationZeroCyclesMap` |
  | **`@[reassoc]` / `reassoc_of%` emit a left-associated lemma**: `rw [foo_assoc …]` → `Did not find … (a ≫ b) ≫ ?h` (parenthesised!) on a right-associated goal; the source `foo : a ≫ b = c` is green. The option on the *consumer* does nothing. | 5 | `@[reassoc]` normalises with `simp only [Category.assoc]` at attribute time; across a `default`-only junction (`kernel (inf …)` vs `(kerInflationFunctor H₂ n).obj …`, `discreteModel (Rep.res …)`, `restrictionONS_toSubgroup`, `TopModuleCat` objects) it silently no-ops. Put `set_option backward.isDefEq.respectTransparency false in` **on the `@[reassoc]` source lemma**. For `reassoc_of% h` in a proof: `refine congrArg (fun t => _ ≫ t) ?_` + `exact ((reassoc_of% h) _).trans ((congrArg (fun t => _ ≫ t) step).trans (Category.assoc _ _ _).symm)`, or `erw [← Category.assoc, h, Category.assoc]`. | `InflationRestrictionGroupChange` (`kerInflationFunctorChange_comp_ι`), `MixedTargetCocone`, `HomologyDoubleCosetDelta`, `CompleteResolutionTateBridgeZero`, `ContinuousInfRes*` |
  | `rw [foo]` / `unfold foo` on a **CFT `def`** → `Failed to rewrite using equation theorems for foo` (no pattern message), or `Invalid rewrite argument: … is a value of type ↑A` with the `implicit` note. | 4 | The eqn-theorem matcher runs at `implicit`; the argument's type carries a different instance/`def` presentation (`obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective …` under a body `letI`; `x : ↑A` vs binder `S.X₃`). `delta foo` (pure delta expansion), or a `rfl`-`have hdef : foo … (mk z) = <pointwise shape>` then `rw [hdef]`. | `Deflation` (`negDegSeamDiff`), `DeflationZeroCyclesMap` (`deflationTateZeroConcrete`), `ShapiroStdChangeOfGroup`, `TruncHomRelabel` |
  | `maximum recursion depth has been reached` at a `change`/`show`/`obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z` (no type-mismatch message). | 4 | One defeq check has to unfold several wrappers at once (`Hom.hom (resMap …)` under `ConcreteCategory.hom` and `Iso.symm (isoOfComponents …)`; `HomologicalComplex.comp_f` + `NatIso.mapHomologicalComplex` + `linearYoneda`; `↑S.moduleCatLeftHomologyData.H` vs `?M ⧸ ?p`). Split: peel wrappers first (`simp only [ChainComplex.single₀ObjXSelf, Iso.refl_hom]`, one fully-instantiated `erw [Rep.resMap_hom_apply (f := …) …]`), state each factor as its own `rfl` and thread by `congrArg`, or never introduce the quotient element (`apply Submodule.linearMap_qext`). | `ShapiroStdChangeOfGroup`, `CompleteStandardComplexRelabelIso`, `TateCohomologyZeroNat`, `HomologyRestrictionShapiroDesc` |
  | `(deterministic) timeout at isDefEq` / `whnf` on a **term-mode** `.trans` chain (`(congrArg F.map (foo_id A)).trans (F.map_id _)`, `(h₁.trans (congrArg … hmid)).trans (Category.comp_id _)`) across `Rep.res (MonoidHom.id G) X ≡ X` under a functor or a cokernel. | 4 | `Rep.res` is now an `abbrev` over the standalone `Rep` structure (B.4); the unifier whnf's the cokernel/functor object before it sees `ρ.comp (𝟙) ≡ ρ`. `rw [foo_id]; exact F.map_id _` (tactic mode first), or `set_option maxHeartbeats 400000 in` if the term must stay. | `InflationRestrictionGroupChange` (`invSESbChangeτ₂_id_hom`) |
  | `congr 1` on `x + ∑ … = y + ∑ …` (or on an equality of `≃ₗ` types) whose two sides present one carrier differently splits into `HEq` **type** goals (`case e_3 ⊢ (fun x ↦ ….Coinvariants) ≍ fun x ↦ ↑(… .X j)`). | 4 | `congr 1` → `refine congr_arg₂ (· + ·) ?_ ?_` (elaborates `+` once at the LHS type); a following `congr 2` → `rfl`; `refine congrArg (someEquiv B 0).symm ?_` instead of `congr 1`. | `HomologyRestrictionShapiroDesc` (`Df_comm_single`), `CorestrictionBar`, `CompleteResolutionTateBridgeNegOne` |
  | `Continuous.const_smul _` → `typeclass instance problem is stuck ContinuousConstSMul ?m …` when the goal is `Continuous (someDef h)` and `someDef … := (Fintype.card …) • g`. | 1 | pass the scalar: `.const_smul (Fintype.card (U.toSubgroup ⧸ …))`. | `DegreeZeroFlexibilityResidualLiftWellDefFibre` |
  | `inferInstanceAs (Epi (factorThruImage _))` / `failed to synthesize Limits.HasImage f` where `f` is `let`-bound (`φ.τ₁`). | 1 | instantiate `f` explicitly in the `inferInstanceAs`/`haveI`. | `InflationRestriction` |
  | `simp [LinearMap.compLeft]` no longer closes `(f.compLeft I) φ i = f (φ i)` (`map_one'`/`map_mul'` of a `Representation` built from `compLeft`). | 4 | there is no `compLeft_apply`; it is `rfl`: `ext φ i; change A.ρ (g * h) (φ i) = A.ρ g (A.ρ h (φ i)); rw [map_mul]; rfl`. | `CorestrictionResolution` (`Wρ`) |
  | `Rep.inv_hom_apply` now takes `A B` **explicitly** (`Rep/Basic.lean:133`, `variable (A B C)`): `Rep.inv_hom_apply e x` → `Application type mismatch`, and `rw [Rep.inv_hom_apply] at h` under an `id (α := Module.Dual …)` cast misses. | 1 | `Rep.inv_hom_apply _ _ e x`; under the cast, rewrite the whole term via `congrArg (fun y => id (α := …) y) (Rep.inv_hom_apply _ _ e x)`. | `DimensionShift` (`zdualLeftRegular_iso_hom_apply`) |
  | `simp only [ModuleCat.hom_comp, LinearMap.comp_apply]` leaves `Hom.hom (f ≫ g) x` unsplit; `simp only [Iso.trans_hom, …]` fires on the **outer** `≪≫` only; `simp only [Category.assoc]` / `slice_lhs` stop reassociating; `eqToHom_trans_assoc`, `colimit.ι_desc`, `kernel.lift_ι_assoc`, `Rep.hom_whiskerLeft` lemmas "unused" — all with a `def`-baked middle object (`(tateComplexFunctor k H).obj X` vs `tateComplex X`, `tateProfinite B i` vs `limit …`, `hTwoProfiniteZ G` vs `colimit …`, `ModuleCat.of ℤ (M ⧸ N)` with two `Module ℤ` instances, `les_δ` typed through `ShortComplex.X₁/X₃`). | 3/4/5 | `change` to the definitional normal form (everything in the chain is `rfl`), a morphism-level `have hcomp : f ≫ g = leg := by …; exact colimit.ι_desc _ _` then `change (f ≫ g).hom x = _; rw [hcomp]`, `Functor.map_comp` as a term instead of `rw [Functor.mapIso_trans]`, or the per-declaration option. | `TateProfiniteZeroInvLim`, `TateProfiniteTopologyLC`, `HTwoProfiniteZ`, `DimensionShiftFunctor`, `TateChangeOfGroup`, `DimensionShift`, `ContinuousInfResRecSES` |
  | `simp [QuotientGroup.quotientQuotientEquivQuotient]` after `rw [MulEquiv.symm_apply_eq]` leaves `↑h = QuotientGroup.map (V.subgroupOf H) (U.subgroupOf H) (MonoidHom.id H) _ ↑h`. | 1/4 | `exact (QuotientGroup.map_mk (V.subgroupOf H) (U.subgroupOf H) (MonoidHom.id H) _ h).symm`, or (better) the new `rfl` simp lemma `QuotientGroup.quotientQuotientEquivQuotient_symm_mk _ _ _ h` (`GroupTheory/QuotientGroup/Basic.lean:352`) as a term for the whole `have`. | `HomologyDeflationTransitionBridgeCorLayer`, `CorLayerCoeffTransport` |
  | Binder pinning beats the option for elements of `ModuleCat`/`tateComplex` carriers: `LinearMap.ext fun f => ?_` on a Hom-complex object, `intro c` before `MonoidAlgebra.single g c` (`failed to synthesize Semiring ↑(F.obj (Rep.trivial ℤ G ℤ))` because `?R` is read off `c`'s type). | 3 | `LinearMap.ext fun (f : ↑(tateComplex A).X (-1)) => ?_`, `intro (c : ℤ)`, `refine LinearMap.ext fun (c : ℤ) => ?_`. | `DimensionShift`, `TateNegModel`, `TateResCorBridge` |
  | `rw [defn, ModuleCat.comp_apply]` where the composite's codomain is a functor-object seam (`tateProfiniteπ := eqToHom … ≫ limit.π D U`, codomain `(tateCohomologyFunctor n).obj (fixedRep C U)` vs `D.obj U`); `rw [foo_apply, bar_apply, …]` chains through `Multiplicative ↥(ProfiniteGrp.of …)` carriers — the third rewrite misses although the instance is visible. Instantiating the lemma does **not** help: the wall is the **motive**. | 3/4 | `change limit.π D U (…) = limit.π F U a; rw [hcancel]`; or build the chain as explicit `Eq.trans`/`congrArg` terms (`refine (congrArg (fun y => mapLC U y) h1).trans ?_; …; exact congrArg ofAdd hkey`; the `toAdd_ofAdd` steps are `rfl`). | `TateProfiniteTopologyLC`, `TateProfiniteGrpMapLC` |
  | `rw [Equiv.apply_symm_apply]` / `[LinearEquiv.apply_symm_apply]` / `[ModuleCat.hom_inv_apply]` / `[map_zsmul]` / `[LinearMap.comp_apply]` where the element lives at `ShortComplex.X₂ ≡ …`, `kernel …`, `(invSES A).X₂ ≡ A`; `rw [Iso.comp_inv_eq]`; `rw [lemma_coe]` on an element typed at a `set`/`OrderDual`/raw-subtype presentation; `rw [CFT.Foundations.ind_ρ_apply] at h` → `function expected`. | 1/4 | apply the lemma as a term under `congrArg` and chain: `rw [nat]; exact (congrArg (fun z => (ConcreteCategory.hom F) z) (e.apply_symm_apply x)).trans hx`; `((map_zsmul f n s).symm.trans (congrArg f hst)).trans (map_zsmul f n t)`; `refine (Iso.comp_inv_eq _).mpr ?_`; instantiate the element **and** the implicit subgroups (`layerNormTransition_coe (V := OrderDual.ofDual (OrderDual.toDual V)) … _ a₀`); `exact h.symm.trans (congrArg (fun z : G => (y : (regularFpG p).V) z) (inv_mul_cancel τ))`. | `Triviality/{Criterion,PElementary,HomTensorTor}`, `InflationRestrictionDegTwo`, `RestrictedDeflationTransition`, `RelBaseVCloser`, `DegreeZeroFlexibility`, `UNDegreeZeroFlexibility` |
  | `maximum recursion depth` on `have hu : … := lemma` whose two sides are `rfl` on a *variable* but differ by `default_unique` vs `default_inhabited` under a huge `set`-bound chain-map composite (lazy delta unfolds the composite first). Option does not help; do not bump `maxRecDepth`. | 4 | factor the seam through a variable: `have hcI : ∀ c : ↑((tateComplex B).X 0), (cochainsIso₀ B).hom.hom c = c default := fun _ => rfl`, then `(hcI _).trans (lemma B φ)`; `rw [hpB x, hpB y]` → `refine (hpB _).trans (Eq.trans ?_ (hpB _).symm)`. | `TateResCorBridge` (`tateCoindStd_barShapiro_opcyclesSeam_component`) |
  | `rw [tateRes, Category.assoc]` on `(homologyMap f n ≫ iso.hom) ≫ iso'.hom` (outer `≫` records `tateCohomology A n`, inner factor `homology …`); `simp only [defn, homologyMap_comp]` splits only the outer composite across the `barResolution.complex.linearYonedaObj` vs `barComplex.linearYonedaObj` seam. | 4 | `rw [tateRes]; exact (Category.assoc _ _ _).trans bridge`; `rw [defn]; exact (homologyMap_comp _ _ _).trans (congrArg (fun m => homologyMap a 0 ≫ m) (homologyMap_comp _ _ _))`. | `TateResCorBridge` |
  | `simpa [set-vars, ModuleCat.hom_comp, ModuleCat.hom_id] using (congrArg ConcreteCategory.hom h)` → `Type mismatch: … has type True`; `simp only [Set.mem_preimage, Function.comp_apply, map_sub, …]` no-ops on `OrderDual`/carrier-seamed terms; `simp [Representation.coind]` stops at `a • ↑((funLeft …).restrict …) 1 = …`; `simp` on `(0 : X ⟶ Y).hom.toLinearMap t = 0` in `Rep` stops at `0 t = 0` (B.4: no `zero_apply` for the `IntertwiningMap` zero); `simp only [subrepUDf, Rep.liftHomOfSurj_toLinearMap]` unused. | 4 | all definitional: `exact h2`; `exact Iff.rfl` / `change ((z : Circle) : ℂ) ^ n = 1` / `rfl`; `change a • ((φ default).val) ((1 : G) * (g 0 : G)) = _; rw [one_mul]`; `rw [kernel.condition]; rfl`; `rfl` (`Rep.liftHomOfSurj_toLinearMap` is `rfl`, `Rep/Res.lean:78`). | `GeneralDegreeInclusionSquare`, `UNExactNegOneFibreSystem`, `LayerTateCompact`, `TateResCorBridge`, `HomTensorTor`, `RestrictedDeflationTransition` |
  | A.3-style: `simp only [val_succAbove, Fin.val_cast, …]` now closes `Fin` index goals outright → `No goals` at a following `split_ifs <;> omega` / `have := l.isLt`. | — | delete the trailing line. | `Cup/Properties:170`, `Cup/TateExplicitHomog:350,:507` |
  | **`Cup` funnel (fourth consolidation, from `bump-catalogue-consolidate-6-1-2-9`).** `simp only [reindexDiag, Category.assoc, eqToHom_trans, eqToHom_refl, …]` now collapses `eqToHom`s between `rfl`-equal degrees (`termEntries (0 + -1 + 1) ≡ termEntries 0`) *early*, so a later `rw [eqfree heq]` / `rw [eqToHom_termIso_inv_single …]` → `Did not find … (Rep.Hom.hom (eqToHom ⋯)) (MonoidAlgebra.single ?cc ?rr)`; what survives are `(Rep.Hom.hom (𝟙 Y)) u`, `𝟙 A ⊗ₘ 𝟙 B`, `𝟙 A ≫ 𝟙 B ≫ X.d …` at objects agreeing only at `default`, on which `Category.id_comp`/`id_tensorHom_id` in `simp only` do not fire. | 4 | drop the dead `eqfree` step; strip the identities explicitly: `have hidu : ∀ (Y : Rep k H) (u : Y), (Rep.Hom.hom (𝟙 Y)) u = u := fun _ _ => rfl; erw [hidu, hidu, hidu]` (`simp only [hidu]` may report "no progress"), `have hd : (𝟙 (X.X a) ≫ 𝟙 (X.X b) ≫ X.d i j) = X.d i j := by erw [Category.id_comp, Category.id_comp]; erw [hd]`, then `exact <base lemma> k 0 n _` (the `finCongr` relabel becomes `finCongr rfl`); for a leftover `𝟙 ⊗ₘ 𝟙`: `simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]; erw [Rep.comp_apply]; erw [Rep.comp_apply]; exact <corner lemma> (fun i => c (finCongr rfl i))`. | `Cup/DiagonalCornerBridge` (`rhsLeg2_corner_reindexDiag_termIso_inv_single`), `Cup/DiagonalNegEdgeBridge:417`; still open in the same shape: `Cup/DiagonalMixedBridge:391,:565` (`bump-catalogue-consolidate-6-1-2-9-1`) |
  | `subst hn; subst hm; simp` no longer closes a cast-congruence lemma `f = eqToHom _ ≫ f ≫ eqToHom _` → `unsolved goals ⊢ phiNonneg k H n m = phiNonneg k H n m ≫ eqToHom ⋯` (endpoints `rfl`-equal via `Nat.cast`/`Int` arithmetic, not syntactically equal at `instances`). | 4 | append `erw [eqToHom_refl, Category.comp_id]` (or `erw [eqToHom_refl, Category.id_comp, Category.comp_id]`). | `Cup/DiagonalCornerBridge` (`phiNonneg_cast`), `Cup/DiagonalMixedBridge` (`phiPlusMinus_cast`) |
  | `simp only [phiNonneg, Nat.add_zero, …]` rewrote the degree *inside* `termIso` (`↑(0+0)` → `↑0`; carrier `Fin (termEntries ↑(0+0))` is a `def`) → next `erw [termIso_zero_hom_single]` finds the pattern but `The target expression is not type-correct under the implicit transparency level`. | 4 | do not rewrite degrees; ascribe the general basis formula at the literal degree and `rw` with it: `have key : (phiNonneg k H 0 0).hom (single σ 1) = ((termIso k H ((0:ℕ):ℤ)).inv.hom …) ⊗ₜ … := phiNonneg_hom_termIso_inv_single k H 0 0 σ; rw [key, termIso_zero_inv_single, termIso_zero_inv_single]`; the back truncation `Fin.ext rfl` → `Fin.ext (Nat.zero_add _)`. | `Cup/Diagonal` (`phiNonneg_zero_zero_hom_single`) |
  | `(deterministic) timeout at isDefEq` at an element-level `erw [phiNonneg_zero_zero_hom_single]` across three `reindexDiag` `eqToHom`s (after `simp only [reindexDiag, Rep.hom_comp, …]`). | 4 | collapse the frame at the *morphism* level with the existing `reindexDiag_rfl`: `have h1 : diagonalφ k H 0 0 = phiNonneg k H 0 0 := by rw [diagonalφ_pos k H 0 0 le_rfl le_rfl]; exact reindexDiag_rfl k H (phiNonneg k H 0 0)`, then `rw [h1]; exact …` (`exact` unifies `(0:ℤ)+0`, `↑(Int.toNat 0 + Int.toNat 0)`, `↑(0+0)` at `default` instantly). | `Cup/Diagonal` (`diagonalφ_zero_zero_hom_single`) |
  | **`UNSurjectivityColumn*` / `TateLESLimitExactInput*` funnel (from `bump-catalogue-consolidate-1-1-3-1-2-1-1-1-1`).** `failed to synthesize AddCommMonoid ↥(unResidualA' A A'' j U)` inside `Rep.mkIso <\| Representation.Equiv.mk (Submodule.equivMapOfInjective …)` between `Rep.subrepresentation` objects (`def`-wrapped carrier vs `↥(layerUniversalNorms A U)`); also `rfl` failing on `↑((RV ≪≫ PV).hom w) = ↑↑(RV.hom w)`, `Iso.trans_inv` not found on `set` variables, `comm₁₂ := by aesop_cat` auto-param failing in a `CompatibleRestrictedSES'` `mk`, and every `rw` seam downstream (17 errors in 7 declarations). | 5 | one `set_option backward.isDefEq.respectTransparency.types false in` per affected declaration (above the docstring); **no proof edits at all**. `respectTransparency false` was *not* needed (tested: with both options two extra A.3 `No goals` appear at `rfl`s that `.types` alone still needs). | `UNSurjectivityColumnTransitionSquare` (7 declarations), `TateLESLimitExactInput` (2), `TateLESLimitExactInputDelta` (1), `TateLESLimitExactInputZero` (2), `UNSurjectivityColumnBoundaryConeZeroLayerTopology` (2 + one A.3 trailing `rfl`, identical to the sibling copies in `DeflationTermCompact`) |
  | `rw [unSurjColumnδFlex'_comp_inclusion_eq_tateδ, Category.assoc, ← Functor.map_comp]` → `Did not find F.map ?f ≫ F.map ?g` (pattern visible; middle object `residualRep V ≡ unResidualRepFaithful` seam). | 4 | `rw [eq]; exact (Category.assoc _ _ _).trans (congrArg (fun m => tateδ … n ≫ m) (F.map_comp _ _).symm)`. | `UNSurjectivityColumnFiniteLayerBridge` |
  | `rw [mem_tateZeroLimitSub]` (an `Iff.rfl` lemma) on `(fun W => (s.π.app _).hom x) ∈ tateZeroLimitSub A` inside a `Cone`/`IsLimit` `lift` (element typed at `(layerTateZeroDiagram A).obj _` vs `layerTateZero A _`). | 1 | `refine (mem_tateZeroLimitSub (A := A)).mpr ?_`. | `TateLESQuotZeroLimitIso` (`layerTateZeroLimitConeIsLimit`) |
  | **Fifth consolidation (session 7 of `bump-final-green`, from the `Cup.DiagonalMixedBridge` / `DiagonalNegNeg` / `CochainDescent` funnels and `DiagonalChain`).** `rw [hmid]` (an `eqToHom`-frame commutation) → `Did not find … eqToHom ?hb1 ≫ (𝟙 _ ⊗ₘ eqToHom ?he ≫ X.d …)`: the normalising `simp only` killed the `reindexDiag` back-factor cast (`b' := (-(-↑(R+2)+1)).toNat ≡ R+1` by `whnf`) via `eqToHom_refl`/`Category.id_comp`, so `teq : eqToHom ⊗ₘ eqToHom = eqToHom` never fires and the goal carries one more `(eqToHom ⊗ₘ 𝟙)` factor than pre-bump. | 4/6 | restate the frame lemma with the `.toNat` degrees **generalised** (`a' b' : ℕ`, `ha' : a' = A + 1`, `hb' : b' = R + 1`, written `X.d (-↑b') …` / `𝟙 (X.X (-↑b'))` so it is well-typed at `reducible`), prove it by `subst ha'; subst hb'; rw [eqToHom_refl, Category.id_comp, tensorHom_comp_tensorHom, …]`, and `erw [hmid ((…).toNat) ((…).toNat) (by omega) (by omega)]` with the `.toNat` expressions spelled out. When the two sides end at different `default`-defeq objects make the RHS an `eqToHom (congrArg (fun n : ℕ => X.X (-(n:ℤ))) hb'.symm)` factor, not `𝟙`. `rw [← Rep.comp_apply]` picks the **outermost** applied composite — pass the morphisms (`rw [← Rep.comp_apply (eqToHom _) (eqToHom _ ⊗ₘ 𝟙 _)]`) to merge an inner pair; count the applied factors in the new goal rather than copying the pre-bump `Rep.comp_apply` count. | `Cup/DiagonalMixedBridge` (`rhsFamily2_…:391`, `rhsFamily1_…:565`) |
  | `finCongr` across the `termEntries` seam is invisible to `simp`: `⊢ ↑((finCongr ⋯) (if ↑j < ↑i then … else …)) = if …` with `finCongr_apply`/`Fin.coe_cast` "unused" and `rfl` failing (the `Fin.val` implicit bounds differ by an un-rewritten `.toNat`). Cause: a `finCongr heq.symm` whose *source* is `Fin (termEntries (↑A+1))` sits under a binder of type `Fin (A+1+1)`. | 1 / 5 | option-free: relabel with a `finCongr` whose source is the binder type (`have heq2 : A + 1 + 1 = termEntries (…) := by rw [heq, termEntries_of_nonneg _ (by omega)]; omega`, then `phiPlusMinus_d_single k H A b hb (fun i => c (finCongr heq2 i)) r`; `key.trans` still unifies at `default`). Where the seam is spread over many index computations, per-declaration `.types false` (`.types` alone suffices; the plain option alone does **not** cure this symptom). | `Cup/DiagonalMixedBridge` (`lhs_reindexDiag_single` option-free; `rhsFamily1/2` `.types`) |
  | `rw [phiNonneg_hom_termIso_inv_single]` / `rw [eqToHom_termIso_inv_single']` on a `termEntries`-typed tuple → `Did not find` with the instance visibly present; the uninstantiated `erw` → `(deterministic) timeout at whnf` **reported at column 0 of the line after the previous declaration** (easy to misread as the preceding lemma); a `have key : <goal shape> = _ := lemma k H _ _ _` with `_` for the tuple times out the same way. | 6 | instantiate the *tuple* (with the goal's `Fin.cast` proofs spelled out) and `erw [key]`; for `eqToHom_termIso_inv_single'` give `a b h` and `erw`. Fully-instantiated `erw` is cheap; the explosion is unifying `phiNonneg ?p ?q` with mvars at `default`. `simp only [Rep.hom_id, IntertwiningMap.id_apply]; erw [eqToHom_termIso_inv_single' …]` then closes the branch outright (A.3: delete the trailing `rfl`/`omega`). | `Cup/DiagonalChainPlusMinusBoundary` (`term2_reindexDiag_boundary_termIso_inv_single`) |
  | residual `𝟙 ⊗ₘ 𝟙` frame: closing `rfl` fails with LHS `((𝟙 (X.X (↑(0+1+-1).toNat + ↑(- -1).toNat)) ⊗ₘ 𝟙 _) ≫ (X.d … ⊗ₘ 𝟙 _)).hom …`; `Category.id_comp` in the preceding `simp only` did not fire. | 6 | `simp only [MonoidalCategory.id_tensorHom_id]; erw [Category.id_comp]; rfl` (the `phiPlusMinus_cast` shape: `erw [eqToHom_refl, Category.id_comp, Category.comp_id]` after `simp`). | `Cup/DiagonalCornerBridgeRHS1`, `DiagonalChainPlusMinusBoundary` (`phiPlusMinus_arg_recast`) |
  | `convert lemma … using 1` → `Case tag `e` not found. Available tags: e'_2, e'_3`: the congruence step now discharges the leading `rfl`-residue (a `default`-defeq motive argument) itself and numbers the survivors from where the closed one left off. | — | delete the `case e => rfl` arm and renumber the other arms by one (`case e'_1 =>` → `case e'_2 =>`, `e'_2` → `e'_3`); goal contents unchanged. | `Cup/DiagonalNegNeg:531` (`diagonalφ_neg_seam_matching`) |
  | after `apply hins` (`hins : ∀ {N M} … (P : Fin (N+1)) (P' : Fin (M+1)), ↑P = ↑P' → …`) a plain `simp` leaves `⊢ ↑i = ↑i.castSucc` / `⊢ ↑pos = ↑(Fin.cast hlen pos)` / `⊢ ↑(Fin.cast ⋯ j) = ↑j`: `apply` unified `N + 1` with `a + 2` on one side and `termEntries (…) + 1` on the other, so after `val_castSucc` the residue is `@Fin.val (a+2) i = @Fin.val (termEntries …) i` whose bounds are `default`-defeq only and `simp`'s closing `rfl` (reducible) fails. | 4 | `· simp` → `· exact rfl`; where the bound really differs by a `toNat` computation on a variable keep both: `· first \| exact rfl \| simp`. | `Cup/DiagonalNegNeg` (three `apply hins` blocks) |
  | `convert Fin.append_left … using 2` now leaves `Eq` residues where it left `HEq`: `Type mismatch: congrArg c (Fin.ext rfl) … expected ((finCongr ⋯) ((finCongr ⋯) (Fin.cast ⋯ i))) = Fin.castAdd 0 ⟨↑i, hi⟩` in a `first \| omega \| exact heq_of_eq (Fin.ext rfl) \| …` chain. | — | add the `Eq` alternative `\| exact Fin.ext rfl` (keep the `HEq` one for the arms that still produce it). | `Cup/DiagonalNegNeg:670` |
  | `rw [eqToHom_termIso_inv_single' (k := k) (H := H)]` on a `negSplitFun … .1/.2` tuple: pattern visibly present, note `(negSplitFun …).1 has type Fin ((-p - 1).toNat + 1) → H but is expected to have type Fin (termEntries (-↑((-p - 1).toNat + 1))) → H` (`termEntries (-(n+1)) ≡ n + 1` is a `def` unfolding, `?c`'s type now checked at `implicit`). | 6 | `rw` → `erw`, one lemma per call (no whnf blow-up here). | `Cup/DiagonalNegNeg:651,:672` |
  | **def-sealed Shapiro core: both knobs required.** `simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]` fires on the outer `≪≫` only, leaving `(groupHomology.indIso … ≪≫ (tateNegIsoHomology (corLayerCoinvCoeff A U K) m n hmn).symm).hom`; a `rfl`-`have` for `(tateIndIso …).hom` moves the wall to `Category.assoc` on `(indIso.hom ≫ T₂.inv) ≫ T₂.hom ≫ …`. Cause: `tateIndIso := T₁ ≪≫ groupHomology.indIso … ≪≫ T₂.symm` with `T₁` landing in `homology (corLayerShapiroCoeff A U K) n` where `corLayerShapiroCoeff … := Rep.ind …` is a sealing `def` (`CoinvariantsIndCorLayer:250`) while `indIso`'s domain is the unsealed `groupHomology (Rep.ind …) n`; any lemma assigning `?α := indIso …` into a node typed at the sealed core fails the `.types` check, and explicit instantiation then hits the motive wall on the node's implicit object. | 5 | per-declaration **both** `set_option backward.isDefEq.respectTransparency false in` **and** `… .types false in` (stacked after `set_option maxHeartbeats … in`, above the docstring); proof unchanged. Neither knob alone suffices (`.types` covers the metavariable-type check, the plain knob the implicit-object comparison). Expect it wherever a `≪≫`/`≫` `def` through a *sealed* coefficient is reassociated against an unsealed Mathlib iso (`groupHomology.indIso`, `groupHomologyIsoOfCompatiblePair`). | `ProfiniteCohomology/TateCorLayerCoeffTransport` (`tate_corLayerCoeff_transport_tail`) |
  | **`.types false` alone closes a whole funnel (7 declarations, 5 modules, no proof text changed).** Three sub-shapes: (1) `simp only [CochainComplex.ConnectData.map_f]` no progress right after `refine HomologicalComplex.hom_ext _ _ fun m => ?_` on a `tateComplexIsoOfCompatiblePair` composite unfolded to `ConnectData.map`; (2) `simp only [Category.assoc, Iso.hom_inv_id_assoc, …]` leaves a presentation-iso telescope **left-associated** (`(ofHom (mapQ …) ≫ iso.hom) ≫ iso.inv ≫ …`) so `rw [reassoc_of% (…)]` reports its pattern not found — the junctions are `def`-level coefficient seams (`doublyLayeredCoeff A H ≡ fixedRep Bres W`, `restrictionONS H U ≡ (U : Subgroup G).subgroupOf H`); (3) `rw [Category.assoc]` / `[← Category.assoc, …]` → `Did not find (?f ≫ ?g) ≫ ?h` with the `implicit` note on goals from `change`/`have` joining `(tateProfiniteDiagram …).obj (restrictionONS H W)` with `tateCohomology (fixedRep … (subgroupOf …)) i`, or `deflationHomology (fixedRep … (restrictionONS H V)) …` with `groupHomologyIsoOfCompatiblePair … .inv` (also `exact (reassoc_of% hstar) _`). | 5 | per-declaration `.types false` above the docstring; works on `noncomputable def corestrictionCone … where … naturality := by` (the option covers structure-field `by` blocks). | `TateDeflationRestrictionCompat:484,:1143`, `TateRestrictionLimitPi:97`, `TateCorLayerBridgeCollapse:290`, `HomologyDeflationTransitionBridgeCorLayerFull:398,:677`, `TateCorestrictionLimitAssembly:135` |
  | `TateCohomology.isoGroupHomology` app seam: `⊢ … (isoGH.app RK).hom ≫ (isoGH.app RK).symm.hom ≫ ((tateCohomologyCoindIso RK i).symm ≪≫ isoGH.app coind).hom` after `simp only [shapiroHomologyIsoNeg, tateNegIsoHomology, tateCohomologyIsoGroupHomology, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]`; `rw [← Category.assoc, Iso.eq_comp_inv]` → `Did not find … ?f ≫ Iso.inv ?α` (`(groupHomology.functor k G n).obj A` expected `homology A n`); `rw [cancel_mono …]` not found. Cause: `tateCohomologyIsoGroupHomology A m n hmn` is *ascribed* `tateCohomology A m ≅ groupHomology A n` but its body `(TateCohomology.isoGroupHomology m n hmn).app A` has type `(tateCohomologyFunctor m).obj A ≅ (groupHomology.functor k G n).obj A` (Mathlib `TateCohomology/Basic.lean:240`, itself carrying `respectTransparency false`); `groupHomology A n` is a `def`. | 5 | `.types false` **alone**, per declaration (the plain knob is not needed; an earlier probe claiming otherwise had the option placed wrongly). | `ProfiniteCohomology/TateCorestrictionLimit` (`shapiroTateNeg_deflationTateNeg_square:765,:775,:804`, `tateCor_comp_deflation_negOne:966`) |
  | `linearYonedaObj` carrier: `rw`/`apply_fun`/`simp [liftCycles_i]` → `Application type mismatch: … has type ↑((homCochainComplex A).X p) but is expected to have type X.X p ⟶ A` (incl. `apply_fun … could not construct congruence`, a `set f := iCycles p za` not found by `rw [hf]`, `cochainCup ?D ?φ ?p ?q ?f 0` not found). Cause: `(K.linearYonedaObj k A).X p ≡ ModuleCat.of k (K.X p ⟶ A)` is `default`-only. | 5 | per-declaration `.types false` (either knob works; `.types` is narrower). **File-wide is wrong for this file**: a file-wide option *broke four previously green declarations* (`CochainDescent:610,:616` `rw [ModuleCat.comp_apply]` on `(cyclesCup ≫ homologyπ).hom (n ⊗ₜ …)`, `:723` `rw [Representation.tprod_apply]`, `:1062` `rw [IntertwiningMap.tensor_tmul]` — under the option those `rw`s unify *differently* and miss). So ≥ 6 sites in one file is **not** by itself a reason to go file-wide: probe file-wide first and keep it only if it adds no errors. | `Cup/CochainDescent` (6 decls), `Cup/HomComplexConnecting` (5), `Cup/TateConnectingCochain` (5), `Cup/DegreeZeroCModelBridge` (1), `CompleteStandardHomIsoGroupHomologyChainRepr`, `RestrictedOpHomDualityDegNegTwoChainRepr`, `HomologyRestrictionShapiroChainIdentityDegOne` (1 each), `HomologyRestrictionShapiroCoeffAlignmentDegOne` (4), `CoeffNormCoindBridge` (1), `TateDeflationRestrictionFinite` (1), `Duality/FiniteLayerCompatSquare` (2) |
  | `erw [ModuleCat.inv_hom_apply]` as the closing step leaves `⊢ (Hom.hom (homologyπ …)) x = (homologyπ …).hom' x` (raw structure field `hom'` vs the projection `Hom.hom`). | 4 | append `rfl`. | `Cup/TateNegChainRepr`, `Cup/TateNegTwoChainRepr` |
  | A.3-style: `rw [.., reassoc_of% key]` now closes the goal; `simp only [Iso.trans_hom, …, homologyFunctor_map …]` now closes the `hmn`-proof-arg `rfl` → `No goals to be solved` at a trailing `exact Category.assoc _ _ _` / `rfl`. | — | delete the trailing line. | `Cup/CochainDescent` (`cochainCup_zero_zero_aug`), `CompleteStandardHomIsoGroupHomologyChainRepr` |
  | **`DiagonalChain` (7531 lines, 83 declarations, 100+ → 0 errors; file-wide `.types false` took it from 51 to 15, the plain knob changed nothing).** `simp` collapses every `eqToHom` to `𝟙` early (Cup-funnel row above), leaving `(𝟙 Y).hom u` at objects agreeing only at `default`, which neither `simp only [hidu]` nor `erw [hidu]` strips (`erw` unfolded `phiNonneg` into its composite instead). | 3/4 | `simp only [hidt, hidt']` for the `𝟙 ⊗ₘ 𝟙` frames (`hidt : ((𝟙 Y).hom.tensor (𝟙 Z).hom) u = u := by rw [← Rep.hom_tensorHom, id_tensorHom_id]; rfl`), then `rw [eqToHom_termIso_inv_single' k H a b (by ring) c]` for the surviving `eqToHom`, then **`change`** the whole RHS to the identity-free form (elaborated at `default`), then `rw` with the face-sum helpers restated at the goal's degree spellings via `have h1' : <goal LHS with ↑P + 1, ↑P + 1 + ↑Q> = _ := h1` (`Int.add` on `Nat.cast` is `default`-defeq). A `hidu : ∀ (Y : Rep k H) (u : Y), …` fails with `Failed to infer universe levels` if unused. | `Cup/DiagonalChain` (`diagonalφ_chain_pos`) |
  | `map_sum` pushes `id ⊗ id` frames under binders where the pre-bump `erw [idtensorid_apply …]` cannot reach. | 6 | `simp only [idtensorid_apply k H]`; the final `exact neg_corner_AW_final k H c` then needs `simp only [one_smul, neg_smul] at hfin` on the lemma first. | `Cup/DiagonalChain` (`diagonalφ_chain_neg`, `p = q = -1` corner) |
  | `Finset.smul_sum` in a `simp only` now also distributes the outer `ℤ`-scalar into a sum (it did not pre-bump), so a later `rw [← Int.cast_smul_eq_zsmul (R := k), Finset.smul_sum]` finds no `?n • ?b` outside binders. | 4 | move the `ℤ → k` bridge summand-wise (after `Finset.sum_eq_zero`/`obtain`) and pull the scalar out of the front tensor factor with `← TensorProduct.smul_tmul' (r : k)` **instantiated** (uninstantiated it hits the other summand first). | `Cup/DiagonalChain` (`diagonalφ_posNeg_case_B_interior_cancel`) |
  | `set fN := … with hfN` / an explicit scalar argument `(Int.negOnePow … : k)` → `timeout at isDefEq` / `synthesize pending MVars` on `have hlem := lemma N fN fP bk s (sign_lemma N)`: the unifier re-checks the explicit `s` against the copy inside `sign_lemma`'s type (4.9 s in isolation). | 1 | pass `_` for `s` so it is read off `hsign`; `set` → `obtain ⟨fN, hfN⟩ : ∃ fN, fN = … := ⟨_, rfl⟩` avoids abstracting the goal (harmless, kept). | `Cup/DiagonalChain` (`negPos_AW_interior_term1_tRegion_cancel`) |
  | `refine (lemma k H (-1 + 0) (by norm_num) c).trans ?_` → `maximum recursion depth` where the goal's `reindexDiag … (phiNegPos k H (Int.toNat 0) (-(-1 + 0)).toNat)` differs from the lemma's `phiNegPos k H 0 1` only by numeral evaluation. | 3 | `conv in (reindexDiag k H _ _ _ (phiNegPos k H (Int.toNat 0) (-(-1 + 0)).toNat)) => change reindexDiag k H (by norm_num) (by norm_num) (by norm_num) (phiNegPos k H 0 1)` first, then the original `.trans`. `rw [lemma]` does **not** work (codomain degrees `-(↑0) - ↑1` vs `-1` are `default`-only). | `Cup/DiagonalChain` (`diagonalφ_chain_negPos`) |
  | In-session one-knob F.2 flips of the `DiagonalChain` wave (data points): `Cup.TateBase` 21 errors, `TateAssocShiftRight` 5 (incl. a `calc` `Trans` failure), `TateDualShiftBridge` 3 — **file-wide `.types false` only**, no `Finsupp` in the files; `Cup.TateNegCupCochainICycles` 10 — B.1 sed + file-wide `.types` (the `(X).X (Int.negSucc n) = (dualStandardComplex).X n` seam under `obtain rfl : heq = rfl; simp`, and `Fin (termEntries 0)` vs `Fin 1` motives); `Cup.TateNegTwoDiagonalValue` 3 — B.1 sed only; `ProfiniteCup.LayerDualColumn` 1 (`rw [← hfun …]` across `set`-variable carriers) — per-declaration `.types`. `respectTransparency false` was needed nowhere in that wave. | 5 | — | see row |
  | **Sixth consolidation (session 8 of `bump-final-green`, from `bump-final-green-13-1/-13-2/-13-2-1/-13-3` and `bump-catalogue-consolidate-6-1-2-9-3-2-1-1`).** `simp [hinv, …]` reports `This simp argument is unused: hinv` and leaves `⊢ ρ (g 0) (negSeamPullback ⋯ ⟨Coinvariants.mk A.ρ x, ⋯⟩) + -negSeamPullback ⋯ ⟨…⟩ = 0`, where `hinv` was stated with `((Rep.coinvariantsMk k G).app A).hom x`. Cause: `simp` now normalises `((coinvariantsMk k G).app A).hom x` to `Representation.Coinvariants.mk A.ρ x` *inside* the argument (the two are `default`-defeq only), so the local hypothesis no longer matches syntactically. | 4 | drop `hinv` from the simp set and close at `default`: `simp [inhomogeneousCochains.d, …]; exact (sub_eq_add_neg _ _).symm.trans (sub_eq_zero.mpr hinv)`. | `Cup/TateExplicit:4452` (`shiftDownPairingLeft` `p = -1` cocycle lemma) |
  | `Finset.sum_subtype _ (fun τ => by simp) f` → `unsolved goals ⊢ τ ∈ {τ \| (fun i ↦ ↑(τ i)) = t} ↔ (fun i ↦ ↑(τ i)) = t` (the `{τ \| …}` is the `Finset.filter … univ` delaborator). Cause: `simp` first rewrites `QuotientGroup.mk' U (τ i)` to `↑(τ i)` inside the filter predicate; the `DecidablePred` stored in the `Finset.filter` is then only `default`-defeq to one for the rewritten predicate and `Finset.mem_filter` no longer unifies at `implicit`. | 4 | fire the membership lemmas first: `(fun τ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])`. | `ProfiniteCup/DeflationFiberSum` (`deflFiberSumRaw_insertNth_alternating` `stepA`, `xOfZ_deflZ_eq_deflFiberSum_xOfZ` `hRHS`, `deflTransfer_reduce`) |
  | `failed to synthesize IsIso ((tateCohomologyFunctor (i + 2)).map (λ_ A).hom)` as the last `inferInstance` argument of a nested `IsIso.comp_isIso'` chain ending in an `eqToHom` seam. | 2 | give the instance as a term: `Functor.map_isIso (CFT.Foundations.tateCohomologyFunctor (i + 2)) (λ_ A).hom`. | `Cyclic/Periodicity` (`isIso_deltaSqCoeff`) |
  | `rw [d₁₂_hom_apply]` on a `def`-wrapped `Rep` (`SplittingModule C c`) → `Did not find (Hom.hom (d₁₂ ?A)) ?f ?g` with the `implicit`-transparency note; the next line was already a `change` to the unfolded form. | — | delete the `rw` (`d₁₂_hom_apply` is a `simps!` `rfl` lemma); the `change` does the work. | `TateNakayama/SplittingModule` (`splittingModule_splits_gamma`) |
  | `erw [Category.assoc]` (a no-op-ish reshuffle pre-bump, after `rw […, reassoc_of% (… .degree_zero …)]` had already right-associated the goal) now *unfolds* a CFT `def` (`invariantsCup := a ≫ b ≫ c`) to find `(?f ≫ ?g) ≫ ?h`, so the next `erw [reassoc_of% (invariantsCup_relabelH0_naturality …)]` reports `Did not find … (relabelH0 e A ⊗ₘ relabelH0 e B) ≫ invariantsCup … ≫ ?h` with the unfolded `(H0Iso.hom ⊗ₘ H0Iso.hom) ≫ (ofHom (lift (invariantsBilin …)) ≫ H0Iso.inv)` visible. | — | delete the dead `erw [Category.assoc]`; the following `erw` chain then closes the goal and the trailing `rfl` becomes an A.3 `No goals` — delete it too. | `Cup/TateGroupIso` (`tateCupOfRelabel_isTateCup`, `degree_zero`) |
  | `@[reassoc]` lemma left-associated across `Rep.res q M ≡ (Rep.resFunctor q).obj M` (known row, new site): `rw [kerInfShiftKerPcatFunctorChange_comp_ι_assoc q H₂ H₁ h M m]` → `Did not find (… ≫ kernel.ι (kerInfShiftPcat (Rep.res q M) H₂ m)) ≫ ?h` on a goal whose RHS reads `… ≫ kernel.ι (kerInfShiftPcat ((Rep.resFunctor q).obj M) H₂ m) ≫ …`. | 4 | consumer side, no edit to the green source module: `erw [← Category.assoc (kerInfShiftKerPcatFunctorChange q H₂ H₁ h M m), kerInfShiftKerPcatFunctorChange_comp_ι q H₂ H₁ h M m]; simp only [Category.assoc]`. | `ProfiniteCohomology/ContinuousInfResRecSES` (`kerInfShiftKerPcatFunctorChange_naturality`) |
  | `simp only [val_succAbove_eq, Fin.val_cast, Fin.val_zero]` rewrites the `ite` *condition* `↑s < ↑(0 : Fin _)` to `↑s < 0` but leaves the `Decidable` instance as `(↑s).decLt ↑0`, so a following `split_ifs <;> omega` introduces `h : ↑s < 0` and cannot rewrite the `if` (omega sees the `ite` as an atom). | 4 | add `Nat.not_lt_zero, if_false` to the same `simp only` (the `reduceIte` simproc closes the `if` regardless of the instance) and drop `split_ifs`; elsewhere the same `simp only` now closes the goal outright → delete the trailing `split_ifs <;> omega` (A.3). | `Cup/DiagonalChain` |
  | `Nat.pos_of_mul_pos_left (by rwa [Nat.mul_comm] at hpos)` → `Type mismatch: The rewritten hypothesis hpos has type 0 < H.index * Nat.card ↥H but is expected to have type 0 < ?m * H.index`. `Nat.pos_of_mul_pos_left : 0 < a * b → 0 < b` is unchanged; the detour through `Nat.mul_comm` relied on `rwa` unifying against a metavariable-headed goal at `default`. | — | `exact Nat.pos_of_mul_pos_left hpos` with `hpos : 0 < Nat.card H * H.index` directly. | `TateNakayama/ClassModule:174` |
  | **Scratch-file pitfall.** `maxSynthPendingDepth = 3` (lakefile `leanOptions`) *changes elaboration*: a scratch file run with plain `lake env lean` passed where `lake build` failed (a `map_smul` simp step fired in one and not the other). | — | always `lake env lean -DmaxSynthPendingDepth=3 …` for scratch checks. | `Cup/DiagonalChain` |
  | **One-knob F.2 flips of the `TateExplicit` / `Periodicity` / `Cup`-tail waves (data points, `.types false` file-wide after the first `open`, no other edit unless noted).** `Cup.TateExplicit` (16867 lines, 300 declarations): B.1 sed on 9 `Finsupp.single` sites (`mixedPosIso`/`mixedDomainIso` `k[Fin n → G]` carriers, 7 statement-level) took 101 (capped) → 100+ still; the file-wide `.types` option then took it to 7 (five A.3 trailing `rfl`, one `hinv` desync above); the plain knob was not needed. `TateNakayama.Duality` (3962 lines) 23 → 1 (an A.3 `curry_smul` `rfl`); the plain knob probed and **not** needed (with both, six extra A.3 `No goals`). `ProfiniteCup/TateNegOnePresentation` 3 (`rw` seams on `sc'`/`ShortComplex` cycles), `DeflationTateNegBridge` 2, `DeflationTateNeg` 1 (`rw [happ]` pattern `(Hom.hom d ∘ₗ Hom.hom iso.hom) x` vs the goal's `(ConcreteCategory.hom d) ((ConcreteCategory.hom iso.hom) x)`), `ClassFormations/UNSurjColumnResidualLayerTateH0` 1, `Cup.GradedCommShift` 5, `Cup.TateGroupIso` 3 (+ the `erw [Category.assoc]` row), `ProfiniteCohomology.CupColimit` 1, `Cup/Functorial` 5, `ClassFormations/AStationaryLeg` 1 (`failed to synthesize instance`), sixteen `ProfiniteCohomology/ContinuousInfRes*`/`LayerTransport*`/`MixedTargetColimitIso`/`ClosedSubgroupColimit`/`ContinuousInflationRestriction` modules 1–9 each (`ContinuousInfResUSideColimitConj` 9, `ContinuousInfResExact` 8); `LayerTransportColimitHomologyIdentify` needed three A.3 trailing `rfl` deleted after `rw [colimMap_eq, …, Functor.map_comp]`; `ContinuousInfResRecSES` (5) and `ContinuousInfResShiftLayerLeft` (3) were D.1/D.2 (now done, see D.1) + the `@[reassoc]` seam above. `ProfiniteCup.DeflationFiberSum` (18 errors) needed **no** option — B.1 only. | 5 | | |
  | **Seventh consolidation (session 9 of `bump-final-green`, from `bump-final-green-16`, `-16-1`…`-16-8`, `-16-6-1`, `-17`: the `ProfiniteCup.Basic` funnel, `TateLES`/`TateLESBoundaryZeroSnake`, `FiniteReciprocity`, `TopologicalPairing`, the `ClassFormations` deflation/Nakayama–Tate frontier, `CompatDefl*`).** `rw [tateIso_eqToHom_collapse …]` → `Did not find (iso b).hom ((eqToHom ⋯).hom ((eqToHom ⋯).hom ((iso a).inv ?Z)))`; the goal already reads `(iso ((↑m+↑n).toNat)).hom ((iso (m+n)).inv …)` with the degree `eqToHom`s gone. Cause: `groupCohomology M (m+n) = groupCohomology M ((↑m+↑n).toNat)` is `refl` for `simp`'s `eqToHom_refl`, so the collapse lemma's pattern never appears. | 4 | cancel the envelope directly at `default`: `have hcol : ∀ Z, (iso ((↑m+↑n).toNat)).hom.hom ((iso (m+n)).inv.hom Z) = Z := fun Z => ModuleCat.hom_inv_apply (iso (m+n)) Z; erw [hcol]`; the following `simp only […, finiteLayerCup_apply]` leaves syntactically equal sides → `rfl`; the pre-bump `congr 1 / unfold / show / exact` tail is dead (A.3). | `ProfiniteCup/Basic` (`profiniteLayerCupPos_apply`) |
  | `simp only [eqToHom_refl, Category.id_comp] at H` collapses a `whnf`-equal degree cast (`(-1 : ℤ) + 1` vs `0`) and leaves a `𝟙 (tateProfinite A' 0) ≫ (f : tateProfinite A' (-1+1) ⟶ …)` that `Category.id_comp` cannot strip at `implicit`; the next `rw [Category.assoc, tateProfiniteMap_eqToHom_deg …] at H` misses. Per-declaration `.types false` does **not** cure it. | 4 | re-read `H` at the literal degree and strip there: `have H2 : tateδZero … ≫ (𝟙 (tateProfinite A' 0) ≫ tateProfiniteMap A' A i 0) = 0 := H; rwa [Category.id_comp] at H2` (replaces the `rw … at H; have H2 := congrArg (· ≫ eqToHom …) H; simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, zero_comp] using H2` block). | `ClassFormations/TateLESBoundaryZeroSnakeCoeffCompZero` (`tateδZero_comp_tateProfiniteMap_zero`) |
  | `rw [hL]; simp` no longer strips a degree `eqToHom`/`𝟙` frame (`X ↑n` vs `X ↑((↑n).toNat)`): `unsolved goals ⊢ f = eqToHom ⋯ ≫ f` or `⊢ f = 𝟙 _ ≫ f`. | 4 | `simp; erw [eqToHom_refl, Category.id_comp]` for the first shape, `simp; erw [Category.id_comp]` for the second. | `ProfiniteCup/CompatPosLayerDatumBridge` |
  | `rw [F.residualNormTransitionMap_coe]` on an anonymous-constructor witness → `Did not find ↑((F.residualNormTransitionMap ?h) ?x)` (note `⟨c, ⋯⟩ : ↥(F.sub V)` expected `↑(F.residualRep V)`). | 1 | `exact (F.residualNormTransitionMap_coe hVU ⟨c, F.layerUniversalNorms_le V hc⟩).trans hca`. | `ClassFormations/FlexibilityResidualNormImageFactor`, `FlexibilityResidualLimitComparison` |
  | `simp only [Function.comp_apply]` → `simp made no progress` on the `(tateComplex …).X (-(m+2)) ≡ (Fin (m+1) → G⧸U) →₀ M` seam right before `exact (…_neg_one_pow_smul_eq_zsmul … (x g)).symm`. | — | delete the `simp only`; `exact` closes at `default`. | `ClassFormations/ResidualNormImageHomologyCompact`, `UNResidualLayerCompact`, `WholeLayerCompact` |
  | `failed to synthesize ∀ (j : OpenNormalSubgroup G), Finite ((D ⋙ forget (ModuleCat ℤ)).obj j)` then `rcases failed: x✝ : ?m is not an inductive datatype` at `(D ⋙ forget (ModuleCat.{0} ℤ)).eval_section_surjective_of_surjective …`, with `haveI : ∀ U, Finite (D.obj U)` in scope. Cause: the `∀ j, Finite (F.obj j)` instance arguments of `Functor.eval_section_surjective_of_surjective` (`Mathlib/CategoryTheory/CofilteredSystem.lean:306`) are matched at `instances` transparency, where `(D ⋙ forget _).obj U` is not `↑(D.obj U)`. | 2 | add the `haveI`s in the searched-for shape: `haveI : ∀ U, Finite ((D ⋙ forget (ModuleCat.{0} ℤ)).obj U) := fun U => finite_tateProfiniteLayer A U 0; haveI : ∀ U, Nonempty ((D ⋙ forget (ModuleCat.{0} ℤ)).obj U) := fun U => ⟨0⟩`. | `ProfiniteCohomology/TateLES` (`tateProfiniteπ_zero_surjective`) |
  | `rw [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomp; exact hcomp` → `Did not find … ModuleCat.Hom.hom (?f ≫ ?g)` on `hcomp := congrArg (fun m => m.hom c) hc` (middle object a `def`-wrapped cokernel carrier). | 4 | delete the `rw`; `(f ≫ g).hom c = g.hom (f.hom c)` is `rfl` at `default`, so `exact hcomp` closes directly. | `ClassFormations/TateLESBoundaryZeroSnake` (`unSnakeTargetTransition_cokernelπ`), `TateLESBoundaryZeroSnakeExactInput` |
  | `rw [LinearMap.map_smul, …×4]` after `simp only [… ModuleCat.hom_smul, LinearMap.smul_apply …]` → `Did not find ?fₗ (?c • ?x)` on a goal already reading `(-1) ^ _ • ι (iso E) = (-1) ^ _ • ι' (iso' (eqToHom _ E))`: the `simp only` now pulls the scalar through more `ModuleCat.Hom.hom` layers, so a fixed `rw` count over-shoots. | 4 | `simp only [LinearMap.map_smul]` (count-agnostic); the following `congr 1` closes as before. | `ProfiniteCup/CompatDeltaBothPosDisc` (3 sites, `m = 2` branches) |
  | `simp [nsmulPrimaryEndo]` leaves `⊢ ↑((((nsmulAddMonoidHom m).comp (primaryComponent Q p).subtype).codRestrict (primaryComponent Q p) ⋯) x) = m • ↑x`: `AddMonoidHom.codRestrict_apply` (`@[simps apply]`, keyed on a `SubmonoidClass` instance) no longer matches the `AddSubgroup Q` instance path at `implicit`. | 4 | the coercion equation is definitional: `:= by simp [nsmulPrimaryEndo]` → `:= rfl`. | `ClassFormations/TateProfiniteZeroPadicBridge` (`nsmulPrimaryEndo_coe`) |
  | `rw [step, iso.inv_hom_id_apply]` where `step` was stated with `.inv.hom` → `Did not find (ConcreteCategory.hom iso.hom) ((ConcreteCategory.hom iso.inv) ?x)` on a goal printing `(ConcreteCategory.hom iso.hom) ((ModuleCat.Hom.hom iso.inv) …)` — the two spellings of one coercion no longer unify inside `rw`. | 4 | close by term: `rw [step]; exact iso.inv_hom_id_apply _`; for a `set`-variable iso `have hFY : F.inv.hom (F.hom.hom cF) = cF := F.hom_inv_id_apply cF` replaces `rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.hom_inv_id]; simp`. | `ClassFormations/TateProfiniteZeroPadicBridge` (`tateProfinite_zero_addEquiv_invLim_naturality`), `ProfiniteCup/CompatPosLayerModelBridgeLayerModel` |
  | `Module.Finite.shrink` (at `Shrink.instModule`) vs the statement's `AddCommGroup.toIntModule (Shrink M)` instance path (`Application type mismatch … Module.Finite.shrink` with the `implicit` note); after `.types false` the inner `show … from by rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply]` still leaves `a ⊗ₜ 1 = a ⊗ₜ 1` (instance-path residue). | 5+4 | per-declaration `.types false`, then append `; rfl`. | `ClassFormations/TateProfiniteSeamZeroDeltaBridgeCompat` (`tensorPadic_equiv_invLim_padic'_tmul_one_coe`) |
  | `homRepApply A C f a := DFunLike.coe (F := homRepLM A C) f a` presents an element of `↑((Rep.ihom A).obj C)` at the `hV2`-pinned linear-map type (`default`-defeq only): `typeclass instance problem is stuck AddCommMonoid ?m` at a `refine Finset.sum_congr rfl …` after `simp only [homRepApply, map_sum, map_zsmul]` (both flagged unused); `rw [← LinearMap.smul_apply]` → `Did not find ?a • ?f ?x` on `(n • f) x = n • f x` for `f : ↑(homRep X Y)`. | 5 | per-declaration `.types false`; proof text unchanged (explicit `rw [map_sum (G := homRepLM A C) …]` fires but leaves a goal "not type-correct under `implicit`" for the next `simp` — the seam is baked into the `def`). | `Duality/TopologicalPairing` (`homRep_continuous_sigmaMap`), `Duality/HomRepPrimeToPTorsion` (`hApp_nsmul`), `Duality/DualPreContinuity` (`isContinuousFixedMap_pre`) |
  | `A ⟹ C` (`MonoidalClosed.ihom`) vs `(Rep.ihom A).obj C` / `homRep A C` in a `rw` motive: `rw [profiniteLayerCupPos_apply]`, `rw [groupCohomology.map_id_comp]`, `rw [cupHPairing_apply]`, `rw [tateCup_explicit_pos]` → `Did not find …` with the note `Cup.evalPairing A C has type ((A ⟹ C) ⊗ A ⟶ C) but is expected to have type (homRep A C ⊗ A ⟶ C)`. **Neither knob helps**; `erw [cupHPairing_apply]` → `timeout at whnf` (translation-6 caveat). | 1 | instantiate the lemma fully, element arguments included: `cupHPairing_apply ((Rep.ihom X).obj Y) X Y (evalPairing X Y) (1:ℤ).toNat (1:ℤ).toNat (… x) y`, `tateCup_explicit_pos ((Rep.ihom X).obj Y) X Y (evalPairing X Y) 1 1`, `groupCohomology.map_id_comp (tensorHom (homFixedRepIso A C U htriv).hom (𝟙 _)) (evalPairing …) _`. A closing `rfl` left as `I.hom (I.inv z) = z'` across `groupCohomology C n` vs `(functor k G n).obj C` → `exact (ModuleCat.hom_inv_apply _ _).symm`. | `Duality/FiniteLayerCupTNAgreement` (`profiniteLayerCupPos_apply_eq_cupHPairing`, `_eq_tateCup`) — no option needed after the instantiation |
  | `rw [profiniteLayerCup]` / `rw [deflLayerClass]` → `Failed to rewrite using equation theorems` (argument `evalPairing A C` typed at `A ⟹ C`; known row). | 5 | per-declaration `.types false` cures it here (no `delta` needed). | `Duality/FiniteLayerCupTNAgreementNonpos`, `ProfiniteCup/CompatPosLayerModelBridgeLayerModel` |
  | `simp only [kerQuotEquiv, QuotientGroup.quotientKerEquivOfSurjective, QuotientGroup.quotientKerEquivOfRightInverse, MulEquiv.coe_mk, Equiv.coe_fn_mk, QuotientGroup.kerLift_mk]` → `unsolved goals ⊢ { toFun := ⇑(QuotientGroup.kerLift π), invFun := QuotientGroup.mk ∘ Exists.choose ⋯, … } ↑x = π x` (`Equiv.coe_fn_mk`, `kerLift_mk` unused): after `MulEquiv.coe_mk` the applied `Equiv.mk` literal's `DFunLike.coe` instance path no longer matches `Equiv.coe_fn_mk` at `implicit`. `quotientKerEquivOfRightInverse` (`Mathlib/GroupTheory/QuotientGroup/Basic.lean:141`) is unchanged. | 4 | the equation is `rfl`: replace the whole `simp only` by the term `QuotientGroup.kerLift_mk π x` (works as a `lemma` body and inside `fun x => …` in a `def`). | `ClassFormations/FiniteNakayamaTatePontryaginNat` (`finiteHeartADeflation`, `kerQuotEquiv_mk`) |
  | `rw [ModuleCat.ihom_map_apply]` on an `ihom`-object element at a `tateCohomology` carrier → `Did not find … (ConcreteCategory.hom ((ihom ?M).map ?f)) ?g`, note `(sc ((tateComplexFunctor ℤ G).obj A) (2 - i)).homologyData.left.2.isAddCommGroup` expected `AddCommGroup ↑(tateCohomology A (2 - i))`. | 5 | per-declaration `.types false` above the docstring; proof unchanged. | `ClassFormations/FiniteNakayamaTatePontryaginNat` (`nakayamaTateDualIso_toAddEquiv_apply`) |
  | `dsimp only [tateCohomologyIsoOfCompatiblePair]; simp only [Functor.mapIso_hom]` → `simp made no progress`, note `tateComplexIsoOfCompatiblePair e φ.symm : tateComplex C₂ ≅ tateComplex C₁` expected at `(tateComplexFunctor ℤ G₂).obj C₂ ≅ (tateComplexFunctor ℤ G₁).obj C₁` (`tateComplex X ≡ (tateComplexFunctor k G).obj X` seam, known row). | 5 | per-declaration `.types false`. | `FiniteReciprocity/NaturalityGroupIso` (`tateH0ToTateZero_naturality_groupIso`) |
  | Third knob (`instanceSearchTypes`, known row): `| zero => simp` in a `TensorProduct.induction_on` on a `Rep.resMap … ⊗ₘ …` composite → `unsolved goals case zero ⊢ ((Hom.hom (cupCoeff …)).comp (Hom.hom (Rep.resMap ↑e (gA ⊗ₘ gB)))) 0 = (Hom.hom (cupCoeff …)) 0`. | 4 | `| zero => simp only [map_zero]` (no option). | `FiniteReciprocity/NaturalityGroupIso` (`res_map_tensorHom_comp_cupCoeff`) |
  | `rw [groupHomology.single_mem_cycles₁_iff]` on `Finsupp.single σ (1 : ℤ) ∈ cycles₁ S.X₃` → `Did not find … (groupHomology.cycles₁ ?A) (Finsupp.single ?g ?a)`, note `The argument 1 has type ℤ but is expected to have type ↑TateNakayama.splittingSes1.X₃` (`X₃ = Rep.trivial ℤ G ℤ`, `def`-wrapped). | 1 | instantiate `A` **and** ascribe the element at the carrier: `refine (groupHomology.single_mem_cycles₁_iff (A := (splittingSes1 (G := G)).X₃) σ ((1 : ℤ) : (Rep.trivial ℤ G ℤ).V)).mpr ?_` (a bare `σ 1` gets `failed to synthesize OfNat ↑splittingSes1.X₃ 1` even under file-wide `.types false`). | `FiniteReciprocity/Explicit` (`singleOneCycle`) |
  | `convert h using 2` no longer leaves a `funext` layer on a `Neg`/`smul` of `ModuleCat` morphisms: `Tactic apply failed: could not unify the conclusion of @funext ?f = ?g with the goal -f = (-1) ^ (-1).natAbs • f`. | — (A.3) | delete the `funext x` line; the `apply ModuleCat.hom_ext; ext v; simp only [ModuleCat.hom_neg, ModuleCat.hom_smul, …]; rw [show ((-1:ℤ)^((-1:ℤ).natAbs)) = -1 by norm_num, neg_one_smul]` tail is unchanged. The `•` is `ModuleCat.instSMulHom`, not a `Module ℤ (X ⟶ Y)` instance — `rw [neg_one_smul]` at the morphism level cannot unify; go through `hom_ext`. | `FiniteReciprocity/Explicit` (`alpha_cup_delta_middle`) |
  | `erw [hstep1]` with a right-nested composite goal: `Did not find A ≫ B ≫ C` in `(A ≫ B ≫ C ≫ D ≫ E) ≫ F`; `.types false` does not help. `erw [reassoc_of% hstep1]` gets past it, but the subsequent `simp only [Category.assoc]` stops reassociating across the `(… ≫ iso.inv) ≫ iso.hom ≫ …` block and the `erw`s unfold `(tateCohomologyIsoGroupCohomology … 2).hom` into `restrictionHomologyIso.symm.hom ≫ homologyMapIso.hom`, so the closing `exact congrArg … hgc` mismatches. | 4 (open) | not landed — `bump-final-green-16-7-1`; suggested: state the target composite in normal form as a `have` and close with term-mode `Category.assoc`/`Iso.inv_hom_id_assoc`, or `change` back to the un-unfolded iso before the closing `exact`. | `ClassFormations/CofinalLayerHomTNNonposStepBCodomain:131` |
  | `rw [← cochainCup_comp_target]` → `Did not find cochainCup ?D ?pairing ?p ?q ?u ?g ≫ ?ψ` on `cochainCup (D.relabel e) ((Rep.resFunctor e.toMonoidHom).map pairing) p q … ≫ (botLayerCoeffFwdIso C).hom = …`; also `rw [MonoidalCategory.tensorHom_comp_tensorHom]` / `rw [hcancel]` misses on `R.map (λ_ _).hom` typed at `R.obj (𝟙_ ⊗ 𝟙_)` vs `Rep.trivial k G₁ k ⊗ Rep.trivial k G₁ k`. Cause: `(Rep.resFunctor e).obj (A ⊗ B)` vs `(Rep.resFunctor e).obj A ⊗ (Rep.resFunctor e).obj B` agree only at `default`. | 5 | file-wide `.types false` after the first `open`; no proof change; three A.3 trailing closers (`rfl`, `rfl`, `exact Category.assoc _ _ _`) then deleted in `CompatDeflLayerBotRelabel`. | `ProfiniteCup/CompatDeflLayerBotRelabel:803,:882`, `CompatDeflLayerBothProfinite:316,:518,:522,:533`, `CompatDeflLayerBothProfiniteNegOne:381,:385,:396` |
  | `simp only [Category.assoc]; erw [hFin]; rfl` → `No goals to be solved` at the `rfl` (A.3, new site). | — | delete the `rfl`. | `ClassFormations/TateSurjInflationDelta` (`tateSurjInflation_comp_tateδ`) |
  | **Seams of the `ClassFormations` reciprocity / Pontryagin / deflation / Nakayama–Tate frontier (all per-declaration or file-wide `.types false`, no proof text changed; for the post-migration opt-out cleanup):** `Foundations.tateCohomology Zrep 2` vs `_root_.tateCohomology (Rep.res H.subtype Zrep) ↑2` (private `compZ` over `tateCohomologyIsoGroupCohomology`; `rw [hy] at hx` miss, `rw [tnTargetDual_toLinearEquiv_symm_apply]` miss with a `CharacterModule` instance-path mismatch `Int.instSemiring` vs `Int.instRing.toSemiring`) — `FiniteReciprocity/Naturality` (`compZ_tateCor_compZ_symm`, `tnTargetDual_dual_tateCor_eq_verLinear`); `tnZeroDual … .hom ≫ …` `calc` across `Rep.res H.subtype (Zrep G) = Zrep ↥H` / `ihom` (`Trans Eq Eq ?m` failure) — `naturality_cor_square`; `reciprocityDelta U K ≡ Subgroup.map (QuotientGroup.mk' U) K` (`rw [recDomainTransport_hom_coe, …]`, `rw [← groupCohomology.map_comp]`, `simp only [ModuleCat.hom_comp, LinearMap.comp_apply]` no progress) — `ClassFormations/ReciprocityDomainBridge`, `ReciprocityInflGamma`; `(tateProfiniteDiagram A j hj).obj U ≡ (tateCohomologyFunctor j).obj (fixedRep …)`, `(finiteLayerSystem A n).obj U ≡ groupCohomology (fixedRep …) n`, `(aDescCocone …).pt ≡ circleModule`, `↑↧(Additive (PontryaginDual …))` (`rw [MulEquiv.apply_symm_apply]`, `rw [Iso.trans_hom]`, `erw [eqToHom_hom_eqToHom_hom_gen']`, `rw […Comparison_ι_apply]` misses) — `LayerHomTNPosPerU`, `CofinalLayerHomTNPos`, `HomLayerReductionEquivNat`, `CofinalHomLayerReductionEquivNat`, `PontryaginColimitLimitGeneral`, `PontryaginLimitColimit`; `nakayamaTateDualIso`, `tateδ`, `homReducedQuot`, `tateCohomologyFunctor` carriers (`(AddMonoidHom.comp ?g ?f) ?x`, `(ModuleCat.Hom.hom (tateδ ⋯ p)) a`, `(MulEquiv.trans ?e₁ ?e₂) ?m`, `(QuotientGroup.map …).ker` misses) — 30 one-knob flips: `DeflationCupProjection*`, `FiniteNakayamaTatePontryaginNat*`, `CofinalLayerHomTNNonpos*`, `NakayamaTateNonpos*`, `ResidualNTAsideTransport`, `Duality/FiniteLayerPairingReconcile*`, `FiniteReciprocity/NakayamaPairingGroupIso`, `ProfiniteCup/UNSurjHypProvider` (per-declaration where ≤ 3 declarations hit, file-wide before `namespace` otherwise: 26 modules). | 5 | `set_option backward.isDefEq.respectTransparency.types false` (`in` per declaration, stacked *before* `open scoped Classical in` where present). | see left |
  | `linearYonedaObj` carrier row, `ProfiniteCup.CompatDeltaBothPosDiscStage2*` funnel (known row, 11 declarations across 5 modules; every local private copy of `homCochainComplex_X_eqToHom_apply'` — `subst h; simp` leaving `u = 𝟙 _ ≫ u` — needs it; `rw [iCycles_cyclesMk']`, `rw [ModuleCat.comp_apply]` on `homologyπ (toCycles …)`, `rw [hval]` after a `show` at `(dualStandardComplex ℤ H).X N ⟶ A`, `Failed to rewrite using equation theorems for deflLayerClass`, `rw [← LinearMap.comp_apply]` on `F.inv.hom (F.hom.hom cF)` for a `set`-bound `forgetHomologyNatIso` component, `rw [Category.assoc]` on `(eqToHom _ ≫ descendContCochainMorphism …) ≫ fixedRepMap …`). Expect the same shape in every remaining `ProfiniteCup.CompatDelta*` module carrying a local copy of that helper. | 5 | per-declaration `.types false` above the docstring (after any `open scoped Classical in`); `.types` alone sufficed at every site; the file-wide probe on `Stage2Pass` was also clean (B.1 sed alone left 5 errors in 4 declarations). | `CompatDeltaBothPosDiscStage2Pass` (4), `…Stage2PassNegOne` (2), `…Stage2PosConn` (2), `…Stage2AhatConn` (1), `CompatPosLayerModelBridgeLayerModel` (2) |
  | **One-knob F.2 flips of the `ProfiniteCup.Basic` / `TateLES` / `TateLESBoundaryZeroSnake` / `ProfiniteCup.Compat` / Duality waves (data points, `.types false`, no proof edit unless noted).** Per-declaration: `RestrictionNaturality` 1, `CorestrictionNaturality` 2, `TatePosLayerCoproj` 2, `FlexibilityUNCarrierBridge` 4, `TateDeltaDeflationZeroOne` 1, `UNCarrierHomologyCompact` 6, `LayerEvalPairingAssembly` 2, `NegOneUNBridgeRepresentative` 1, `ResidualNormImageChainsTermLimit` 1, `ResidualUNInclusionLayerCompact` 5, `TateLayerDeltaSquare` 1, `CompatPosLayerModelBridgeInf` 1, `FlexibilityEpiFibreSystem` 1, `InvMap` 1, `GenuineHomFixedRepIso` 1, `TateLESBoundaryPeel` 1, `TateLESBoundaryZeroSnakeSourceTopology` 4 (+ C.3 rename), `TateLESBoundaryZeroSnakeTargetTopology` 2, `TateProfiniteZeroSnakeTargetProjection` 1, `TateLESUNResidualQuotZeroTermIso` 2 (one `calc` `Trans`), `TateLESBoundaryPeelZero` 1, `TateLESBoundaryZeroSnakeDeltaContinuity` 1, `TateLESCompositeZero` 2, `TateLESBoundaryZeroSnakeMixedTargetReconcile` 1, `TateLESBoundaryZeroSnakeExactInput` 2 (the three `haveI : Epi/IsIso/Mono … := by dsimp only [φ]; infer_instance` failures were cured by `.types` alone), `TateLESLimitExactInputZeroA''` 3, `TateLESStatement` 3 (`noncomputable def` isos, incl. a `rfl` on two `flexibilityDiagram (-1) _` differing only in the `≤` certificate), `TateLESThreadSourceClass` 1, `TateLESBoundaryZeroSnakeExactCoeffSquare` 1, `TateLESBoundaryZeroSnakeExact` 1, `TateLESExactA'` 1, `TateDeltaZeroConcrete` 4 (+ E.8 import; file-wide also cured all 10 incl. a `convert! … using 1` `Type mismatch … expected Prop`), `TateDeltaZeroConcreteGen` 2, `TateDeltaZeroBoundaryPMap` 1, `TateDeltaZeroBoundaryPMapGen` 1, `TateProfiniteSeamZeroDeltaLayerIndep` 1 (`reassoc_of% hcol` left-associated across `(finiteLayerSystem A' 1).obj (op L)`), `Duality.FiniteLayerCupNegMap` (`rw [ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]`), `Duality.HomRepLayerPPartInflNaturality` (`rw [groupCohomology.functor_map]` after `rw [inflationMap]`). File-wide: `ProfiniteCup.Basic` (6 → 1, the `eqToHom_refl` row above), `Cup.FunctorialTate` (13 → 1 A.3), `TateNakayama.Theorem` (37 → 27; rest B.1/D.3/E.5), `TateConnecting` (14 → 2 E.8), `TateLES` (1952 lines, 19 → 9: six `rw` misses, `simp` no progress, a `calc` `Trans` failure and the column-0 `whnf` timeout / `(kernel) unknown constant …_exact₁_w_pos` cascade — the census guessed B.1 for the timeout, it was A.1; rest 4 A.3 `rfl` deletions + the two `TateLES` rows), `TateSeamH1System` 6 (three `calc` `Trans`, two `rw`, one `simp`), `CompatDeltaBothPosDiscStage2NegFactor` 3, `CompatPosLayerModelBridgeLayerModel` 2, `CompatDeltaBothPosDiscSeamZeroRepr` 2, `…Stage2AhatConn` 1, `…Stage2NegFactorNegOne` 1, `…Stage2PassNegOne` 4 (incl. `⊢ u = 𝟙 ((completeStandardComplex ℤ H).X a) ≫ u`), `…Stage2PosConn` 2, `…SeamZeroReprAt` 2, `…SeamStage2aPass` 3, `Compat` (5144 lines, 9 errors: rw seams, `simp` no progress, two `calc` `Trans`), `CompatDeltaFstLCCore` 2, `CompatEvalDeltaDivisibleSeamLC` 5, `ResCupCompat` 4, `CompatEvalDeltaDivisiblePosLC` 2, `ProfiniteCohomology.SeamPSylowForward` 3, `CompatDeltaBothPosDisc` 3 (+ the `map_smul` row), `FiniteReciprocity.Explicit` (3029 lines; after B.1/D.3 23 → 7 with `.types`, the plain knob alone left 5; residue 5 A.3 + the two `Explicit` rows), `CompatDeflLayerBotRelabel`/`BothProfinite`/`BothProfiniteNegOne` (+ 3 A.3). `HomStationaryLeg`: translation 2 (`(Functor.Final.colimitIso …).isIso_hom` as a term). `TensorSes`, `NakayamaMap`, `FunctorialTate`: A.3 trailing closers. **The plain `respectTransparency false` knob was needed nowhere in this whole wave.** Knob-placement pitfalls: after a `-- blueprint.tex …` comment that follows the docstring the option is a parse error (`unexpected token 'set_option'; expected 'lemma'`) — put it above the docstring; a helper script that walks up to the first blank line lands *inside* a docstring containing a blank line (the option is then silently docstring text) — walk up to the `/--` line. | 5 | — | see left |
  | **Seventh consolidation, merge-race addendum (from `bump-final-green-16-7-1/-3/-4`).** `erw [hstep1]` on a 3-factor `≫` chain inside a `def`-sealed iso composite (`cofinalCodomainCollapseIso`): `Did not find A ≫ B ≫ C` in `(A ≫ B ≫ C ≫ D ≫ E) ≫ F`, note `Iso (groupCohomology (fixedRep …) n)` expected `Iso ((finiteLayerSystem … n).obj (op U))`; without an option the preceding `simp only [defn, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc]` reports those lemmas **unused** and leaves the `(X.symm ≪≫ eqToIso _ ≪≫ Y.symm).inv ≫ (Z ≪≫ W.symm).hom` shape. | 5+4 | per-declaration **plain** `set_option backward.isDefEq.respectTransparency false in` (`.types` not needed, `.types` alone insufficient — tested both ways; the only plain-knob site of this whole wave) lets the `simp only` normalise everything but the outermost `≫`; then `erw [hstep1]` → `erw [reassoc_of% hstep1]`. The rest (`rw [← cancel_mono …]`, `simp only [Category.assoc]`, `erw [hI]`, `simp only [Iso.inv_hom_id_assoc]`, closing `congrArg … hgc`) goes through unchanged under the plain knob (under `.types` alone the block stays parenthesised). | `ClassFormations/CofinalLayerHomTNNonposStepBCodomain` (`cofinalCodomainCollapseIso_eq_relabel_collapseQ`) |
  | `simp only [ModuleCat.comp_apply] at natApp` → `simp made no progress`, where `natApp := ConcreteCategory.congr_hom ((TateCohomology.isoGroupCohomology 1).inv.naturality f) x`: the composite's middle object is `(groupCohomology.functor ℤ _ 1).obj M` on one side and `(tateCohomologyFunctor ↑1).obj M` on the other. | 6 | `erw [ModuleCat.comp_apply, ModuleCat.comp_apply] at natApp` (one per applied composite; the following `simp only [groupCohomology.functor_map]; exact natApp.symm` unchanged). Per-declaration `.types false` (after the `omit … in`) also cures it. | `Duality/FiniteLayerDegOneCharCoord` (`homFixedLayerTransport_eq`) |
  | `erw [CategoryTheory.Iso.inv_hom_id_apply]` right after a plain `simp` → `Did not find … (Iso.hom ?self) ((Iso.inv ?self) ?x)`: `simp` now also collapses the `(iso).inv ≫ (iso).hom` pair (with the `eqToHom` seam). | — (A.3) | delete the `erw`; the following `simp only [hcoceq]; rfl` closes unchanged. | `Duality/FiniteLayerCupCochainZeroHomology:150` (`finiteLayerCupCochainMapZero_H2π`) |
  | One-knob `.types false` per declaration, Duality finite-layer / θ-ladder funnel (element typed at a `def`-wrapped carrier: `↑z : ↑(finiteLayerSc A C V (-1)).X₂` vs the `(Fin 0 → G⧸V) →₀ …` carrier under `rw [Finsupp.sum_fintype …]`; `z : ↥(finiteLayerCycles A C V (-1))` vs `moduleCatLeftHomologyData.K` under `rw [ShortComplex.moduleCatCyclesIso_inv_{iCycles,π}_apply]`; `xU : (finiteLayerSystem …).obj (op U)` vs `groupCohomology (fixedRep …) i.toNat` under `rw [← hpi]`; `cupHat : tateProfinite … (0 + 1) ⊗ …` vs degree `1` under `rw [AddEquiv.apply_symm_apply]`; `thetaLeZeroPrimaryMap` through `Function.comp` under `rw [Function.comp_apply]`). Landing `Duality.TopologicalDual` (one knob) built 20 Duality modules outright and flipped 3 DIRECT, each a one-knob fix. | 5 | option above the docstring, no proof text changed. | `Duality/FiniteLayerCupNegOne` (`finiteLayerCupCochainNegOne_mem_cocycles`, `negOneSrcClass_eq_tateNegOneClass`), `TopologicalDual` (`thetaGeTwo_value_continuous`), `TateLESDeltaRungOneSquare` (2), `TateLESDeltaRungPosSquare` (1), `PPrimaryReductionCapstone` (2) |
  | **Eighth consolidation (session 10 of `bump-final-green`, from `bump-final-green-18/-20/-22`: the last `ClassFormations` / `Duality` frontier).** `rw [tateDual_apply]` → `Did not find ((tateDual ?f) ?χ) ?x` on a goal visibly containing `((tateDual (ModuleCat.Hom.hom (tateProfiniteMap F A V.π (2 - i))).toAddMonoidHom) (V.thetaA x)) y'`; `simp only [tateDual_apply, …] at h` unused then `Type mismatch` at `exact h`; `simp made no progress` with `Application type mismatch … @AddMonoidHom (↑(tateProfinite SA.X₃ (2 - i))) … expected @AddMonoidHom (TateDisc SA.X₃ (2 - i)) …`; `(ModuleCat.Hom.hom (𝟙 (tateProfinite A (2 - b)))) α` left unsimplified for `α : TateDisc A (2 - b)`. Cause: `CFT.Duality.TateDisc M j : Type := ↥(tateProfinite M j)` (`Duality/TopologicalDual`) is a `def`; `tateDual` (`Duality/DualExactRow`) is typed over it while the maps fed in are `(tateProfiniteMap …).hom.toAddMonoidHom` over `↑(tateProfinite _ _)`. | 5 | per-declaration `.types false` above the docstring (stacked before `open MonoidalCategory in` / `open scoped Classical in`); no proof text changed at any of the 8 sites. Landing the first two flipped `GeneralBijectivityLadder` then `GeneralBijectivityNonposPrimarySquares` DIRECT (F.2), each knob-only; `TerminalSegmentCorrected`, `GeneralBijectivityRows`, `GeneralBijectivityNonpos`, `GeneralBijectivityNonposPrimary` built outright. | `ClassFormations/TateLESFiveLemmaPackage` (`thetaFunctorialitySquare_iota`, `_j`), `ClassFormations/TateLESDeltaRung` (`thetaDeltaLadderRung`), `Duality/GeneralBijectivityLadder` (`ladderThetaA_deltaDegreeBridge`, `ladderSquare2`), `Duality/GeneralBijectivityNonposPrimarySquares` (`ladderSquareJNonposPrimary`, `ladderSquareIotaNonposPrimary`, `ladderSquare2NonposPrimary`) |
  | `rw [AddMonoidHom.comp_apply]` → `Did not find (AddMonoidHom.comp ?g ?f) ?x` in `(AddMonoidHom.comp c (QuotientAddGroup.mk' H)) y = 0`, note `c has type CharacterModule (P ⧸ H) but is expected to have type P ⧸ H →+ AddCircle 1`. Cause: `CharacterModule A := A →+ AddCircle (1 : ℚ)` is a `def` (`Mathlib/Algebra/Module/CharacterModule.lean:44`); a `(c : (P ⧸ H) →+ AddCircle 1)` ascription inside `set g := … with hg` is a no-op, so the motive sees the `def` carrier at `implicit`. | 6 | `rw [QModZd.ofHom_apply, hg, AddMonoidHom.comp_apply, hmk]` → `rw [QModZd.ofHom_apply, hg]; erw [AddMonoidHom.comp_apply]; rw [hmk]`; no option needed. | `Duality/PrimaryComponentOneIso` (`finite_of_discreteDual`) |
  | `rw [dualSC_g, pre_app_eq_precompIH, Rep.epi_iff_surjective]` → `Did not find @Epi (Rep ?k ?G) _ ?X ?Y ?f` in `@Epi _ _ (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃ (precompIH SA.f C)`; note `precompIH SA.f C : (ihom SA.X₂).obj C ⟶ (ihom SA.X₁).obj C` expected at `(Cup.dualSC SA C).X₂ ⟶ (Cup.dualSC SA C).X₃`: rewriting the morphism leaves the `Epi` goal's object arguments at the `def`-wrapped `dualSC` fields. | 3 | split the `rw` and `change Epi (precompIH SA.f C)` before `rw [Rep.epi_iff_surjective]`. | `Duality/GeneralBijectivityPosDualSES` (`dualSC_shortExact_of_pDivisible`) |
  | `simp only […, LinearEquiv.ofLinear_apply, CharacterModule.dual_apply]` **silently** leaves `(LinearEquiv.ofLinearMap (CharacterModule.dual ↑e.symm) (CharacterModule.dual ↑e) ⋯ ⋯) (…) z` unreduced (no deprecation warning — the lemma never fires), so a following `congr 1` peels `z` off both sides and the next `show … z = … z` fails (`pattern … is not definitionally equal to target AddMonoidHom.comp … = (LinearEquiv.ofLinearMap …) (…)`). Cause: E.2's `LinearEquiv.ofLinear` is now a deprecated `abbrev` for `ofLinearMap` and `CharacterModule.congr` (`CharacterModule.lean:109`) is *defined* through `.ofLinearMap`, so once unfolded the head symbol is `ofLinearMap` and the `+typeChanged` `ofLinear_apply` no longer matches. | 4 (+5) | `LinearEquiv.ofLinear_apply` → `LinearEquiv.coe_ofLinearMap` (`@[simp low] ⇑(ofLinearMap f g h₁ h₂) = ⇑f`) in the simp set; `CharacterModule.dual_apply` then reduces the rest. The same `simp only` also needed per-declaration `.types false` for `AddMonoidHom.coe_comp` / `CharacterModule.dual_apply` to fire across the `CharacterModule` carrier. **E.2 is not warnings-only when the deprecated lemma sits in a `simp only` set.** | `ClassFormations/ReciprocityNakayama:157` (`layerPontryaginDualMulEquiv_eq_cofinalCodomainBridge`) |
  | A.3 trailing `rfl` (:80) + `erw [Rep.hom_inv_leftUnitor]` miss because the preceding `simp only [Rep.hom_comp, …]` no longer splits `Hom.hom (f ≫ g ≫ h) a` across the `A ⟹ C` / `(Rep.ihom A).obj C` seam (:154) + `tateCohomologyFunctor 0 .map` vs `tateCohomology` carrier `Application type mismatch` on `hz` (:248). | A.3 + 5 | delete the `rfl`; one per-declaration `.types false` on `tateCohMap_fixedRepMap_tateZeroπ_eq_domainEvalSrc` cleared both remaining errors; plain knob not needed. | `ClassFormations/CofinalLayerHomTNNonposStepC` |
  | **Ninth consolidation (session 11 of `bump-final-green`, from `bump-final-green-23`: the last `Duality` funnel, library green).** `convert hb using 1` against `Function.Bijective (hDeg ▸ f)` with `hDeg : (2 - 0 : ℤ) = 2` now leaves a homogeneous `Eq` residual: `Type mismatch: coeHEq hDeg ?m has type ⇑(hDeg ▸ ?m) ≍ ⇑?m but is expected to have type ⇑(hDeg ▸ Vone.ladderThetaRZero) = ⇑(thetaLeZeroPrimaryMap … 0 …)` (on the sibling `first` cascade the reported error is the last alternative's `typeclass instance problem is stuck AddCommGroup ?m`). Cause: `convert`/`congr!` now recognises `TateDisc X 2` and `TateDisc X (2 - 0)` as defeq (`Int` literal arithmetic) and emits `Eq` for the coercions where pre-bump it emitted `HEq`, so the pre-bump `exact coeHEq hDeg _` (an `HEq` lemma) no longer types. | 4 | keep the old alternatives and append `\| exact eq_of_heq (coeHEq hDeg _)` to the `first` cascade (elaboration at `default` accepts the common type): `first \| (exact congrArg …) \| exact coeHEq hDeg _` → `… \| exact coeHEq hDeg _ \| exact eq_of_heq (coeHEq hDeg _)`. | `Duality/GeneralBijectivityOnePrimaryAssembly` (`thetaOnePrimaryMap_bijective`, `bij₁`/`bij₂`) |
  | `simp only [eqToHom_refl, Category.id_comp]` turns a degree-recast `eqToHom` into `𝟙` at the *other* degree: `rw [comp_eqToHom_iff]` → `Did not find … ?f ≫ eqToHom ?p` in `tateδ0Gen … ≫ 𝟙 (tateProfinite A' 1) = tateProfiniteδSeam …` where the `Eq` lives at `tateProfinite A'' 0 ⟶ tateProfinite A' (0 + 1)`. Cause: `eqToHom (h : tateProfinite A' (0 + 1) = tateProfinite A' 1)` is matched by `eqToHom_refl` (defeq objects), producing `𝟙 (tateProfinite A' 1)` inside a composite whose middle object is `tateProfinite A' (0 + 1)`; `Category.comp_id` then cannot fire at `implicit` (the `f = f ≫ 𝟙` shape) and the `eqToHom` the old proof wanted to cancel is gone. **`.types false` does not help** (tried alone). | 3 | do not normalise the `eqToHom`s with `simp`; go pointwise and `change` the composite to its on-the-nose form (both `eqToHom_refl` and `ModuleCat.hom_comp` are `rfl`): `refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_); obtain ⟨U, a, rfl⟩ := …; change (tateδ0Gen …).hom (seamCompactProjGen S.j U a) = _; rw [tateδ0Gen_seamCompactProj …]; erw [tateProfiniteδSeam_seamCompactProj …]`. | `Duality/GeneralBijectivityOnePrimaryDeltaSquare` (`tateδUnbounded_zero_eq_tateProfiniteδ`) |
  | **Data point, final Duality funnel (translation 5, `.types false` alone).** The whole remaining funnel (38 red modules at census 1207/1/38) cleared with the per-declaration `.types false` knob alone in 11 modules / 17 declarations, plus the two proof edits above and one A.3 trailing `rfl` (`SeamZeroDeltaLadderRung:150`). Every seam was `TateDisc X n` vs `↑(tateProfinite X n)` (`TateDisc` is a `def`), the `tateProfiniteπ` codomain `(tateCohomologyFunctor 0).obj (fixedRep …)` vs the layer-diagram object, or `tateProfinite (homRep SA.X₁ C) n` vs `tateProfinite (Cup.dualSC SA C).X₃ n`. Placement gotcha re-confirmed: when the target theorem has **no** docstring, only `-- blueprint.tex` comments, a scripted "insert before the previous `/--`" lands the option on the *previous* declaration — always check the option is attached to the intended `theorem`. | 5 | — | `GeneralBijectivityPosPrimary`, `GeneralBijectivityPosPrimaryDeltaF2`, `SeamZeroDeltaLadderRung`, `SeamRangePrimary` (3), `OneFunctorialitySquares` (2), `GeneralBijectivityOnePrimaryDeltaSquare` (2 + proof edit), `GeneralBijectivityOnePrimarySquares`, `GeneralBijectivityOneReduction`, `GeneralBijectivityOnePrimaryLowerExactRows`, `GeneralBijectivityPosBoundaryRows`, `GeneralBijectivityOnePrimaryAssembly` (proof edit), `GeneralBijectivityPos` |
  Data points for the file-wide threshold (translation 5): `Deflation` 17 declarations (`.types`), `Tate` 17 (`.types`), `AcyclicResolution` 16, the Tate-profinite layer and the ClassFormations flexibility layer were **option-only** (no other edit); `TateChangeOfGroup` 9 errors / 5 declarations cured by `.types` alone; `WholeLayerHomologyCompact` funnel (6 modules, 14 declarations) and `RestrictedDeflationTransition` funnel (13 modules, 61 errors) were option-only — option-free alternatives for the latter are recorded above for the post-migration opt-out cleanup.

### A.2 `match` on `Nat`/`Int` literal patterns compiles to `dite (a = 0)` chains
- **Symptom:** `simp only [ConnectData.d]` / `rfl` leaves
  `(match Int.ofNat (n + 1), Int.negSucc a with | .ofNat 0, .negSucc 0 => d₀ | .ofNat _, .negSucc _ => 0 …) = 0`
  unsolved; `rfl` says "not definitionally equal" although the arm is `0`.
- **Cause:** `#print d.match_1` now shows nested `Int.casesOn … fun a_1 => dite (a_1 = 0) …`:
  overlapping literal patterns compile to decidable-equality tests on every literal position, not
  to nested `Nat.casesOn`. With a free variable in any tested position the `dite` is stuck.
- **Translation:** case-split **every** index tested against a literal, then `rfl`
  (Mathlib's `CochainComplex.ConnectData.shape` does the same):
  ```lean
  -- before
  | .ofNat (_ + 1), .negSucc _ => by simp only [ConnectData.d]
  -- after
  | .ofNat n, .negSucc m => by
      obtain _ | n := n <;> obtain _ | m := m
      · exfalso; …          -- the (0, 0) arm is the seam
      all_goals rfl
  ```
- **Seen in:** CFT/Foundations/ChainComplexConnect.lean (`ConnectData.shape`);
  CFT/Foundations/ChainComplexConnectHomotopy.lean.

### A.3 `rw` now closes `rfl`/`HEq.rfl` goals itself
- **Symptom:** `No goals to be solved` at a `rfl` or `exact HEq.rfl` immediately after a `rw`.
- **Cause:** `rw`'s trailing `rfl` now also discharges `HEq a a`, and closes goals that previously
  needed an explicit `rfl` after `rw [homologyπ_naturality_assoc, homologyπ_restrictionHomologyIso_hom]`.
- **Translation:** delete the trailing `rfl` / `exact HEq.rfl`.
- **Seen in:** CFT/Foundations/Tate.lean, CFT/Foundations/CompleteResolutionComparison.lean (`nullHomotopyNeg`).

### A.4 `ULift.ext x y h` → `ULift.ext h`
- **Symptom:** `Function expected at ULift.ext ?m but this term has type ?m = ?m` at `ULift.ext _ _ ?_`.
- **Cause:** Lean core now derives `ULift.ext : ∀ {α} {x y : ULift α}, x.down = y.down → x = y`
  (`x y` implicit; Mathlib's old `ULift.ext (x y) (h)` had them explicit).
- **Translation:** `refine LinearMap.ext fun x => ULift.ext _ _ ?_` → `… ULift.ext ?_`.
- **Seen in:** CFT/Foundations/CohomologyUniverseTransfer.lean:101,104 (only occurrence in CFT).

### A.6 `Fin.cast_trans` removed (deprecated alias of `Fin.cast_cast`)
- **Symptom:** `Unknown constant Fin.cast_trans` (typically inside a `simp only [...]` list).
- **Cause:** the deprecated alias (since 2025-09-03) was dropped from `Init/Data/Fin/Lemmas.lean`; `Fin.cast_cast` is the surviving name.
- **Translation:** `Fin.cast_trans` → `Fin.cast_cast`.
- **Seen in:** CFT/Cup/DiagonalChain.lean.

### A.5 Lint/noise only (no action required for the gate)
- `show` that changes the goal is now linted (`linter.style.show`); `change` is the suggested spelling.
  Warnings only.
- `set … with hA; simp [hA]` no longer proves `A.ρ g v = v` for `A := Rep.trivial ℤ G ℤ`
  (`simp made no progress`); `rfl` does (`Rep.trivial_ρ_apply` is `rfl`, and `set` variables zeta-reduce).

---

## B. Mathlib: `MonoidAlgebra` (one-field structure, commit `613038575a`, #38714) and `RepresentationTheory`

### B.1 `MonoidAlgebra R M := M →₀ R` → `structure MonoidAlgebra R M where ofCoeff :: coeff : M →₀ R`
- **Symptom (any of):**
  - `Application type mismatch: The argument single g r has type G →₀ k but is expected to have type MonoidAlgebra k G`;
  - `… single 1 1 has type ℕ →₀ ℕ … expected MonoidAlgebra k G` (the unconstrained `Finsupp.single 1 1` defaulted to `ℕ`);
  - `Type mismatch: Finsupp.single x 1 has type (Fin (n+1) → G) →₀ k but is expected to have type ↑(Rep.diagonal k G (n+1))`;
  - `Function expected at a but this term has type MonoidAlgebra k H` (the `CoeFun` is gone);
  - `Application type mismatch: E₀ has type (Ω →₀ Γ →₀ k) ≃ₗ[k] Y →₀ k but is expected to have type (Ω →₀ MonoidAlgebra k Γ) ≃ₗ[k] MonoidAlgebra k Y`;
  - `failed to synthesize DFunLike (… IntertwiningMap …) (TensorProduct k ((Action.leftRegular G).V →₀ k) …)`;
  - `typeclass instance problem is stuck Module ?m ?m` / `OfNat ?m 1` (an element whose type used to come from `Finsupp.single` has none);
  - **`(deterministic) timeout at whnf, maximum number of heartbeats (200000)` reported at column 0
    of a `theorem`**, no type-mismatch message, followed by `(kernel) unknown constant` at every
    later use and a spurious `declaration uses sorry` downstream — an in-proof
    `have … (Finsupp.single j (Finsupp.single 1 1)) …` whose inner `Finsupp.single` must unify with
    a `k[H]` carrier: the unifier whnf's `MonoidAlgebra k H` looking for a `Finsupp` head instead of
    failing. **Not** a heavier `rfl`; no `maxHeartbeats` bump is needed.
  - `Unknown constant MonoidAlgebra.invariant_eq_smul_groupNorm` — this is CFT's *own* theorem in
    the same file (`CompleteResolutionComparison.lean:466`) whose statement `a = (a (1 : H)) • …`
    failed to elaborate for the `CoeFun` reason; it is a cascade, not a Mathlib deletion.
- **Cause:** `Mathlib/Algebra/MonoidAlgebra/Defs.lean:76-81`. `k[G]` is no longer defeq to
  `G →₀ k`, there is no `CoeFun`, and `Finsupp` API does not apply. Knock-on retypes (same commit):
  `Representation.ofMulAction k G H : Representation k G k[H]`, so `Rep.ofMulAction`,
  `Rep.leftRegular`, `Rep.diagonal k G n` have carrier `k[·]`; `Representation.free k G α :
  Representation k G (α →₀ k[G])` — the **outer** layer is still a genuine `Finsupp`;
  `Representation.linearize k G X : Representation k G k[X.V]`; `Rep.trivial k G k[α]` in
  `diagonalSuccIsoTensorTrivial`; `IndV φ ρ = Coinvariants (k[H] ⊗[k] A)`. A `def` producing
  elements of `k[G]` must now be `noncomputable` (`single`, `mapDomainLinearMap`, `instMul`, even
  `instAddCommMonoid` are noncomputable).
- **Translation — the canonical table (use these, do not invent alternatives).** Statement-level
  changes are mechanical: `Finsupp.single g r` on the group layer → `MonoidAlgebra.single g r`;
  coefficient evaluation `a g` → `a.coeff g`.

  | Pre-bump (on `k[G]`, `k[Fin n → G]`, …) | Post-bump | Notes |
  |---|---|---|
  | `Finsupp.single g r` as an element of `k[G]` | `MonoidAlgebra.single g r` | rfl-equal to `.ofCoeff (Finsupp.single g r)`. Write `MonoidAlgebra.single` in statements **and** in in-proof `have`/`show`/`change` lines (grep the proof for `single 1 1`, `single (1 : G) (1 : k)`). |
  | `Finsupp.single i (Finsupp.single g r)` in `α →₀ k[G]` (`Rep.free`) | `Finsupp.single i (MonoidAlgebra.single g r)` | outer layer stays `Finsupp`. |
  | `(1 : k[G])` | unchanged; `MonoidAlgebra.one_def : 1 = single 1 1` is `rfl` | |
  | `a g` (coefficient, via `CoeFun`) | `a.coeff g` | the one change that touches **statements** (`a (1 : H)` → `a.coeff (1 : H)`). |
  | `a.support` | `a.coeff.support` | |
  | `Finsupp.ext` / `ext g` on `k[G]` | `ext g` still works (`MonoidAlgebra.ext`/`coeff_inj` then `Finsupp.ext`); goal `a.coeff g = b.coeff g` | |
  | `Finsupp.single_apply` on `(single g r) h` | `simp` (`coeff_single` then `Finsupp.single_apply`); `coeff_single_apply` exists but is deprecated | |
  | `MonoidAlgebra.single_mul_apply`, `mul_single_apply` | `coeff_single_mul_apply`, `coeff_mul_single_apply` (`single_mul_single` unchanged) | "apply"-lemmas got a `coeff_` prefix |
  | `Finsupp.single_zero` | `MonoidAlgebra.single_zero` | |
  | `Finsupp.sum_single a` | `MonoidAlgebra.sum_coeff_single a : a.coeff.sum single = a` | |
  | `Finsupp.induction_linear` / `Finsupp.induction` on `k[G]` | `MonoidAlgebra.induction_linear` / `MonoidAlgebra.induction` (cases `zero`, `add`, `single`) | |
  | `MonoidAlgebra.induction_on … with \| hM g \| hadd p q hp hq \| hsmul r p hp` | cases renamed `of` / `add` / `smul` (and `p` → `motive`; `Defs.lean:724`, `:993` for `AddMonoidAlgebra`) | `Invalid alternative name 'hM': Expected 'of', 'add', or 'smul'`; `MonoidAlgebra.of_apply` still rewrites the `of` goal to `single g 1`. Seen in `Cyclic/Augmentation.lean`. |
  | `Finsupp.lsingle g : k →ₗ[k] k[G]` | `MonoidAlgebra.lsingle g` (`lsingle_apply` is simp) | |
  | `Finsupp.smul_single` on the inner layer of `α →₀ k[G]` | `MonoidAlgebra.smul_single` (`Defs.lean:329`) | keep the outer `Finsupp.smul_single`. |
  | `Finsupp.lhom_ext'` for maps out of `k[G]` | `MonoidAlgebra.lhom_ext'` | |
  | `Finsupp.lhom_ext fun g r => _` (pointwise on `single g r`) | `MonoidAlgebra.lhom_ext' fun g => LinearMap.ext fun r => ?_` — keeps the scalar name `r`; `LinearMap.ext_ring ?_` specialises to `r = 1` and later `(r := r)` references become `Unknown identifier r` | there is no unprimed `MonoidAlgebra.lhom_ext`; this is Mathlib's pattern in `Rep.coinvariantsTensorFreeLEquiv`. Add `MonoidAlgebra.lsingle_apply` next to `Finsupp.lsingle_apply` in the following `simp only`. |
  | both layers of `α →₀ k[G]` | `Finsupp.lhom_ext' fun i => MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_` | verified pattern |
  | `apply Rep.hom_ext; ext x j; change (D (Finsupp.single x 1)) j = 0` on a morphism out of `Rep.ofMulAction` | `apply Rep.hom_ext; refine Representation.IntertwiningMap.ext (MonoidAlgebra.lhom_ext' fun x => LinearMap.ext fun r => ?_); change D (MonoidAlgebra.single x r) = 0` | the ext chain is now `IntertwiningMap.ext` → `MonoidAlgebra.lhom_ext'` (tagged `ext high`) → ring ext. Seen in `NegativeStandardComplex`. |
  | `Finsupp.addHom_ext` | `MonoidAlgebra.addMonoidHom_ext` | |
  | `Finsupp.lmapDomain k k f : k[X] →ₗ[k] k[Y]` | `MonoidAlgebra.mapDomainLinearMap k k f` (`mapDomainLinearMap_single` is simp) | |
  | `Finsupp.domLCongr e : k[X] ≃ₗ[k] k[Y]` | `MonoidAlgebra.mapDomainLinearEquiv k k e` (`mapDomainLinearEquiv_single` is simp) | |
  | `Finsupp.mapDomain f x` | `MonoidAlgebra.mapDomain f x` | |
  | `Finsupp.linearCombination k v : k[G] →ₗ[k] M`, `Finsupp.lsum k φ`, `Finsupp.lift M k G v`, `Finsupp.lapply g` | precompose with the wrapper: `Finsupp.linearCombination k v ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap` (likewise `lsum`, `lift`, `lapply`) | exactly what Mathlib does in `Rep.leftRegularHom`; `simp` evaluates it on `MonoidAlgebra.single`. |
  | a linear map/equiv **into** `k[Y]` built from `Finsupp` API | postcompose with `(MonoidAlgebra.coeffLinearEquiv k).symm` | |
  | `Finsupp.curryLinearEquiv` on `α →₀ k[G]` | `Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv k)` first, then curry | see `RestrictedStandardComplex.lean` `E₀` |
  | `finsuppTensorFinsupp' k X Y : k[X] ⊗ k[Y] ≃ₗ k[X × Y]` | `MonoidAlgebra.tensorEquiv k` (`Mathlib/RingTheory/TensorProduct/MonoidAlgebra.lean`) | |
  | `Finsupp.uniqueLinearEquiv k k 1 : k[M] ≃ₗ[k] k` | `MonoidAlgebra.uniqueLinearEquiv k M` | |
  | `Representation.ofMulAction_apply` | `Representation.coeff_ofMulAction` (deprecated alias kept) | `(ofMulAction k G H g f).coeff h = f.coeff (g⁻¹ • h)` |
  | `Representation.ofMulAction_single`, `free_single_single`, `freeLift_single_single`, `leftRegularTensorTrivialIsoFree_apply_single_tmul_single`, `LinearizeMonoidal.μ_apply_single_single`, `δ_apply_single`, `linearizeMap_single`, `Action.diagonalSuccIsoTensorTrivial_*_apply`, `Rep.leftRegularHom_hom_single`, `Rep.leftRegularHomEquiv_symm_single`, `Rep.finsuppToCoinvariantsTensorFree_single` | same names, restated with `MonoidAlgebra.single` | the `erw`-chains re-elaborate unchanged once the statement is translated |
  | `Representation.linearizeOfMulActionIso_symm_apply` / `_apply` | **removed** — see B.3 | `linearizeTrivialIso_symm_apply` still exists |
  | explicit `@DFunLike.coe _ (X.V →₀ k) …` ascriptions at `Action` carriers | `@DFunLike.coe _ (MonoidAlgebra k X.V) …` (keep `(Action.leftRegular G).V` etc. as written) | proof terms `μ_apply_single_single` / `linearizeMap_single` unchanged |
  | `Finsupp.basisSingleOne : Module.Basis S k (S →₀ k)` (standard basis of a `Rep.ofMulAction` carrier) | `MonoidAlgebra.basis S k : Module.Basis S k k[S]` — **index type first, coefficient ring second** (`Mathlib/Algebra/MonoidAlgebra/Module.lean:191`, `repr := coeffLinearEquiv _`) | simp lemma `MonoidAlgebra.basis_apply : basis S k r = single r 1` replaces `Finsupp.coe_basisSingleOne`; `(basis S k).toDual v` replaces `basisSingleOne.toDual v` in statements (still `rfl`). Symptom: `Application type mismatch: The argument b i has type S →₀ k but is expected to have type MonoidAlgebra k S`, `b.toDualEquiv has type (S →₀ k) ≃ₗ[k] Module.Dual k (S →₀ k) but is expected …`, and a knock-on `Cannot add simp attribute to …: It is not a proposition`. |
  | `Finsupp.lift`/`MonoidAlgebra.lift k A G` for algebra homs | unchanged | |
  | `MonoidAlgebra.coeffLinearEquiv k : k[M] ≃ₗ[k] M →₀ k` | the ONE canonical wrapper crossing (`Mathlib/Algebra/MonoidAlgebra/Module.lean:75`); simp lemmas `coeffLinearEquiv_apply`, `coeffLinearEquiv_symm_apply`, `coeff_single`, `ofCoeff_single` | `coeffEquiv` and `coeffAddEquiv` also exist; prefer the linear one. |
  | `Finsupp.smul_single_one z r : r • single z 1 = single z r` on `k[G]` | `MonoidAlgebra.smul_single' r' m r : r' • single m r = single m (r' * r)` (`Defs.lean:332`); there is no `smul_single_one` | `rw [← Finsupp.smul_single_one z r, map_smul, …]` → `rw [show (MonoidAlgebra.single z r : MonoidAlgebra k G) = r • MonoidAlgebra.single z (1 : k) by rw [MonoidAlgebra.smul_single', mul_one], map_smul, …]`; the ascription on the `show` is required (an unascribed `MonoidAlgebra.single z r` has no fixed coefficient ring). Seen in `CompleteResolutionTateBridge`. |
  | `Finsupp.basisSingleOne_repr` + `LinearEquiv.refl_apply` (`(basisSingleOne.repr v) i = v i`) | **no `_repr` lemma**: `MonoidAlgebra.basis R k := { repr := coeffLinearEquiv _ }` (`Module.lean:191`), so `(basis S k).repr v i = v.coeff i` is `rfl` but not simp-normal | `rw [Module.Basis.toDual_apply_left]` then `change … = V.coeff i`; state coefficient facts as `V.coeff i = r` and prove them with `MonoidAlgebra.coeff_sum`, `MonoidAlgebra.coeff_single` in front of the old `Finset.sum_apply'`/`Finsupp.single_apply` chain. Seen in `Cup/DiagonalDifferential` (`termIso_d_seam`). |
  | `Module.Basis.toDual_apply_right` on `basisSingleOne`, closed by `simpa [coe_basisSingleOne]` | `(MonoidAlgebra.basis ι k).toDual_apply_right c x : toDual (basis c) x = (basis).repr x c` — `simpa [MonoidAlgebra.basis_apply] using this` leaves `Type mismatch … (basis).repr x c` vs `x.coeff c` | `exact (MonoidAlgebra.basis (Fin 1 → G) k).toDual_apply_right c x` against the goal `toDual (MonoidAlgebra.single c 1) x = x.coeff c`, or `rw [MonoidAlgebra.basis_apply] at this; exact this` — the `repr x c ≡ x.coeff c` step is `rfl` at `default`, so `exact` closes what `simpa` cannot. Seen in `CompleteStandardComplexGroupIso` (`toDual_allOnes`). |
  | `(Finsupp.basisSingleOne (ι := Fin (0+1) → G) (R := k)).ext` | `(MonoidAlgebra.basis (Fin (0+1) → G) k).ext` with a local `hb : basis x = MonoidAlgebra.single x 1` (from `MonoidAlgebra.basis_apply`), used as `rw [hb]` after `ofMulActionDualIso_hom_hom_apply` and `rw [← hb d, ← hb e, Module.Basis.toDual_apply]` for the coordinate computation | Seen in `DualStandardComplexRelabelIso` (`resDiagCongr_one_norm`), `CompleteResolutionSeamNorm` (`toDual_single`). |
  | CFT's own `CFT.Foundations.toDual_single_single` / `toDual_single_single₂` (standard-basis evaluation on `k[ι]`) | restated for `MonoidAlgebra.basis ι k`: `(MonoidAlgebra.basis ι k).toDual (MonoidAlgebra.single i r) (MonoidAlgebra.single j s) = if i = j then r * s else 0`; no `Finsupp` version kept | consumers translate their own statement per this table first, then `simp only [toDual_single_single]` fires again unchanged. Seen in `DualStandardComplexDifferential` → `CompleteStandardComplexGroupIso`. |
  | `set x : ↑((standardComplex k H).X 0) := MonoidAlgebra.single (fun _ => 1) 1` then `simp` for `ε x = 1` | `simp made no progress` on `(Finsupp.linearCombination k fun _ ↦ 1) (MonoidAlgebra.single (fun _ ↦ 1) 1).coeff = 1` with the A.1 note (`fun x ↦ 1 : Fin 1 → H` expected at `((classifyingSpaceUniversalCover H).obj ⟨0⟩).V`): the `single` was elaborated at the opaque carrier, which is only `default`-defeq to `k[Fin 1 → H]`, so `coeff_single` cannot match (A.1 + B.1) | pin the binder at the clean carrier: `set x₀ : MonoidAlgebra k (Fin 1 → H) := MonoidAlgebra.single (fun _ : Fin 1 => 1) 1` — feeding it to `(completeAugmentation k H) x₀` still elaborates; `simp` then closes `ε x₀ = 1`. Seen in `CompleteResolutionSeamExact` (`coaugmentation_mono`), `CompleteResolutionSeam` (`completeSeam_hom_single`). |
  | `Finsupp.lift A k S f`, `Finsupp.smul_single` on a `Rep.ofMulAction k G S` carrier | `… ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap`, `MonoidAlgebra.smul_single` — the rows above, confirmed | Seen in `Cup/DiagonalBasis` (all errors), `Cup/DiagonalPlusMinus` (the two `Finsupp.single` basis-tuple sums in `phiPlusMinusFun`/`phiMinusPlusFun`; the `Function expected`/`Unknown identifier phi*Fun_equiv` errors were cascades of the two failed `def`s, the `_equiv` statements needed no change). |
  | `Finsupp.llift M k k S : (S → M) ≃ₗ (S →₀ k) →ₗ M` on a `k[S]` carrier | `(Finsupp.llift A.V k k S).trans (LinearEquiv.arrowCongr (MonoidAlgebra.coeffLinearEquiv k).symm (LinearEquiv.refl k A.V))` | a map *into* a hom-space out of `k[S]`: postcompose with `arrowCongr` of the wrapper. Evaluation `simp only [LinearEquiv.trans_apply, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm, LinearEquiv.refl_apply, Finsupp.llift_apply, Finsupp.lift_apply, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single]; rw [Finsupp.sum_single_index (by simp), one_smul]`. Seen in `CorestrictionResolution`. |
  | `Finsupp.lcomapDomain f hf : (Y →₀ k) →ₗ (X →₀ k)` on `k[·]` carriers | `(MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ Finsupp.lcomapDomain f hf ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap` | **no** `R`-linear `MonoidAlgebra.lcomapDomain` exists at `b0df0c4b` (only `comapDomain`/`comapDomainAddMonoidHom`, `MapDomain.lean:127-149`); sandwich both ends; the `_hom` characterisation stays `rfl`. Seen in `CompleteResolutionComparisonExplicit`. |
  | a `Finsupp`-typed CFT `def` (`transferLinear : ((Fin (n+1) → H) →₀ k) →ₗ[k] ((Fin (n+1) → G) →₀ k) := Finsupp.linearCombination k (fun d => ∑ c ∈ …, Finsupp.single c 1)`) used only as the underlying map of a `Rep.ofMulAction` hom | restate on `MonoidAlgebra k (Fin (n+1) → H) →ₗ[k] MonoidAlgebra k (Fin (n+1) → G)` and precompose the body with `(MonoidAlgebra.coeffLinearEquiv k).toLinearMap`; `Finsupp.single c 1` → `MonoidAlgebra.single c 1` in the sum | statement-level, mechanical (same object, the carrier lost its `Finsupp` spelling). Seen in `CompleteResolutionRestrictedLift`, `TruncHomRelabel` (`relabelLin`), `IndIsoBaseDegreeCyclesReadoff` (`augTot` on `(Fin 0 → H) →₀ k[H]`). |
  | `Finsupp.linearEquivFunOnFinite ℤ ℤ G ≪≫ₗ … ≪≫ₗ Finsupp.lsum ℤ : k[G] ≃ₗ (k[G] →ₗ k)`; `TensorProduct.finsuppScalarRight k k B G : B ⊗ k[G] ≃ (G → B)` | sandwich both ends with `MonoidAlgebra.coeffLinearEquiv ℤ ≪≫ₗ (old chain) ≪≫ₗ (LinearEquiv.arrowCongr … .symm)`; cross the tensor factor first with `LinearEquiv.lTensor B (MonoidAlgebra.coeffLinearEquiv k)` then `finsuppScalarRight` | Seen in `DimensionShift` (`ihomIndIso`, `zdualLeftRegular_iso`). |
  | `Module.Free ℤ (G →₀ ℤ)` / `Module.Finite ℤ (G →₀ ℤ)` used for `(Rep.leftRegular ℤ G).V` (`(kernel) declaration type mismatch … Module.Free ℤ (G →₀ ℤ)`) | `Module.Free.of_equiv (MonoidAlgebra.coeffLinearEquiv ℤ).symm`, `Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv ℤ).symm` (or Mathlib's `MonoidAlgebra.moduleFinite`, `RingTheory/Finiteness/Finsupp.lean:192`) | Seen in `DimensionShift`; `Module.Free (MonoidAlgebra k H)` instances in `CompleteResolutionInstancesRestricted` needed nothing. |
  | coordinatewise `ext w; rw [Finsupp.finsetSum_apply, …]; simp only [Finsupp.single_apply]` on a sum in `k[Fin n → G]` | `ext w; rw [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]; simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]`; under an `if`: `apply_ite (fun s : MonoidAlgebra k (Fin (n+3) → G) => s.coeff w), MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply` | `ext w` now yields `(∑ …).coeff w = (∑ …).coeff w`; in-proof `have`s about such sums need `.coeff w`. Seen in `TateNegModel`, `CompleteResolutionTateBridgeGroupIsoRelabel`. |
  | `Rep.ofMulActionValueEquiv` (value-function universal property of `k[S]`) and its consumers `ofMulActionValueEquiv_symm_hom_single`, `dualityCoinvMap`, `reduce_apply`, `coinvariantsTensorFreeLEquiv_map_diagonalSuccIsoFree_coinvariantsTensorMk` | statement `f.hom (Finsupp.single s (1 : k))` → `f.hom (MonoidAlgebra.single s (1 : k))`; `invFun := Finsupp.linearCombination k x ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap`; `Finsupp.induction_linear` → `MonoidAlgebra.induction_linear` (the `add` case needs `simp only [map_add, ha, hb]`, plain `simp [ha, hb]` normalises through `.coeff` first and stops) | the canonical table applied to a statement; the consumers' in-proof `show`/`have` lines (`TateConnectingReprNegGeneral`) must be translated too or they surface as the whnf-timeout disguise. Seen in `TateNegModel`. |
  | `MonoidAlgebra.single g c` with `c` introduced at a `ModuleCat` carrier (`intro c` on `↑(F.obj (Rep.trivial ℤ G ℤ))`) → `failed to synthesize Semiring ↑(F.obj …)` | pin the binder: `intro (c : ℤ)` / `refine LinearMap.ext fun (c : ℤ) => ?_` | `MonoidAlgebra.single g c : MonoidAlgebra ?R G` reads `?R` off `c`'s type (A.1 translation 3). Seen in `DimensionShift`. |
  | `Rep.leftRegularTensorTrivialIsoFree k G α : leftRegular ⊗ trivial k G k[α] ≅ free k G α`; `(barComplex k H).X 0 = Rep.free k H (Fin 0 → H)` carrier `(Fin 0 → H) →₀ k[H]`; `Epi (standardComplex.ε ℤ G)` witness | write `MonoidAlgebra ℤ (Fin m → G)` for the trivial carrier; `((Fin 0 → H) →₀ (H →₀ k)) →ₗ[k] k` → `((Fin 0 → H) →₀ MonoidAlgebra k H) →ₗ[k] k`; `refine ⟨MonoidAlgebra.single (fun _ => (1 : G)) r, ?_⟩; simp [Rep.standardComplex.ε]` | confirmations. Seen in `HomologyDuality`, `IndIsoBaseDegreeCyclesReadoff`. |

  Where CFT relied on the defeq: a statement feeding an element of `Rep.free`/`Rep.diagonal`/
  `Rep.leftRegular` to a `Finsupp` lemma → `MonoidAlgebra.single` on the group layer (whole change
  for `DiagonalHomEquivComp`, `HomologyRestrictionShapiroMidSES`, `HomologyBarResolutionBridge`);
  a `let E : (… →₀ k) ≃ₗ[k] …` built from `Finsupp` equivs and passed to `Representation.Equiv.mk`
  → sandwich with `coeffLinearEquiv` (and `Finsupp.mapRange.linearEquiv` under an outer
  `Finsupp`); unascribed `Finsupp.single 1 1` → `MonoidAlgebra.single (1 : G) (1 : k)`.
- **Seen in:** RestrictedStandardComplex, DiagonalHomEquivComp, StandardComplexGroupIso,
  RestrictedFree, CorestrictionTransfer, CorestrictionBar, CompleteResolutionComparison,
  ShapiroGlue (23 of 36 errors), NegativeStandardComplex, IndAlongEquiv,
  HomologyBarResolutionBridge, HomologyRestrictionShapiroMidSES, HomologyRestrictionShapiroFBDelta,
  Cyclic/Augmentation, DualStandardComplex (all 7 errors were `basisSingleOne`; the module carries **no**
  `respectTransparency` option). Pending: CFT/Foundations/CorestrictionResolutionMap.lean:153 (whnf-timeout
  disguise); the `basisSingleOne` statement-level translation is needed in every consumer of
  `ofMulActionDualIso_hom_hom_apply` that spells out `Finsupp.basisSingleOne (ι := Fin (n+1) → H) (R := k)`:
  CFT/Foundations/DualStandardComplexRelabelIso.lean:106-129, DualStandardComplexDifferential.lean:61-162,
  CompleteStandardComplexGroupIso.lean:58-209, CompleteResolutionSeamNorm.lean:60-64 — **all four now green**, translated exactly
  as predicted (`MonoidAlgebra.basis (Fin 1 → H) k`, `basis_apply` for `coe_basisSingleOne`, ext chain
  `MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_` with `MonoidAlgebra.lsingle_apply`;
  `Module.Basis.toDual_apply` unchanged). Further statement-level translations applied there, for reviewers:
  `allOnes k G : (Fin 1 → G) →₀ k` → `MonoidAlgebra k (Fin 1 → G)` (an element of `X₀ = k[Fin 1 → G]`);
  `lmapDomain_allOnes : Finsupp.lmapDomain k k (relabelPi e 1) (allOnes k G₂) = allOnes k G₁` →
  `MonoidAlgebra.mapDomainLinearMap k k (relabelPi e 1) …` (`resDiagCongr` is defined through
  `mapDomainLinearMap` post-bump, so the `show … from rfl` in `resDualDiagCongr_augmentation` still holds);
  `barAug_apply` in `AcyclicResolution:501-529` (`Finsupp.single (default : Fin 0 → G) (Finsupp.single (1 : G) (1 : k))` →
  `Finsupp.single default (MonoidAlgebra.single (1 : G) (1 : k))`, `Rep.free` row; whnf-timeout disguise).
  The whnf-timeout disguise was confirmed twice more: `CorestrictionResolutionMap:148-183` (`timeout at isDefEq` at the
  `have evalH … (Finsupp.single j (Finsupp.single 1 1)) = w j` term plus `timeout at tactic execution` on the enclosing
  theorem; both vanished with `Finsupp.single j (MonoidAlgebra.single 1 1)`, 3 sites, no `maxHeartbeats` change, the
  old `congrFun (LinearEquiv.apply_symm_apply (Rep.freeLiftLEquiv k H _ _) w) j` term re-elaborates unchanged) and
  `AcyclicResolution` (`barAug_apply`). Also repaired: `CompleteResolutionTateBridge` (B.1 ×10:
  `MonoidAlgebra.single`/`induction_linear`/`lhom_ext'`), `CompleteStandardComplexRelabelIso`, `Cup/DiagonalBasis`,
  `Cup/DiagonalDifferential`, `Cup/DiagonalPlusMinus`.

  **B.1 leftovers specific to the `Cup` funnel** (fourth consolidation; `Cup.Diagonal`, `DiagonalMinusPlusBoundary`,
  `DiagonalMixedRHS`, `DiagonalChainPlusMinus`, `DiagonalMixedCancelMinusPlus`, `DiagonalComposite`, `DiagonalCornerBridge`,
  `DiagonalNegEdgeBridge`, `DiagonalNegPos` green; every statement change there is `Finsupp.single → MonoidAlgebra.single`):
  - `Finsupp.smul_single_one _ r` (`r • single a 1 = single a r`) → `MonoidAlgebra.smul_single'` + `mul_one`; when the `single` sits
    under a `termIso.inv.hom` at a `termEntries` carrier, `rw` fails and you need `erw` or the term
    `(congrArg (termIso k H d).inv.hom hsingle).trans (map_smul _ r _)` with `hsingle : single σ r = r • single σ 1` (`DiagonalComposite`, `DiagonalNegNeg`).
  - a `have hs : (Finsupp.single (s, t) r : (S × T) →₀ k) = …` ascription → `(MonoidAlgebra.single (s, t) r : MonoidAlgebra k (S × T))`
    (`DiagonalMixedRHS`); likewise `(r • seamNorm k H : (Fin 1 → H) →₀ k)` → `: MonoidAlgebra k (Fin 1 → H)` (`DiagonalNegPos`).
  - B.2 for `completeStandardComplex.augmentation` on a single: `change Finsupp.linearCombination k (fun _ => (1 : k))
    (MonoidAlgebra.single x (1 : k)).coeff = 1; rw [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, smul_eq_mul, mul_one]`
    (`Diagonal.augmentation_hom_single`).
  - `rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]` fails when the element is typed at the `H¹₀` notation carrier:
    `change (g).hom ((f).hom (single σ 1)) = _` (A.1 translation 3) (`Diagonal.diagonalφ_counit_hom_single`);
    `rw [Rep.hom_id, Representation.IntertwiningMap.id_apply]` → `rw [Rep.hom_id]; exact …` (`id_apply` is `rfl`).
  - `freeHom_hom_single`, `phiNonneg_hom_termIso_inv_single`, `phiMinusPlus_hom_termIso_inv_single`, `ofMulActionTensorIso_hom_single`
    on a tuple typed `Fin (n+1) → H` vs `Fin (termEntries ↑n) → H`: `erw`, one lemma per call, or instantiate the tuple explicitly
    (`rw [phiNonneg_hom_termIso_inv_single k H 0 Q c]`).

  **B.1 leftovers, fifth consolidation (`DiagonalChain`, `CochainDescent` funnel, `TateNegOneTargetFactor`, `TateNegTwoFirstFactor`,
  `TateCocycleICycles`, `DegreeZeroCModelBridge` green):**
  - **Pure-`Finsupp` combinatorial lemmas in green siblings vs `k[·]` consumers.** `Application type mismatch: The argument
    mixedTauCancel … has type ∑ …, Finsupp.single … = … but is expected to have type ?m = ?m` at `Eq.trans (mixedTauCancel …)`,
    `congrArg (…) key`, `congrArg (mixedNegIso …).inv.hom (…)`. The siblings (`DiagonalMixedCancel`, `DiagonalMixedAW`, the
    `*_free` / `*_finsupp_identity` lemmas) were correctly left as genuine `Finsupp` identities on `(S × T) →₀ k`; the consumer's goal
    now lives in `k[S × T]`. Cross the one-field wrapper explicitly, once, at the bridge — goal side: `apply
    (MonoidAlgebra.coeffLinearEquiv k).injective` after the existing `apply (MonoidAlgebra.mapDomainLinearEquiv k k E).injective`, add
    `MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single` to the following `simp only` (any later `congr_arg₂
    MonoidAlgebra.single` in that branch becomes `congr_arg₂ Finsupp.single` again); lemma side: `congrArg
    (MonoidAlgebra.coeffLinearEquiv k).symm lemma` (or `((coeffLinearEquiv k).symm.trans (mapDomainLinearEquiv k k E))`, or
    `TensorProduct.map (coeffLinearEquiv k).symm.toLinearMap (mapDomainLinearMap k k f ∘ₗ (coeffLinearEquiv k).symm.toLinearMap)` for a
    tensor of two `Finsupp` factors), then `simp only [map_add, map_sum, map_smul, LinearEquiv.trans_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.map_tmul, MonoidAlgebra.coeffLinearEquiv_symm_apply, MonoidAlgebra.ofCoeff_single, …]` turns
    every `Finsupp.single` into `MonoidAlgebra.single` (`DiagonalChain`).
  - **No `MonoidAlgebra.smul_single_one` / `mapDomain_finsetSum` / `mapDomain_id` / `mapDomainLinearMap_apply`** (`Unknown constant`
    after the mechanical `Finsupp.* → MonoidAlgebra.*` rename): Mathlib has `MonoidAlgebra.smul_single'` (`r' • single m r = single m
    (r' * r)`), `mapDomain_sum` (over `Finsupp.sum`, not `Finset.sum`), no `mapDomain_id`, and `mapDomainLinearMap` is characterised
    only by `coeff_mapDomainLinearMap` / `mapDomainLinearMap_single`. With many sites, four proof-level one-liners in a `section
    BumpHelpers` (own `{k}` binder so `k` stays implicit) and a plain rename: `ma_smul_single_one m r : r • single m 1 = single m r :=
    by rw [MonoidAlgebra.smul_single', mul_one]`; `ma_mapDomain_finsetSum f s v := map_sum (MonoidAlgebra.mapDomainLinearMap k k f) v
    s`; `ma_mapDomain_id x : mapDomain id x = x := by ext; simp [Finsupp.mapDomain_id]`; `ma_mapDomainLinearMap_apply f x :
    mapDomainLinearMap k k f x = mapDomain f x := rfl`; `Finsupp.mapDomain_id.symm` → `(ma_mapDomain_id _).symm` (`DiagonalChain`:
    17 + 2 + 1 + 4 sites).
  - `Finsupp.single (M := k) a r` → `MonoidAlgebra.single (R := k) a r` (`Unknown named argument M`; `DiagonalChain:123`).
  - `MonoidAlgebra.single g 1` without a coefficient ascription defaults to `ℕ` (`(Fin (N+1) → G) →₀ ℕ` symptom): write
    `MonoidAlgebra.single g (1 : k)` (`TateCocycleICycles` 2 statements, `CochainDescent`, `DegreeZeroCModelBridge` in-proof
    `change`/`show`).
  - `Finsupp.basisSingleOne (ι := Fin (n+1) → G) (R := k)` → `MonoidAlgebra.basis (Fin (n+1) → G) k`; the
    `show … toDual … = … toDualEquiv … from rfl` re-elaborates unchanged (`TateNegOneTargetFactor`, `TateNegTwoFirstFactor` — the
    census-predicted sites, no other change needed). `reduce A n x : (Fin n → G) →₀ A` is a genuine `Finsupp` — leave it.

  **B.1 leftovers, sixth consolidation (`Cyclic.Periodicity`, `TateNakayama.SplittingModule`, `Cup.TateExplicit`,
  `ProfiniteCup.DeflationFiberSum` green; all confirmations of the table above, with the exact scripts):**
  - `Finsupp.linearCombination ℤ (fun _ => 1)` as the `toLinearMap` of `Rep.leftRegular ℤ G ⟶ Rep.trivial ℤ G ℤ` → `… ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap` (statement-level in `eps_hom_toLinearMap`, `splittingAug`,
    `splittingAug_hom_apply (v : MonoidAlgebra ℤ G) : … = linearCombination … v.coeff`); Mathlib's own
    `Rep.FiniteCyclicGroup.leftRegular.range_applyAsHom_sub_eq_ker_linearCombination` states the kernel in exactly this form, so the
    `rw […, range_applyAsHom_sub_eq_ker_linearCombination ℤ σ hσ]` consumer re-elaborates unchanged. Proof: `refine
    MonoidAlgebra.lhom_ext' fun g => LinearMap.ext fun r => ?_` then `simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    MonoidAlgebra.lsingle_apply, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single,
    smul_eq_mul, mul_one]` (`lsingle_apply` is needed: `lhom_ext'` leaves the RHS as `(lsingle g) r`).
  - `ModuleCat.ofHom (Finsupp.lapply (1 : G) : (G →₀ ℤ) →ₗ[ℤ] ℤ)` as a retraction of a `Rep.leftRegular` hom → `ModuleCat.ofHom
    ((Finsupp.lapply (1 : G) : (G →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap)`; evaluation on a sum of singles:
    `rw [LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply, Finsupp.lapply_apply, normElt_eq,
    MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]; simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]` (`Periodicity`,
    `sesLeftTensor_shortExact`).
  - `MonoidAlgebra.lsingle (1 : G)` as a section `S.X₃.V →ₗ[ℤ] S.X₂.V` with `S.X₃ = Rep.trivial ℤ G ℤ` → `failed to synthesize
    Semiring ↑sesRight.X₃` (carrier `ℤ` only at `default`, A.1): ascribe `(MonoidAlgebra.lsingle (1 : G) : ℤ →ₗ[ℤ] MonoidAlgebra ℤ G)`
    — the pre-bump `Finsupp.lsingle (1 : G)` needed no ascription (`Periodicity`, `sesRightTensor_shortExact`).
  - A `Finsupp.linearCombination` **into** `ℤ[G]` (generators `Finsupp.single τ 1 - Finsupp.single 1 1`, domain `{σ // σ ≠ 1} →₀ ℤ`):
    codomain `MonoidAlgebra ℤ G`, generators `MonoidAlgebra.single τ.1 1 - MonoidAlgebra.single 1 1`, the domain stays a genuine
    `Finsupp`; coordinate statements `(φ v) ρ = …` (no `CoeFun` any more) → `(φ v).coeff ρ = …`, proved by `change ((Finsupp.lapply ρ :
    (G →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap) (Finsupp.linearCombination ℤ v f) = _; rw
    [Finsupp.apply_linearCombination ℤ]` then the old pointwise `funext τ; simp only […]` with `MonoidAlgebra.coeff_sub,
    MonoidAlgebra.coeff_single` added. `ext ρ` on an equality in `ℤ[G]` still yields `a.coeff ρ = b.coeff ρ` (`SplittingModule`:
    `splittingφMap`, `_coord_ne`, `_coord_one`, `splittingModule_fourTerm_exact`).
  - `DeflationFiberSum` (18 errors, census-predicted): `Finsupp.single → MonoidAlgebra.single` on `negTerm`/`Rep.ofMulAction` carriers
    (one statement, the private `xOfZ_apply_norm`; the rest in-proof `show`/`change`/`set`/`have`); `apply Finsupp.lhom_ext; intro a b`
    → `refine MonoidAlgebra.lhom_ext' fun a => LinearMap.ext fun b => ?_; simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply]`;
    `← Finsupp.smul_single_one` → `show (MonoidAlgebra.single a r : MonoidAlgebra k _) = r • MonoidAlgebra.single a 1 by rw
    [MonoidAlgebra.smul_single', mul_one]`; `Finsupp.smul_single` → `MonoidAlgebra.smul_single`; D.3 `coeFn_sum → coe_sum`. The
    inhomogeneous-chain `Finsupp` API (`deflTransfer` on `(Fin n → G) →₀ A`, `Finsupp.lsum`, `lsingle`, `induction_linear`,
    `finsetSum_apply`) is a genuine `Finsupp` and needed **no** change; `Rep.ofMulActionValueEquiv_symm_hom_single` consumers
    re-elaborate once the `show` line names `MonoidAlgebra.single`.
  - `DiagonalChain` alternative to the `BumpHelpers` section: a single `private lemma smul_single_one' (a : α) (r : k) : r •
    MonoidAlgebra.single a (1 : k) = MonoidAlgebra.single a r := by rw [MonoidAlgebra.smul_single', mul_one]` + sed
    `Finsupp.smul_single_one → smul_single_one'` (same argument order, works in `rw [← …]`); under a `termIso.inv.hom` at a
    `termEntries` carrier `rw` misses the instance and `erw [smul_single_one']` is needed. `Finsupp.mapDomain_id` for a `k[·]` carrier:
    `MonoidAlgebra.coeff_injective ((MonoidAlgebra.coeff_mapDomainLinearMap _ _).trans Finsupp.mapDomain_id)`.

  **B.1 leftovers, seventh consolidation (`TateNakayama.Theorem`/`SplittingModuleGroupIso`, `FiniteReciprocity.Explicit`,
  `ProfiniteCup.CompatDeltaBothPosDiscStage2*`, `CompatDeflLayerBothProfinite` green; confirmations of the table above):**
  - `Rep.leftRegular ℤ G` carriers: `Finsupp.domLCongr e : (G₂ →₀ ℤ) ≃ₗ[ℤ] (G₁ →₀ ℤ)` → `(MonoidAlgebra.mapDomainLinearEquiv ℤ ℤ e :
    MonoidAlgebra ℤ G₂ ≃ₗ[ℤ] MonoidAlgebra ℤ G₁)` (the `ℤ[G]` notation is scoped — spell `MonoidAlgebra ℤ G` unless `open MonoidAlgebra`);
    `Finsupp.domLCongr_single` → `MonoidAlgebra.mapDomainLinearEquiv_single`. `splittingAug_hom_apply` lands in
    `Finsupp.linearCombination ℤ (fun _ => 1) v.coeff`: thread `MonoidAlgebra.coeff_sub` before `map_sub` and `MonoidAlgebra.coeff_single`
    before `Finsupp.linearCombination_single` (3 sites in `Explicit`). The `SplittingCarrier` free summand `{σ // σ ≠ 1} →₀ ℤ` is a genuine
    `Finsupp` — leave those `Finsupp.single`s alone (`TateNakayama/Theorem`, `SplittingModuleGroupIso`).
  - `FiniteReciprocity/Explicit` (28 sites): symptoms `Application type mismatch: Finsupp.single 1 1 has type G →₀ ℤ but is expected to
    have type ↑TateNakayama.splittingSes1.X₂`, `failed to synthesize HSub (G →₀ ℕ) (G →₀ ℕ) ↑(Rep.leftRegular ℤ G)` (an unascribed
    `Finsupp.single g 1 - Finsupp.single (g*σ) 1` defaulted to `ℕ`), and `Unknown identifier augIdealElt_ι` cascades. Statement-level:
    `splittingAug_single_sub_single`, `single_sub_single_mem_range_ι`, `augIdealElt_ι`, the `deltaThreeLift` body. The inhomogeneous-chain
    layer (`Finsupp.single σ (1 : ℤ) : G →₀ ℤ` in `singleOneCycle`/`h1CycleSingle`, `(Fin 1 → G) →₀ ℤ` in `reduce_sigmaBarCocycle`) is a
    genuine `Finsupp` — **no** change; the mixed `Rep.free` element `Finsupp.single σ (Finsupp.single 1 1) : G →₀ ℤ[G]` becomes
    `Finsupp.single σ (MonoidAlgebra.single (1 : G) (1 : ℤ))` (outer layer stays).
  - `(dualStandardComplex_xIso ℤ G n).inv (Finsupp.single c (1 : ℤ))` / `(mixedDomainIso ℤ H 1).inv (Finsupp.single _ 1)` on
    `Rep.ofMulAction ℤ G (Fin (n+1) → G)` (`k[·]`) carriers → `MonoidAlgebra.single c (1 : ℤ)`: plain sed (all sites `(1 : ℤ)`-ascribed, so no
    coefficient-ring defaulting); three `private` helper *statements* changed (`resDualDiagCongr_inv_dsx_single'`,
    `dualValueEquiv_symm_dsx_inv_single`, `botRelabelNegCochain_dsx_inv_single`), the `erw [resDiagCongr_inv_single]` /
    `Rep.ofMulActionValueEquiv_symm_hom_single` / `show … from rfl` consumers re-elaborate unchanged. A `change … = (1 : k) from by … simp
    [Rep.standardComplex.ε, Finsupp.linearCombination_single]` still closes on the `MonoidAlgebra` carrier. (`CompatDeltaBothPosDiscStage2Pass`
    9 sites, `…Stage2PassNegOneBridge` 4, `SeamCtsEngineInputS` 3 on `(completeStandardResolution k G).complex.X 0` generators.)
  - `erw [resDiagCongr_inv_single, resDiagCongr_inv_single]` uninstantiated, after the sed (`Finsupp.lhom_ext'` → `MonoidAlgebra.lhom_ext'` too) →
    `(deterministic) timeout at whnf` at the `erw` **and** at column 0, then `(kernel) unknown constant` at every later use (translation-6
    caveat: `(resDiagCongr ?e ?m).inv.hom (MonoidAlgebra.single ?c ?r)` unifies at `default` against a `k[Fin (m+1) → H ⧸ ⊥]` carrier and
    whnf's `MonoidAlgebra`). Instantiate every argument: `erw [resDiagCongr_inv_single botQuotientEquiv (m + 1) c 1, resDiagCongr_inv_single
    botQuotientEquiv.symm (m + 1) _ 1]`; the following `funext i; simp only [relabelPi_symm_apply, MulEquiv.symm_apply_apply]` then leaves
    `⊢ e.symm ((relabelPi e (m+1)).symm c i) = c i` (`c` is typed at `((classifyingSpaceUniversalCover (H ⧸ ⊥)).obj _).V`) → `funext i; exact
    MulEquiv.symm_apply_apply botQuotientEquiv (c i)` (`_ _` gets `typeclass instance problem is stuck Mul ?m`). (`CompatDeflLayerBothProfinite`:
    `botFwdCoeff_botBwdCoeff`, `botBwdCoeff_botFwdCoeff`.)

### B.2 `Rep.standardComplex.ε` now factors through `coeffLinearEquiv`
- **Symptom:** `rewrite failed: Did not find … (Finsupp.linearCombination ?R ?v) (Finsupp.single ?a ?c)` in a
  goal `(Finsupp.linearCombination k fun _ => 1) (↑(MonoidAlgebra.coeffLinearEquiv k) (MonoidAlgebra.single c 1)) = …`.
- **Cause:** `Rep.standardComplex.ε` (`Mathlib/RepresentationTheory/Homological/Resolution.lean`) is now
  `(Finsupp.linearCombination _ fun _ ↦ 1) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap`.
- **Translation:** `rw [Finsupp.linearCombination_single, …]` →
  `simp only [LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]`
  (`LinearEquiv.coe_coe` is needed: the wrapper appears as `⇑↑(coeffLinearEquiv k)`).
  - For `ε` under a `change`: `change (Finsupp.linearCombination k (fun _ => (1 : k)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) (MonoidAlgebra.single g a) = a; simp only
    [LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply,
    MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, smul_eq_mul, mul_one]`.
  - CFT's `completeAugmentation k G` (`:= Rep.standardComplex.ε k G`): `simp [completeAugmentation, Rep.standardComplex.ε, …]`
    unfolds the `def` but leaves `(Hom.hom (ofHom { toLinearMap := (linearCombination k fun _ ↦ 1) ∘ₗ ↑(coeffLinearEquiv k), … })) (single e 1) = 1`.
    State the value for `ε` and transfer by `exact` (the two are `default`-defeq):
    `have h1 : (Rep.standardComplex.ε k G).hom.toLinearMap (MonoidAlgebra.single e (1 : k)) = 1 := by simp [Rep.standardComplex.ε, Finsupp.linearCombination_single]`
    then `exact h1` against the goal stated with `completeAugmentation`. For a general element the old `x c` (coefficient via `CoeFun`)
    becomes `x.coeff c`, and `change Finsupp.linearCombination k (fun _ => (1 : k)) x.coeff = _` is the `default`-defeq normal form of
    `(Rep.standardComplex.ε k G).hom.toLinearMap x`.
  - Under a `change`: the pre-bump `change Finsupp.linearCombination k (fun _ => 1) (single c 1) = …` fails (stuck `Module ?m`); write
    `change Finsupp.linearCombination k (fun _ => (1 : k)) ((MonoidAlgebra.coeffLinearEquiv k) (MonoidAlgebra.single c (1 : k))) = …` then
    `simp only [MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]` (`CompleteResolutionComparisonExplicit`:
    `fPos_zero_comp_augmentation`, `coaug_dualXIso_one`). Surjectivity of `ε`: `⟨MonoidAlgebra.single (fun _ => (1 : G)) r, by simp [Rep.standardComplex.ε]⟩` (`HomologyDuality`).
  - `Rep.indToCoind` goes through `coeffLinearEquiv` as well: `simp only [Rep.indToCoind, …, Finsupp.linearCombination_single, …]`
    leaves `(linearCombination k f) (↑(coeffLinearEquiv k) (MonoidAlgebra.single g 1)) a h = …`; add `LinearEquiv.coe_coe,
    MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single` before `Finsupp.linearCombination_single`; the last
    `LinearMap.codRestrict_apply` step then no longer fires (coercion seam) → `rfl` (`CoeffNormCoindBridge`, `indToCoind_val_indVMk`).
- **Seen in:** CFT/Foundations/StandardComplexGroupIso.lean (`standardComplexRelabelIso_hom_f_zero_comp_ε`);
  CompleteResolutionSeamExact, CompleteResolutionSeam, DualStandardComplexRelabelIso (`completeCoseam_one_eq`),
  CompleteStandardComplexGroupIso (`completeAugmentation_toLinearMap_eq_toDual`, `toDual_allOnes`, `relabelCompleteAugmentationSquare`).

### B.3 `Representation.linearizeOfMulActionIso_symm_apply` removed; `Rep.diagonalSuccIsoFree` refactored
- **Symptom:** `Unknown constant Representation.linearizeOfMulActionIso_symm_apply` in a `simp only`
  list; after dropping it the old `simp [Rep.μ_hom, linearizeTrivialIso_symm_apply]; erw
  [LinearizeMonoidal.μ_apply_single_single]` chain stops with `Did not find … (LinearizeMonoidal.μ ?X ?Y)
  (MonoidAlgebra.single ?x ?r ⊗ₜ …)` because `simp` already pushed the term to
  `(diagonalSuccIsoTensorTrivial k G 0).inv.hom (single g 1 ⊗ₜ single x r)`.
- **Cause:** `Mathlib/RepresentationTheory/Action.lean:251` — `linearizeOfMulActionIso` is literally
  `Representation.Equiv.mk (.refl ..) _`, so the `_symm_apply` lemma was deleted as redundant;
  `Rep.diagonalSuccIsoFree` now goes through `Rep.diagonalSuccIsoTensorTrivial` and
  `Rep.leftRegularTensorTrivialIsoFree` (`Rep/Basic.lean`, `Homological/Resolution.lean`).
- **Translation:** mirror Mathlib's own in-proof lemma `H` in `Rep.barComplex.d_comp_diagonalSuccIsoFree_inv_eq`
  (`Homological/Resolution.lean:360-390`): `simp only [Rep.diagonalSuccIsoFree, Rep.diagonalSuccIsoTensorTrivial,
  Iso.trans_inv, Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Representation.linearizeOfMulActionIso,
  Representation.Equiv.mk_symm, LinearEquiv.refl_symm, Representation.Equiv.mk_apply, LinearEquiv.refl_apply]`,
  then `rw [Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single f g r]`,
  `simp only [Action.tensorObj_V, Rep.tensor_V, Rep.tensor_ρ]`, then one `erw` per lemma:
  `erw [LinearEquiv.refl_apply (R := k) (M := MonoidAlgebra k (Action.ofMulAction G G).V)]` (simp's
  `LinearEquiv.refl_apply` does not fire on the `(Action.ofMulAction G G).V` vs `G` carrier),
  `erw [LinearizeMonoidal.μ_apply_single_single]`, `erw [linearizeMap_single]`,
  `erw [Action.diagonalSuccIsoTensorTrivial_inv_hom_apply]`. Result: `MonoidAlgebra.single (g • Fin.partialProd f) r`.
- **Forward direction** (`Representation.linearizeOfMulActionIso_apply` is gone too): a pre-bump proof of
  `(diagonalSuccIsoFree k H 0).hom.hom (single g a) = …` that unfolded through `linearizeOfMulActionIso_apply`, `Rep.δ_def`,
  `linearizeTrivialIso_apply` should **not** be re-unfolded. CFT already has the generator formula
  `CFT.Foundations.diagonalSuccIsoFree_hom_hom_single (n) (x) : (diagonalSuccIsoFree k G n).hom.hom (MonoidAlgebra.single x 1)
  = Finsupp.single (fun i => (x i.castSucc)⁻¹ * x i.succ) (MonoidAlgebra.single (x 0) 1)` (`DiagonalHomEquivComp.lean`); reduce to it
  by linearity: `rw [show single g a = a • single g 1 by rw [MonoidAlgebra.smul_single', mul_one], map_smul,
  diagonalSuccIsoFree_hom_hom_single]`, then `Finsupp.smul_single, MonoidAlgebra.smul_single', mul_one`.
- **Seen in:** CFT/Foundations/CorestrictionBar.lean (`barResolution_π_f_zero_single`),
  CFT/ProfiniteCohomology/HomologyBarResolutionBridge.lean (`diagonalSuccIsoFree_inv_hval`),
  CFT/Foundations/DiagonalHomEquivComp.lean (`diagonalSuccIsoFree_inv_hom_single`, the `g = 1, r = 1` case),
  CFT/Foundations/CompleteResolutionTateBridge.lean (`diagonalSuccIsoFree_hom_single`, forward direction).
  Pending (BLOCKED): CFT/ProfiniteCohomology/HomologyRestrictionShapiroDesc.lean:2015,:2040 (`bump-final-green-5`).

### B.4 `Rep k G` is a standalone structure; `Mathlib.RepresentationTheory.Rep` split (recorded, no break so far)
- `Mathlib/RepresentationTheory/Rep/Basic.lean:30`: `structure Rep … where V : Type w; [hV1 : AddCommGroup V];
  [hV2 : Module k V]; ρ : Representation k G V` — no longer `Action (ModuleCat k) G`. `A.V` is a bare
  type, `Rep.of ρ` is an `abbrev`, homs are `Rep.Hom` wrapping an `IntertwiningMap` (`Rep.Hom.hom` is how the
  pretty-printer now shows `f.hom`; `Rep.hom_comp` is unchanged and `rfl`, `Rep/Basic.lean:107`).
  `Mathlib/RepresentationTheory/Rep.lean` split into `Rep/Basic.lean`, `Rep/Iso.lean`, `Rep/Res.lean`
  (import paths only). No repaired module needed a statement change for this; downstream `Action`-API
  uses (`A.V` as a `ModuleCat`, `.hom` on `Rep` morphisms as a `LinearMap`) may.
- `Representation.mem_invariants` now takes `ρ` explicitly (`mem_invariants _ _`).
- **`(Rep.resFunctor f).map p` → `Rep.resMap f p`** (`Mathlib/RepresentationTheory/Rep/Res.lean:32`:
  `@[expose, implicit_reducible] def resMap {X Y} (f : H →* G) (p : X ⟶ Y) : of (X.ρ.comp f) ⟶ of (Y.ρ.comp f) := ofHom ⟨p.hom, _⟩`,
  and `resFunctor f` has `map := resMap f`).
  - **Symptom:** after `simp only [Rep.ofHom, Rep.hom_comp, ConcreteCategory.hom_ofHom, IntertwiningMap.coe_mk, …]` the goal still shows
    `(Hom.hom (resMap f (eqToHom ⋯))) (…)`, and the following `exact HEq.trans (hom_eqToHom_apply _ _) (HEq.symm (hom_eqToHom_apply _ _))`
    fails with `don't know how to synthesize placeholder for argument h`.
  - **Cause:** pre-bump the functor's `map` field was an anonymous `ofHom ⟨…⟩` that the simp set unfolded; the named `def` is not
    unfolded by `simp`. The new simp lemmas `Rep.resMap_hom_apply` / `Rep.resMap_hom_toLinearMap` (`rfl`) do **not** fire unaided:
    their `DFunLike.coe` is typed at `IntertwiningMap (M.ρ.comp f) (N.ρ.comp f)`, the goal's at `(Rep.res f M).ρ` (A.1 seam).
    `Rep.res_map_hom_toLinearMap` is a deprecated alias of `Rep.resMap_hom_toLinearMap` (warning only, E.2).
  - **Translation:** add `Rep.resMap` (the `def` itself) to the `simp only` list right before `Rep.ofHom`
    (`simp only […, Rep.resMap, Rep.ofHom, Rep.hom_comp, ConcreteCategory.hom_ofHom, …]`), after which the old chain fires unchanged.
    Where a single `resMap` layer must be evaluated, one **fully instantiated** `erw [Rep.resMap_hom_apply (f := H.subtype) (p) (x)]`
    (bare `erw [Rep.resMap_hom_apply]` gets `typeclass instance problem is stuck Monoid ?m`; rewrite only the innermost layer).
    A wrapped `eqToHom`: local `have hres : ∀ … (e : X = Y) (y : Rep.res f X), (Rep.resMap f (eqToHom e)).hom y ≍ y := by intros; subst e; rfl`.
  - `Rep.res` itself is now an `abbrev` over the standalone structure: `Rep.res (MonoidHom.id G) X ≡ X` is still `rfl` (`Rep.res_id`) but
    term-mode `.trans` chains across it under a functor or cokernel now `isDefEq`/`whnf`-time out (see the A.1 addenda row).
  - **Seen in:** CFT/Foundations/InflationRestrictionGroupChange.lean (`conjEndo_conjH1Change`, `invSESbChangeτ₂_id_hom`),
    CFT/Foundations/ShapiroStdChangeOfGroup.lean (`stdChangeOfGroupChainMap_lifts_id`).

### B.5 `groupHomology.coinvariantsMk_comp_H0Iso_inv_apply` (and `H0π_comp_H0Iso_hom_apply`) now state `Coinvariants.mk A.ρ x` directly
- **Symptom:** `rw [coinvariantsMk_comp_H0Iso_inv_apply]` — `Did not find an occurrence of the pattern
  (ConcreteCategory.hom (H0Iso ?A).inv) ((Coinvariants.mk (ρ ?A)) ?x)` in a goal containing
  `(H0Iso A).inv.hom (((coinvariantsMk k H₁).app A).hom x)`.
- **Cause:** `Mathlib/RepresentationTheory/Homological/GroupHomology/LowDegree.lean`: the
  `@[elementwise (attr := simp)]` lemmas `coinvariantsMk_comp_H0Iso_inv`, `H0π_comp_H0Iso_hom` are
  generated with the simp-normalised LHS `(H0Iso A).inv (Coinvariants.mk A.ρ x)`; pre-bump the LHS was
  `((coinvariantsMk k G).app A).hom x`, so CFT first rewrote *into* that form with `show … from rfl`.
  Post-bump that step moves the goal away from the pattern (and the two forms are only `default`-defeq, A.1).
- **Translation:** drop the `show Representation.Coinvariants.mk A.ρ x = ((coinvariantsMk k H₁).app A).hom x
  from rfl` step and the trailing `rfl`:
  before `rw […, show mk A.ρ x = ((coinvariantsMk k H₁).app A).hom x from rfl, coinvariantsMk_comp_H0Iso_inv_apply, …]; rfl`
  after  `rw […, coinvariantsMk_comp_H0Iso_inv_apply, H0π_comp_map_apply, H0π_comp_H0Iso_hom_apply]`.
- **Seen in:** CFT/Foundations/HomologyGroupIsoBase.lean; confirmed in `HomologyRestrictionBaseTransferSum` (`homologyRes_zero_H0Iso_coinv`),
  `HomologyDoubleCoset` (`corHomology_res_zero_H0Iso`, `dcTermHomology_zero_H0Iso`), `HomologyMackeyInvariantsSideBaseAssembly` (keep a trailing
  `rfl` only if the two sides still differ by a `def` such as `indUnitCoeff`).

---

## C. Mathlib: continuous cohomology redefined (commit `3d85a6f48b`, #41144)

### C.1 `Mathlib.Algebra.Category.ContinuousCohomology.Basic` (deleted) → `CFT.ProfiniteCohomology.ContinuousCohomologyBasic` (vendored copy)
- **Symptom:** `error: no such file or directory (error code: 2)` for
  `Mathlib/Algebra/Category/ContinuousCohomology/Basic.lean`, then `bad import` for every downstream
  CFT module (903 modules; 44 failed through this root alone).
- **Cause:** the module was deleted and continuous cohomology re-done over a new category `TopRep k G`
  (`Mathlib/RepresentationTheory/Continuous/TopRep.lean`) in
  `Mathlib/RepresentationTheory/Homological/ContCohomology/{Basic,Functoriality,LowDegree,Sha}.lean`.
  **Not a rename**: the functor `continuousCohomology R G n : Action (TopModuleCat R) G ⥤ TopModuleCat R`
  became the abbrev `continuousCohomology (n : ℕ) (A : TopRep k G) : TopModuleCat k`.
  `ContinuousCohomology.{Iobj, I, const, MultiInd.functor, MultiInd.d, MultiInd.complex, invariants,
  homogeneousCochains, kerHomogeneousCochainsZeroEquiv, continuousCohomologyZeroIso}` have **no
  functor-valued replacement** (object-level analogues: `TopRep.coind₁`/`coind₁Functor`, `coind₁ι`,
  `resolutionX/d/resolution`, `invariants`/`invariantsFunctor`, `homogeneousCochains (X : TopRep k G)`;
  functoriality is `ContinuousCohomology.map (φ : H →ₜ* G) (f : res φ X ⟶ Y) (n : ℕ)`). Bridge:
  `TopRep.TopRepEquivActionTop : TopRep k G ≌ Action (TopModuleCat k) G` (TopRep.lean:213).
- **Decision (option b):** CFT vendors the deleted file verbatim as
  `CFT/ProfiniteCohomology/ContinuousCohomologyBasic.lean` (same namespaces and names incl.
  `_root_.continuousCohomology`; module-system keywords dropped; one 3-line elaboration-order fix
  `(ContinuousLinearMap.const R G (M := X.V)).cont` inside `kerHomogeneousCochainsZeroEquiv.continuous_invFun`).
  700 references / 74 files use the functor on `Action (TopModuleCat k) G` objects; adopting `TopRep`
  would change every one of those *statements*, which is beyond mechanical translation.
- **Translation:** in the five direct importers `import Mathlib.Algebra.Category.ContinuousCohomology.Basic`
  → `import CFT.ProfiniteCohomology.ContinuousCohomologyBasic`. Nothing else. **Never import**
  `Mathlib.RepresentationTheory.Homological.ContCohomology.*` or `Mathlib.RepresentationTheory.Continuous.TopRep`
  into CFT: the same root name `continuousCohomology` is declared there (duplicate-declaration error).
  No *named* Mathlib module CFT imports transitively pulls those in (checked at `b0df0c4b`) — **but the umbrella
  `import Mathlib` does.**
- **Corollary — `import Mathlib` is forbidden in CFT.** `Mathlib.lean` (`b0df0c4b:6609-6612`) imports
  `Mathlib.RepresentationTheory.Homological.ContCohomology.{Basic,Functoriality,LowDegree,Sha}` and `…Continuous.TopRep`.
  - **Symptom:** `error: CFT/ProfiniteCohomology/Tate.lean:6:0: import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
    failed, environment already contains 'continuousCohomology' from CFT.ProfiniteCohomology.ContinuousCohomologyBasic` — reported at
    the **first `import` line** of a module that names neither file. The module that pulls it in (`UniversalNorms.lean:6`, the only
    bare `import Mathlib` in CFT, pre-bump too) is green on its own; the clash surfaces in the first module importing both it and
    (transitively) the vendored copy (`ProfiniteCohomology.Tate`, 734 downstream). Diagnostic: grep `^import Mathlib$` under `CFT/`, or
    read `.lake/build/ir/CFT/Part/Module.setup.json` `importArts` for `ContCohomology`.
  - **Translation:** replace `import Mathlib` by the modules the file actually uses (`#min_imports` on a copy, or iterate on
    `Unknown identifier`; `Mathlib.Tactic` is safe). Landed for `UniversalNorms` by `bump-catalogue-consolidate-1-1-11-1`.
  - **Knock-on:** every module downstream of `UniversalNorms` that silently relied on the blanket import loses identifiers —
    `Unknown identifier PontryaginDual` / `PontryaginDual.map` / `Circle` (27 errors, `PontryaginColimitLimit`) →
    `import Mathlib.Topology.Algebra.PontryaginDual`; `Unknown identifier continuous_zsmul` (`Duality/FiniteLayerCompact` and 5 more) →
    `import Mathlib.Topology.Algebra.Group.ZPow` (see E.4). Always one `import` line; grep `.lake/packages/mathlib/Mathlib` for the definition.
- **Seen in:** CFT/ProfiniteCohomology/{TopologicalModels,Inflation,ColimitBridge,DiscreteHomogeneousCochains,ContinuousInducedAcyclic}.lean;
  corollary: CFT/ProfiniteCohomology/{UniversalNorms,Tate,PontryaginColimitLimit}.lean

### C.2 `TopModuleCat` coercion now goes through `toModuleCat` (`↑X.V.toModuleCat`)
- **Symptom:** goals print `↑((MultiInd.functor k H n).obj (discreteModel B)).V.toModuleCat` where they
  used to print `↑(...).V`; `rw` with a lemma stated over `↑X.V` reports `Did not find an occurrence`
  with the A.1 note; `failed to synthesize ContinuousConstSMul R ↑X.V.toModuleCat` when an implicit
  module argument is left to unification inside a structure-instance field.
- **Cause:** `Mathlib/Algebra/Category/ModuleCat/Topology/Basic.lean`: `TopModuleCat R` now `extends
  ModuleCat R`, `CoeSort` is `fun M ↦ M.toModuleCat`, `TopModuleCat.of R M := ⟨↧M⟩`. Combined with A.1.
- **Translation:** proofs only. `set_option backward.isDefEq.respectTransparency false in` before the
  docstring (A.1 translation 5) — alone it repaired all errors in `Inflation` (2),
  `DiscreteContinuousComparison` (4), `ContinuousExtensionClass` (7), `FunctorLimit` (9 incl. the
  `ConcreteCategory.hom ?g (ConcreteCategory.hom ?f ?x)` and `unsolved goals after simp` shapes),
  `ContinuousCohomologyTransport` (2), `ColimitBridge` (8 declarations, incl. the `@IsIso … ?f` rewrite
  whose `(ModuleCat.moduleCategory k)` instance args would not unify), `FiniteDiscreteComparison` (1),
  `FiniteGroupCohomology` (2), `Colimit`, `JointSurjectivity`, `RestrictionColimit`, `ContinuousRestriction`,
  `LayerTransportColimHomology`, `UContCochainLayerColim`, `ContinuousChangeCompat`. When an implicit type
  is not inferred, name it: `ContinuousLinearMap.const R G (M := X.V)`.
- **Seen in:** the modules above, and `ContinuousInducedAcyclic` (`coindExtra_succ`, `resContIndIso`;
  placed after any `open … in`).

### C.3 `IsQuotientMap.of_surjective_continuous` → `Topology.IsQuotientMap.of_surjective_continuous`
- **Symptom:** `Unknown identifier IsQuotientMap.of_surjective_continuous`.
- **Cause:** `Mathlib/Topology/Separation/Hausdorff.lean:691` declares it inside `namespace Topology`.
- **Translation:** write it fully qualified, or `open Topology in`.
- **Seen in:** CFT/ProfiniteCohomology/FunctorLimit.lean:458.

### C.4 `simp [ContinuousLinearMap.compLeftContinuous …]` no longer reduces to the underlying application
- **Symptom:** `Type mismatch: After simplification, term h2 has type ((AddMonoidHom.compLeftContinuous H
  ↑(TopModuleCat.Hom.hom g).toAddMonoidHom ⋯) (g'c p)) h = 0 but is expected to have type
  (TopModuleCat.Hom.hom g) ((g'c p) h) = 0` (`simpa [gcm, contMapFunctor] using h2`).
- **Cause:** `ContinuousLinearMap.compLeftContinuous` (`Mathlib/Topology/ContinuousMap/Algebra.lean:594`) is
  unchanged; simp now unfolds the coercion only to the `__ := g.toLinearMap.toAddMonoidHom.compLeftContinuous …`
  parent projection, on which `AddMonoidHom.compLeftContinuous_apply` does not fire (a `TopModuleCat.Hom.hom`
  coercion consequence, C.2).
- **Translation:** the sides are definitionally equal: `simpa [gcm, contMapFunctor] using h2` → `exact h2`.
- **Seen in:** CFT/ProfiniteCohomology/ContinuousCochainShortExact.lean (`contMapFunctor_preservesKernel`).

---

## D. Mathlib: kernels / cokernels / homology API

### D.1 `CategoryTheory.Limits.kernel.congr f g h` → `kernelIsoOfEq h` (and `cokernel.congr` → `cokernelIsoOfEq`)
- **Symptom:** `Function expected at kernel.congr ?m.175 but this term has type kernel ?m.171 ≅ kernel ?m.172`
  (plus a deprecation warning pointing at `kernelIsoOfEq`).
- **Cause:** Mathlib `cb2b8fd9a5` (#41316) removed the duplicate `kernel.congr (f g) (h)`; only
  `alias kernel.congr := kernelIsoOfEq` (deprecated 2026-07-03) survives, and `f g` are now implicit, so
  `kernel.congr _ _ h` applies the iso to two placeholders. (`Mathlib/CategoryTheory/Limits/Shapes/Kernels.lean:393`, `:908`.)
- **Translation:** `kernel.congr _ _ h` → `kernelIsoOfEq h`; `cokernel.congr _ _ h` → `cokernelIsoOfEq h`.
  ```lean
  -- before
  (tateSC1 A).homologyIsoKernelDesc ≪≫ kernel.congr _ _ (tateDescEq A) ≪≫ kernelIsIsoComp …
  -- after
  (tateSC1 A).homologyIsoKernelDesc ≪≫ kernelIsoOfEq (tateDescEq A) ≪≫ kernelIsIsoComp …
  ```
  When neither endpoint is inferable from `h` — the middle of a `≪≫` chain whose `h : (Subobject.ofLE _ _ h.le ≫
  (imageSubobject g).arrow) = (imageSubobject f).arrow` does not pin the cokernel endpoints (pre-bump both morphisms
  were spelled out as the explicit `f g` arguments) — name the implicits:
  `cokernelIsoOfEq (f := (imageSubobject f).arrow) (g := arrowIso.hom ≫ (imageSubobject g).arrow) (Subobject.ofLE_arrow h.le).symm`;
  the outer two are plain `cokernelIsoOfEq h`.
- **Seen in:** CFT/Foundations/Tate.lean; CFT/Foundations/AcyclicResolution.lean:6023-6033 (`cokernelIsoOfImageSubobjectEq`,
  three chained `cokernel.congr`); CFT/ProfiniteCohomology/ContinuousInfResRecSES.lean:128 (`kernel.congr _ _ h` → `kernelIsoOfEq h`),
  :748-749 (`← Category.assoc (kernel.congr _ _ _).hom]; erw [kernel.congr_hom, kernel.lift_ι]` → `← Category.assoc (kernelIsoOfEq
  _).hom]; erw [kernelIsoOfEq_hom_comp_ι]`); CFT/ProfiniteCohomology/ContinuousInfResShiftLayerLeft.lean:315 — the endpoints had to
  be named because `h` is a `.symm` of a `NatTrans.app` equation: `kernelIsoOfEq (f := inf …) (g := (layerInfResShiftInf B (m + 2)
  U).app V) h.symm`. No pending site remains (`bump-final-green-13-3`).

### D.2 `kernel.congr_hom` → `kernelIsoOfEq_hom_comp_ι` / `lift_comp_kernelIsoOfEq_hom`
- **Symptom:** `Unknown constant CategoryTheory.Limits.kernel.congr_hom`.
- **Cause:** same commit; `kernelIsoOfEq` is not defined by `kernel.lift`, so there is no unfolding lemma.
  The API is the `@[reassoc (attr := simp)]` family (`Kernels.lean:400-425`): `kernelIsoOfEq_hom_comp_ι`,
  `kernelIsoOfEq_inv_comp_ι`, `lift_comp_kernelIsoOfEq_hom`, `lift_comp_kernelIsoOfEq_inv`, `kernelIsoOfEq_refl`,
  `kernelIsoOfEq_trans`, and the `π_comp_cokernelIsoOfEq_hom`, `cokernelIsoOfEq_hom_comp_desc`, … duals.
- **Translation:** every pre-bump use was `rw [kernel.congr_hom]; exact kernel.lift_ι _ _ _`, i.e.
  `(kernel.congr _ _ h).hom ≫ kernel.ι _` → `exact kernelIsoOfEq_hom_comp_ι _`. If the `kernel.lift` form is
  genuinely needed: `(kernelIsoOfEq h).hom = kernel.lift _ (kernel.ι _) (by simp [← h]) := by ext; simp`.
- **Seen in:** CFT/Foundations/Tate.lean:909,:1038; ContinuousInfResShiftLayerLeft.lean:344 (`rw [kernel.congr_hom]; erw
  [kernel.lift_ι]` → `erw [kernelIsoOfEq_hom_comp_ι]`), ContinuousInfResRecSES.lean:749. No pending site remains.

### D.3 `LinearMap.coeFn_sum` → `LinearMap.coe_sum`
- **Symptom:** `Unknown constant LinearMap.coeFn_sum`.
- **Cause:** already a deprecated alias at `fabf563a`; removed by `5ad5d52286` (#41178). `LinearMap.coe_sum`
  (`@[simp, norm_cast]`) and `LinearMap.sum_apply` are unchanged.
- **Translation:** drop-in rename.
  ```lean
  -- before
  simp only [Representation.norm, LinearMap.coeFn_sum, Finset.sum_apply, map_sum]
  -- after
  simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply, map_sum]
  ```
- **Seen in:** CFT/Foundations/Tate.lean:218; CFT/ProfiniteCohomology/TateCohomologyZeroNat.lean:78,:352; CFT/ProfiniteCup/DeflationFiberSum.lean
  (all green). Pending (BLOCKED): CFT/TateNakayama/Theorem.lean:1355, CFT/FiniteReciprocity/Explicit.lean:1560.

### D.4 `ComplexShape.embeddingUpIntLE` is now `Embedding.mk'` + `@[simps!]`
- **Symptom:** `simp [ComplexShape.embeddingUpIntLE]; ring` leaves
  `(ComplexShape.Embedding.mk' (down ℕ) (up ℤ) (fun n ↦ -1 - ↑n) ⋯ ⋯).f (1 + n) = -2 - ↑n`.
- **Cause:** `Mathlib/Algebra/Homology/Embedding/Basic.lean:257`: the generated `embeddingUpIntLE_f` is the simp
  lemma; unfolding by hand exposes `mk'`, whose `.f` projection is blocked at `.implicit` by the proof
  arguments (A.1 again). Likewise `(ComplexShape.Embedding.mk' …).IsRelIff` fails to synthesize in `TotalComplexQuasiIso`.
- **Translation:** do not unfold: `by simp; ring` (or `simp only [ComplexShape.embeddingUpIntLE_f]; ring`).
  Verified (three sites in `TateNegHomologyIsoSc`, now green).
  For the `IsRelIff` instance on an `Embedding.mk'` (`instance : (embLE N).IsRelIff := by dsimp only [embLE]; infer_instance`
  fails to synthesize; `Basic.lean:111`'s `mk'` instance is keyed on proof arguments that block unification at `.implicit`,
  and Mathlib itself puts `set_option backward.isDefEq.respectTransparency false in` on `(embeddingUpIntLE p).IsRelIff`):
  write the one-field `Prop` instance directly — `instance (N : ℕ) : (embLE N).IsRelIff where rel' _ _ h := h`
  (`rel'` is the reverse implication, the identity for an `mk'` built with `Iff.rfl`; for a non-trivial `iff` use `(iff _ _).2 h`).
- **Seen in:** CFT/Duality/TateNegHomologyIsoSc.lean:86-90; CFT/Foundations/TotalComplexQuasiIso.lean:226 (`IsRelIff`, green).
- Confirmed: `(by simp [ComplexShape.embeddingUpIntLE]; omega)` → `(by simp; omega)` (2 sites, `CompleteStandardHomCrossConnectData`).

### D.5 `colimit.map_desc α c` → `colimit.map_desc c α` (argument order)
- **Symptom:** `Application type mismatch: The argument α has type F ⟶ G but is expected to have type Cocone ?m`
  in `colimit.map_desc α`.
- **Cause:** `Mathlib/CategoryTheory/Limits/HasLimits.lean:315`: `colimit.map_desc` is now generated by
  `@[to_dual … map_desc]` from `limit.lift_map (c : Cone F) (α : F ⟶ G)`, so the cocone comes first.
- **Translation:** `colimit.map_desc α c` → `colimit.map_desc c α`. Related: `rw [hpost]` on
  `G'.map (colimMap α)` vs `G'.map (colim.map α)` → `rw [← colimMap_eq, hpost]` (A.1).
- **Seen in:** CFT/ProfiniteCohomology/UContCochainLayerColim.lean (`isColimitPrecomposeOfColimMapIso`),
  CFT/ProfiniteCohomology/WhiskerEvalColim.lean.

### D.6 `colimit.pre_map` — `α : F ⟶ G` → `α : G ⟶ F` (named functor arguments read off the `limit` statement)
- **Symptom:** `Application type mismatch: The argument finiteLayerSystemNatTrans S.X₂ S.X₃ S.g i.toNat has type
  finiteLayerSystem S.X₂ … ⟶ finiteLayerSystem S.X₃ … but is expected to have type finiteLayerSystem S.X₃ … ⟶ finiteLayerSystem S.X₂ …`
  at `colimit.pre_map (F := …X₂…) (G := …X₃…) (α := …)`.
- **Cause:** `Mathlib/CategoryTheory/Limits/HasLimits.lean:572`: `colimit.pre_map` is now generated by `@[to_dual pre_map]` from
  `limit.map_pre {F G} (α : F ⟶ G) (E) : lim.map α ≫ limit.pre G E = limit.pre F E ≫ lim.map (whiskerLeft E α)`. The dual keeps the
  *names* `F`/`G` but flips the arrow: `colimit.pre_map {F} {G} (α : G ⟶ F) (E) : colimit.pre G E ≫ colim.map α = colim.map (E.whiskerLeft α)
  ≫ colimit.pre F E` (also `colimMap` → `colim.map`, `rfl`). Pre-bump it was a hand-written `colimit.pre_map {F G} (α : F ⟶ G)`.
- **Translation:** swap the two named functor arguments; positional `α`/`E` and the `have` statement are unchanged:
  `colimit.pre_map (F := A) (G := B) (α := φ) E` → `colimit.pre_map (F := B) (G := A) (α := φ) E` for `φ : A ⟶ B`. Same family as D.5:
  every `colimit.*` lemma now derived by `to_dual` from a `limit.*` lemma may have its named arguments read off the *limit* statement.
- **Seen in:** CFT/ProfiniteCohomology/TateLES.lean (`tateProfinitePadicLES_exact₃_pos`, `tateProfiniteLES_exact₁_w_pos`,
  `tateProfiniteLES_exact₁_pos`).

---

## E. Mathlib: small mechanical renames

### E.1 `DoubleCoset.out_eq' H K q` → `DoubleCoset.out_eq' q` (also `eq`, `eq''`: subgroups implicit)
- **Symptom:** `Application type mismatch: The argument U has type Subgroup G but is expected to have type DoubleCoset.Quotient ?m ?m`.
- **Cause:** `Mathlib/GroupTheory/DoubleCoset.lean:121-129`: `eq'' {a b} {H K}`, `eq {H K} {a b}`, `out_eq' {H K} (q)`.
  `DoubleCoset.mk H K a` unchanged.
- **Translation:** `DoubleCoset.out_eq' U V q` → `DoubleCoset.out_eq' q`; `rw [DoubleCoset.eq]` needs no change.
- **Seen in:** CFT/Foundations/DoubleCoset.lean:76,319,320,357; CFT/Foundations/ChangeCompat.lean:2339 (`res_comp_cor`) and
  CFT/ProfiniteCohomology/HomologyDoubleCoset.lean:378,379,405 — both landed as the drop-in predicted.

### E.2 Deprecations that are warnings only (leave for a post-migration cleanup)
- `LinearEquiv.ofLinear` → `LinearEquiv.ofLinearMap`; `kernel.congr` → `kernelIsoOfEq`;
  `Representation.ofMulAction_apply` → `coeff_ofMulAction`; `MonoidAlgebra.coeff_single_apply`;
  `Rep.res_map_hom_toLinearMap` → `Rep.resMap_hom_toLinearMap` (B.4).
- **Exception (eighth consolidation):** `LinearEquiv.ofLinear_apply` inside a `simp only` set is *not* warnings-only when
  the term was built through a Mathlib definition that now unfolds to `ofLinearMap` (e.g. `CharacterModule.congr`): the
  deprecated lemma silently never fires. Replace by `LinearEquiv.coe_ofLinearMap`. See the A.1 eighth-consolidation row;
  seen in `ClassFormations/ReciprocityNakayama:157`.

### E.3 `Finsupp.mapDomain_apply (hf : f.Injective) x a` → `Finsupp.mapDomain_apply_of_injective hf x a`
- **Symptom:** `rw [Finsupp.mapDomain_apply (relabelPi e n).injective]` → `Did not find an occurrence of the pattern
  (Finsupp.mapDomain ?m ?x) ?b` (note the **metavariable in the function slot**) although `mapDomain (relabelPi e n) F ((relabelPi e n) c)`
  is visibly in the goal. No `Unknown identifier`; the A.1 note may also print — a red herring, the option does not help.
- **Cause:** Mathlib #43610 (`Mathlib/Data/Finsupp/Basic.lean:270-275`): the name `mapDomain_apply` was **reused** for the unconditional
  sum formula `mapDomain_apply (f) (x) (b) : mapDomain f x b = x.sum fun a m ↦ single (f a) m b`; the injective statement is
  `@[simp] mapDomain_apply_of_injective {f} (hf) (x) (a)`. Passing `hf` as the explicit `f` elaborates (it is just a function) and
  produces the meaningless pattern. No deprecated alias, so no warning.
- **Translation:** drop-in rename, same explicit arguments: `Finsupp.mapDomain_apply hf` → `Finsupp.mapDomain_apply_of_injective hf`
  (`Finsupp.mapDomain_equiv_apply` for `f : α ≃ β` is unchanged). Grep CFT for `mapDomain_apply` with an injectivity argument.
- **Seen in:** CFT/Foundations/CompleteResolutionTateBridgeGroupIsoRelabel.lean, CompleteResolutionTateBridgeNegOne (found independently
  by four repairs).

### E.4 `continuous_zsmul` / `continuous_zpow` moved to `Mathlib.Topology.Algebra.Group.ZPow`
- **Symptom:** `Unknown identifier `continuous_zsmul``.
- **Cause:** split out of `Mathlib/Topology/Algebra/Group/Basic.lean` into the new file `Mathlib/Topology/Algebra/Group/ZPow.lean`,
  which `Topology.Algebra.Module.Basic` no longer imports. Not a rename. Surfaced when `import Mathlib` was removed (C.1 corollary).
- **Translation:** `import Mathlib.Topology.Algebra.Group.ZPow`.
- **Seen in:** CFT/Duality/FiniteLayerCompact.lean and five more modules below `UniversalNorms`.

### E.5 `List.TFAE.out i j` indices are now 1-based
- **Symptom:** `could not synthesize default value for parameter 'h₂' using tactics`, `Tactic rfl failed: … [2 - 1]? …`, and the
  message `TFAE indices start at 1.` at `((Rep.resFunctor ψ).exact_tfae.out 0 2).mp`.
- **Cause:** `Mathlib/Data/List/TFAE.lean:52-61`: `TFAE.out h i j` reads `l[i - 1]?` / `l[j - 1]?` and requires `i ≠ 0`, `j ≠ 0`
  (matches the `tfae` tactic numbering).
- **Translation:** add one to every index: `.out 0 2` → `.out 1 3`.
- **Seen in:** CFT/ProfiniteCohomology/HomologyRestrictionShapiroDesc.lean.

### E.6 `Abelianization.lift` now under `[Group A] [IsMulCommutative A]` — do not unfold it in `simp`
- **Symptom:** `unsolved goals … g (Additive.ofMul (Abelianization.of x)) = Multiplicative.toAdd (({ toFun := fun f ↦
  QuotientGroup.lift (commutator G) f ⋯, invFun := …, … }.symm …) x)` after `simp […, Abelianization.lift]`.
- **Cause:** `Mathlib/GroupTheory/Abelianization/Defs.lean`: the section variable became `[Group A] [IsMulCommutative A]` (was
  `[CommGroup A]`) and `CommGroup (Abelianization G)` is `deriving`; the unfolded `Equiv` literal's instance path no longer matches the
  goal's at `implicit` transparency (A.1), so `Equiv.coe_fn_symm_mk` does not fire.
- **Translation:** use the `rfl` simp lemmas instead of unfolding: `simp [precomp, E, Abelianization.lift]` →
  `simp [precomp, E, Abelianization.lift_symm_apply]` (also `Abelianization.coe_lift_symm`, `lift_apply_of`), or `funext g; ext x; rfl`.
- **Seen in:** CFT/Foundations/HMinusTwo.lean (`homAbelianizationAddEquiv`).

### E.7 `QuotientGroup.quotientQuotientEquivQuotient_symm_mk` / `_apply_mk` (new `rfl` simp lemmas)
- **Symptom:** `rw [MulEquiv.symm_apply_eq]; simp [QuotientGroup.quotientQuotientEquivQuotient]` on
  `(quotientQuotientEquivQuotient N M h).symm (mk x) = mk (mk x)` leaves `↑h = QuotientGroup.map (V.subgroupOf H) (U.subgroupOf H) (MonoidHom.id H) _ ↑h`.
- **Cause:** A.1 on the `subgroupOf`-coerced `QuotientGroup.map_mk` residue; Mathlib `GroupTheory/QuotientGroup/Basic.lean:352,357` now ships
  `quotientQuotientEquivQuotient_symm_mk (x : G) : (quotientQuotientEquivQuotient N M h).symm (x : G ⧸ M) = (x : G ⧸ N)` and `_apply_mk`.
- **Translation:** replace the tactic block by the term `QuotientGroup.quotientQuotientEquivQuotient_symm_mk _ _ _ h`
  (or append `exact (QuotientGroup.map_mk (V.subgroupOf H) (U.subgroupOf H) (MonoidHom.id H) _ h).symm`).
- **Seen in:** CFT/ProfiniteCohomology/HomologyDeflationTransitionBridgeCorLayer.lean (`corLayerBridgeT_mk`), CorLayerCoeffTransport.

### E.8 `Mathlib.CategoryTheory.Filtered.Final` is no longer in CFT's transitive import closure
- **Symptom:** `Unknown constant `CategoryTheory.IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful`` at
  `exact IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful _ hex`, as the module's *only* error.
- **Cause:** the declaration still exists, unchanged, in `Mathlib/CategoryTheory/Filtered/Final.lean:176`; the module only
  imported `CFT.ClassFormations.TateLESLimitExactInput` / `TateLESLimitExact` and relied on some Mathlib module in that
  closure re-exporting `Filtered.Final`. Under the module system at `b0df0c4b` (`Mathlib.CategoryTheory.Limits.Final` now
  `public import`s only `Filtered.Basic`), nothing in the closure pulls it in any more. Same family as the C.1 knock-on
  (lost transitive imports), but not caused by the `import Mathlib` removal.
- **Translation:** add `import Mathlib.CategoryTheory.Filtered.Final` to the module (statement- and proof-preserving; a plain
  import, not a re-resolution). Other CFT modules (`ProfiniteCohomology/LayerShortExact`, `HSideLimit`, `ClosedSubgroupCofinal`, …)
  already import it directly.
- **Seen in:** CFT/ClassFormations/NegOneUNKernelLayerDiagram.lean, CFT/ClassFormations/TateLESLimitExactZero.lean.

- **E.8 family, further modules (same translation — add the plain import; the declarations are unchanged upstream):**
  `CategoryTheory.Limits.IsColimit.eq_iff'` (`Invalid field eq_iff': The environment does not contain …` + a cascading `rcases … is not an
  inductive datatype`; `Mathlib/CategoryTheory/Limits/ConcreteCategory/Filtered.lean:36`) → `import
  Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered` — `ProfiniteCohomology/TateConnecting`; `Concrete.colimit_rep_eq_zero`
  (`Unknown identifier`; `Mathlib/CategoryTheory/Limits/ConcreteCategory/WithAlgebraicStructures.lean:48`) → `import
  Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures` — `ClassFormations/TateDeltaZeroConcrete:1674,:1918`
  (`ProfiniteCohomology/ResSylow`, `LayerTransportCokerCochainColim` already import it directly).

### E.9 `MonoidHom.restrict f S` (domain restriction) → `MonoidHom.domRestrict f S`; `MonoidHom.restrict_surjective` → `MonoidHom.domRestrict_surjective`
- **Symptom:** `Application type mismatch: The argument f.range has type Subgroup N of sort Type u_2 but is expected to have type
  Set.MapsTo ⇑Ψ ↑?m.185 ↑?m.186 of sort Prop in the application MonoidHom.restrict f.range`, at `have hΨ' : Ψ.restrict f.range = φ := hΨ`,
  followed by `Type mismatch: φ has type ↥f.range →* Circleˣ but is expected to have type ↥?m.185 →* ↥?m.186`.
- **Cause:** Mathlib (2026-07-19, `Algebra/Group/Submonoid/Operations.lean:1090`) **reused the name** `MonoidHom.restrict` for a new
  domain-*and*-codomain restriction `MonoidHom.restrict {M' N'} {f} (h : Set.MapsTo f M' N') : M' →* N'`; the old domain restriction
  `f.restrict S : S →* N` is now `MonoidHom.domRestrict` (deprecated aliases `restrict_apply → domRestrict_apply`, `restrictHom_apply →
  domRestrictHom_apply`). In `GroupTheory/FiniteAbelian/Duality.lean:107-123` the character-extension lemma is
  `MonoidHom.domRestrict_surjective (H : Subgroup G) : Function.Surjective (MonoidHom.domRestrictHom H Mˣ)`, with
  `MonoidHom.restrict_surjective` a deprecated alias (so the `obtain` still elaborates; only the `Ψ.restrict f.range` spelling breaks).
- **Translation:** drop-in rename, proofs only:
  ```lean
  -- before
  obtain ⟨Ψ, hΨ⟩ := MonoidHom.restrict_surjective (G := N) (M := Circle) f.range φ
  have hΨ' : Ψ.restrict f.range = φ := hΨ
  … simpa only [MonoidHom.restrict_apply, MonoidHom.coe_rangeRestrict] using h2
  -- after
  obtain ⟨Ψ, hΨ⟩ := MonoidHom.domRestrict_surjective (G := N) (M := Circle) f.range φ
  have hΨ' : Ψ.domRestrict f.range = φ := hΨ
  … simpa only [MonoidHom.domRestrict_apply, MonoidHom.coe_rangeRestrict] using h2
  ```
  Grep CFT for `\.restrict ` on `MonoidHom`s with a `Subgroup`/`Submonoid` argument (only this site was red).
- **Seen in:** CFT/ClassFormations/PontryaginLimitColimit.lean:641-646 (`circleChar_factor_extend`).

### E.4 addendum — `continuous_zsmul` needed **no** import fix
- The session-8 census predicted a missing `import Mathlib.Topology.Algebra.Group.ZPow` in `Duality.TopologicalPairing:520,542,566,720`,
  `Duality.DualPreContinuity:144`, `ClassFormations.ResidualNormImageHomologyCompact`, `UNResidualLayerCompact`; at `b0df0c4b` the identifier
  resolves through those modules' existing imports (all four built green with no import edit). E.4 stays valid for modules whose closure
  really lacks it.

---

## F. Process notes

### F.1 Gate hygiene: the ratchet compares against local `main`, not your branch base
- **Symptom:** `GATE FAIL: entries added to scripts/bump-broken/` listing modules you never touched.
- **Cause:** `scripts/bump-gate.sh` diffs `scripts/bump-broken/` against **`main`**; if `main` advanced since
  your worktree was cut, your branch carries entries `main` already deleted, and `--update` from your
  (older-tree) build re-creates them.
- **Translation:** `git merge main` into the worktree branch (clean so far in every case), full rebuild,
  then `--update` and the gate. Merging main *into* your branch is fine; merging *into* `main` is Tend's job.
- **Seen in:** every recon task at least once.

### F.2 Newly-revealed DIRECT modules are expected
- A module `lake` never reached (BLOCKED) shows no errors until its imports go green; when they do, it
  flips to DIRECT with previously invisible errors. The recon wave's "34 DIRECT" was a lower bound. After
  every repair, re-run `--summary` and file a child for each module that flips BLOCKED → DIRECT and has no
  open task (grep `tasks/*.yaml` for the module name and check `status:`).
- When a newly-DIRECT module is a one-knob A.1 fix (1-4 `.types false` sites), repairing it in-session and re-running the
  full build (~20 s incremental) is far cheaper than filing a child per flip: one session went 587 → 609 BUILT in five
  iterations this way (`CoeffFiltrationHomologyCompact` → 20+ modules). File children only for real work.

### F.3 Duplicate F.2 owners are expected; whoever lands first wins
- Two consolidation cycles running in parallel each file an F.2 child for the same flipped module (seen for
  `TateChangeOfGroup`, `InflationRestriction`, `CompleteResolutionTateBridgeGroupIsoRelabel`, the Duality/ClassFormations
  Tate-profinite layer, …). Before starting a repair, `grep -l "<ShortModuleName>" tasks/*.yaml` and read `status:` of every
  hit. Whoever lands first wins; the other task is closed `complete` with a `Superseded (<date>, <task>): repaired on main by
  <task>` note and nothing else done under its id. `bump-final-green` sweeps these each session.
- Landing a funnel module routinely builds several downstream modules **outright** (they had no errors of their own) and flips
  others DIRECT; `--update` after a FULL build records both. Main's ratchet can therefore be stale by a few entries; a session that
  changes no Lean may still legitimately shrink it (F.1).

---

## Census (2026-09-21, `bump-final-green` session 11 — FINAL, at `main` f8bd4a8cc)

**The library is green.** Full `lake build` → `Build completed successfully`; `bump_status.py --summary`:

| state | modules | session 10 (main d4dcfbd69) | session 9 (main 65b3baf10) | session 9 start (main 397cbc00c) | session 8 (main e20b0c875) | session 7 (main e6f2486b4) | session 6 (main c094a2d87) | session 5 (main 97680a6a8) | session 5 start (main f5a55f3b0) | session 2 (main 015cbfa41) | 1st consolidation (main d0785b8d4) | start of recon (main 25250cee4) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| BUILT | **1246** | 1207 | 1187 | 1152 | 801 | 733 | 663 | 631 | 585 | 222 | 169 | 127 |
| DIRECT | **0** | 1 | 5 | 4 | 2 | 5 | 3 | 2 | 4 | 7 | 8 | 14 |
| BLOCKED | **0** | 38 | 54 | 90 | 443 | 508 | 580 | 613 | 657 | 1017 | 1069 | 1105 |
| ORPHAN | 1 (`CFT.ClassFormations.UNDescentPinnedFibre`, pre-bump too) | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |

`scripts/bump-broken/` holds only `.gitkeep`; `bash scripts/bump-gate.sh` → GATE PASS (0 failing, 0 permitted); sorry census
7 licensed / 0 bare / 0 `BUMP:` holes / 0 axioms, at the same seven declarations and tags as `prebump-baseline`.

Acceptance audit (criterion 4, `bump-final-green` session 11): `scripts/statement_audit.py` compares every declaration *header*
(modifiers + name + binders + type, comments stripped) between `prebump-baseline` and the tree — 509 changed Lean files,
9305 headers unchanged, **392 changed, 0 missing**, 23 added (the vendored `ContinuousCohomologyBasic` (C.1) and four
`ma_*` helper lemmas in `Cup/DiagonalChain`). Every changed header is a catalogued mechanical translation: B.1
(`Finsupp.single`/`single` → `MonoidAlgebra.single`, `(X →₀ k)` → `MonoidAlgebra k X`, `Finsupp.basisSingleOne` →
`MonoidAlgebra.basis`, `Finsupp.mapDomain`/`lmapDomain` → `MonoidAlgebra.mapDomain`/`mapDomainLinearMap`, `f.support` →
`f.coeff.support`, `v` → `v.coeff` under evaluation), a `by simp […]` inside a term-level argument, a `1` → `(1 : k)`
ascription, and `Submodule.Quotient.equiv _ _` with its two submodules made explicit. A second pass over the 2972
non-theorem declaration *bodies* (`def`/`abbrev`/`instance`/`structure`) found 198 changed, all B.1 `coeffLinearEquiv`
bridges, D.1/D.2 `kernel/cokernel.congr` → `kernelIsoOfEq`/`cokernelIsoOfEq`, D.4 `IsRelIff`, D.5 `colimit.map_desc`,
E.1 `DoubleCoset.out_eq'`, E.5 1-based `TFAE.out`, `set_option … in` prefixes, Prop-instance proofs, or proof scripts inside
structure fields. No hypothesis added, no conclusion weakened, no declaration or module deleted
(`git diff prebump-baseline --diff-filter=D -- '*.lean'` is empty). Reproduce: `python3 scripts/statement_audit.py`.

Post-migration cleanup candidates (not part of the bump, recorded for a later phase): the per-declaration / file-wide
`backward.isDefEq.respectTransparency(.types)` opt-outs catalogued in A.1 (option-free alternatives are recorded where they were
found), the E.2 deprecation warnings, and the vendored `ContinuousCohomologyBasic` (C.1) once upstream offers a replacement.

<!-- END CATALOGUE -->
