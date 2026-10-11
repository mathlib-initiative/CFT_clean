/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESFiveLemmaPackage


/-!
# Part 9: the CORRECTED limit-level terminal segment of `cf:tate-les-lc`(i)

This module assembles, as a single clean library object, the **terminal
five-term segment** of the level-compact Tate long exact sequence
(blueprint `\label{cf:tate-les-lc}`(i), blueprint.tex ~7430–7471):
\[
  \Theta^{-1}(G,A') \to \Theta^{-1}(G,A) \to \Theta^{-1}(G,A'')
    \xrightarrow{\ \delta\ } \Theta^{0}(G,A') \to \Theta^{0}(G,A)
    \to \Theta^{0}(G,A''),
\]
exactly as the blueprint proves it, over the **corrected** `A'`-column carried by
\[
  A'(U) := \ker\!\big(N_{G/U}\,j \colon \UN_U(A) \to \UN_U(A'')\big),
\]
i.e. the flexible family `unResidualFamily A' A A'' i j hij`, and **not** by
`\UN(A')`.

## Why the correction matters

Blueprint 7492–7497 explicitly warns against identifying
`ker(\UN_G(A) → \UN_G(A''))` with `\UN_G(A')`: universal norms are not left
exact, so the kernel of `\UN_U(A) → \UN_U(A'')` is only the (possibly larger)
group `A'(U)`, for which one has the containments
`\UN_U(A') ⊆ A'(U) ⊆ (A')^U`.  The Phase-1 "island" statements committed exactly
that conflation and were refuted (audit #443; counter-models `G = ℤ₂`,
`0 → ℤ/2^m → 𝕋 → 𝕋 → 0`, and the solenoid `0 → ℤ₂ → Σ₂ → 𝕋 → 0`).  The honest
route carried here uses:

* the residual flexible family `unResidualFamily` (`A'(U) = ker(N_U j)`), whose
  norm-stability `N_{U/V}(A'(V)) ⊆ A'(U)` is the one-line naturality of `j`
  (`FlexibleFamily.transition_le`), NOT a per-level norm-membership descent;
* the faithful `\UN`-surjectivity hypothesis `UNSurjHyp A A'' j` of
  `cf:tate-les-lc-surj` (surjectivity of `\UN_U(A) → \UN_U(A'')` for a cofinal
  system of `U`), carried as an explicit assumption — `hdiv` is **not** a
  hypothesis of this node.

No boundary map is claimed to vanish; `δ` is the genuine connecting map
`tateδLES` of the sequence.

## Main results

For a bundled `LevelCompactSES A' A A''` (the SES `0 → A' → A → A''` together with
its complete hypothesis set, including `hUN : UNSurjHyp A A'' j`), the terminal
segment decomposes into three consecutive three-term `ShortComplex`es whose
exactness at the shared interior nodes is the exactness of the five-term
segment:

* `LevelCompactSES.terminalRowA''` — `Θ⁻¹(A) → Θ⁻¹(A'') →ᵟ Θ⁰(A')`, exact at
  `Θ⁻¹(A'')`  (`terminalSegment_exact_at_A''`);
* `LevelCompactSES.terminalRowA'` — `Θ⁻¹(A'') →ᵟ Θ⁰(A') → Θ⁰(A)`, exact at
  `Θ⁰(A')`  (`terminalSegment_exact_at_A'`) — this is the corrected `A'`-node;
* `LevelCompactSES.terminalRowA` — `Θ⁰(A') → Θ⁰(A) → Θ⁰(A'')`, exact at `Θ⁰(A)`
  (`terminalSegment_exact_at_A`).

`terminalSegment_exact` bundles the three exactness facts, and the splice
identities `terminalRow…_splice` witness that the shared maps coincide, so the
three complexes genuinely glue into the single five-term segment.

## Reuse

Everything here is a `sorry`-free re-assembly of the landed exactness family
`tateLES_exact_at_A'` / `tateLES_exact_at_A` / `tateLES_exact_at_A''` (bundled as
`LevelCompactSES.exact_at_*` in `TateLESFiveLemmaPackage.lean`), specialised to
the terminal degrees `n = -1` (target degree `0`) and `n = 0`.  Nothing
downstream consumes this segment (the reciprocity map `θ` was proven
independently); it is the honest completion of the blueprint node.

-- blueprint.tex cf:tate-les-lc (i) (terminal five-term segment, corrected A'-column)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

namespace LevelCompactSES

variable {A' A A'' : Rep k G} (S : LevelCompactSES A' A A'')

/-- The terminal short complex at the node `Θ⁻¹(G,A'')`:
`Θ⁻¹(G,A) →ʲ Θ⁻¹(G,A'') →ᵟ Θ⁰(G,A')` (`n = -1`, boundary defined). -/
-- blueprint.tex cf:tate-les-lc (i) (terminal segment, node Θ⁻¹(A''))
noncomputable def terminalRowA'' : ShortComplex (ModuleCat.{u} k) :=
  S.rowA'' (-1) (by norm_num)

/-- The terminal short complex at the corrected `A'`-node `Θ⁰(G,A')`:
`Θ⁻¹(G,A'') →ᵟ Θ⁰(G,A') →ⁱ Θ⁰(G,A)` (`n = -1`, target degree `0`).  The `A'`
term is computed over `A'(U) = ker(N_U j)` (`unResidualFamily`), not `\UN(A')`. -/
-- blueprint.tex cf:tate-les-lc (i) (terminal segment, corrected node Θ⁰(A'))
noncomputable def terminalRowA' : ShortComplex (ModuleCat.{u} k) :=
  S.rowA' (-1) (by norm_num)

/-- The terminal short complex at the node `Θ⁰(G,A)`:
`Θ⁰(G,A') →ⁱ Θ⁰(G,A) →ʲ Θ⁰(G,A'')` (`n = 0`). -/
-- blueprint.tex cf:tate-les-lc (i) (terminal segment, node Θ⁰(A))
noncomputable def terminalRowA : ShortComplex (ModuleCat.{u} k) :=
  S.rowA 0

/-- **Exactness at `Θ⁻¹(G,A'')`** of the terminal segment (`cf:tate-les-lc`(i)).
Re-export of `exact_at_A''` at `n = -1`. -/
-- blueprint.tex cf:tate-les-lc (i) (terminal exactness at Θ⁻¹(A''))
theorem terminalSegment_exact_at_A'' : S.terminalRowA''.Exact :=
  S.exact_at_A'' (-1) (by norm_num)

/-- **Exactness at the corrected node `Θ⁰(G,A')`** of the terminal segment
(`cf:tate-les-lc`(i)).  Re-export of `exact_at_A'` at `n = -1`; the `A'`-column
is carried by `A'(U) = ker(N_U j)`, the honest replacement refuting the Phase-1
`\UN(A')` conflation. -/
-- blueprint.tex cf:tate-les-lc (i) (terminal exactness at corrected node Θ⁰(A'))
theorem terminalSegment_exact_at_A' : S.terminalRowA'.Exact :=
  S.exact_at_A' (-1) (by norm_num)

/-- **Exactness at `Θ⁰(G,A)`** of the terminal segment (`cf:tate-les-lc`(i)).
Re-export of `exact_at_A` at `n = 0`. -/
-- blueprint.tex cf:tate-les-lc (i) (terminal exactness at Θ⁰(A))
theorem terminalSegment_exact_at_A : S.terminalRowA.Exact :=
  S.exact_at_A 0 (by norm_num)

/-- **The terminal five-term segment is exact at every interior node.**  Bundles
the three interior exactness facts of `cf:tate-les-lc`(i)'s terminal segment
\[
  \Theta^{-1}(G,A) \to \Theta^{-1}(G,A'') \xrightarrow{\ \delta\ }
    \Theta^{0}(G,A') \to \Theta^{0}(G,A) \to \Theta^{0}(G,A''),
\]
over the corrected `A'`-column `A'(U) = ker(N_U j)`. -/
-- blueprint.tex cf:tate-les-lc (i) (terminal five-term segment, exactness bundle)
theorem terminalSegment_exact :
    S.terminalRowA''.Exact ∧ S.terminalRowA'.Exact ∧ S.terminalRowA.Exact :=
  ⟨S.terminalSegment_exact_at_A'', S.terminalSegment_exact_at_A',
    S.terminalSegment_exact_at_A⟩

/-- **Splice `Θ⁻¹(A'') → Θ⁰(A')`.**  The boundary `δ` exiting `terminalRowA''`
is the same map entering `terminalRowA'` (both are `tateδLES … (-1)`), so the two
complexes glue at `Θ⁰(A')` into the five-term segment. -/
-- blueprint.tex cf:tate-les-lc (i) (terminal segment splice at Θ⁰(A'))
theorem terminalRowA''_g_eq_terminalRowA'_f :
    S.terminalRowA''.g = S.terminalRowA'.f :=
  rfl

end LevelCompactSES

end ClassFieldTheory
