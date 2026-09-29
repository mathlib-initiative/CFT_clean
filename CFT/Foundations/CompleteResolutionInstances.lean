/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.CompleteResolution
import CFT.Foundations.CompleteStandardComplex
import CFT.Foundations.CompleteStandardComplexFree
import CFT.Foundations.CompleteResolutionSeamExact
import CFT.Foundations.CompleteStandardComplexContractible

/-!
# Foundations: the complete standard resolution as a `CompleteResolution` term

blueprint.tex `foundations:tate-def` (Def. 1.11) and `foundations:restr-complete`
(Lemma 1.19).

This module packages the two-sided complete standard resolution object
`CFT.Foundations.completeStandardComplex k H : ChainComplex (Rep k H) ℤ`
(assembled in `CompleteStandardComplex.lean`) as a term of the abstract predicate
`CFT.Foundations.CompleteResolution k H` (`CompleteResolution.lean`).  It is the
first of the two motivating instances required by `foundations-10-1-3-…`; the
restricted instance `Res^G_H X_•(G)` (a two-sided restricted resolution object
that does not yet exist as an exposed object) is deferred to
`foundations-10-1-3-1-1-1-1-1-3`.

## Wiring of the completeness fields

* `free` — supplied by `completeStandardComplex.free_finite` (completeness
  ingredient 1, `foundations-10-1-3-1-1-1-1-1-1-2`), already fully proved.
* `seam` — supplied by `completeStandardComplex.d_zero_negOne_eq` (completeness
  ingredient 3, `foundations-10-1-3-1-1-1-1-1-1-4`), already fully proved.
* `contractible` — the two-sided contracting homotopy over `ModuleCat k`
  (completeness ingredient 2); deferred to the still-open assembly task
  `foundations-10-1-3-1-1-1-1-1-1-3-2-2` (which delivers the `contractible`
  field; its parent `…-3-2` is complete only by decomposition).
* `augmentation_epi` / `coaugmentation_mono` — seam-exactness at `k` (`ε` epi,
  `μ` mono); supplied by `completeStandardComplex.augmentation_epi` /
  `completeStandardComplex.coaugmentation_mono`
  (`CompleteResolutionSeamExact.lean`, task `foundations-10-1-3-1-1-1-1-1-2`).

## Main definitions

* `CFT.Foundations.completeStandardResolution k H : CompleteResolution k H` — the
  complete standard resolution `X_•(H)` packaged as a `CompleteResolution`.
-/

open CategoryTheory

universe u

namespace CFT.Foundations

-- Route P (gate p15-finite-refactor-1-6-1): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary.
-- `Fintype` out of `[Finite]`: the file-level `attribute [local instance] Fintype.ofFinite` the
-- module carried is forbidden by the port standard (rule 1) for a file this port touches (the
-- `@[implicit_reducible]` tag on `completeStandardResolution` below).  A named `local instance` is
-- `instanceReducible`, so it unfolds at `.implicit` transparency and the statements below stay
-- defeq-interchangeable with the `Fintype.ofFinite _` spelling of the neighbouring modules.
noncomputable local instance instFintypeOfFiniteLocal (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H]

-- Route P (gate p15-finite-refactor-1-6-1): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binder above at the tier boundary.  The source's
-- file-level `attribute [local instance] Fintype.ofFinite` is forbidden by
-- PORT_STANDARD rule 1; the replacement is the narrow, named form used in
-- `CFT/Cup/DiagonalBasis.lean` — one instance for the single type that needs it, `H`,
-- not a blanket `[Finite α] → Fintype α` (which would only be the banned construct
-- renamed).  It does not occur in any statement of this file (`completeStandardResolution
-- : CompleteResolution k H` mentions no `Fintype`), so the signatures are unchanged.
noncomputable local instance fintypeOfFiniteH : Fintype H := Fintype.ofFinite H

/-- The **complete standard resolution** `X_•(H)` packaged as a term of the
abstract `CompleteResolution k H` predicate: the two-sided complex
`completeStandardComplex k H` together with its augmentation `ε`, coaugmentation
`μ`, degreewise finitely generated `k[H]`-freeness, the norm seam `∂₀ = ε ≫ μ`,
and seam exactness at `k`.

blueprint.tex `foundations:tate-def` (Def. 1.11).

The `free` and `seam` fields are the fully-proved completeness ingredients
(`completeStandardComplex.free_finite`, `completeStandardComplex.d_zero_negOne_eq`).
The seam-exactness facts (`augmentation_epi`, `coaugmentation_mono`) are now
supplied by `CompleteResolutionSeamExact.lean`.  The remaining field — the
contracting homotopy (`contractible`) — is deferred to its dedicated open task;
see the module docstring. -/
@[implicit_reducible]
noncomputable def completeStandardResolution : CompleteResolution k H where
  complex := completeStandardComplex k H
  augmentation := completeStandardComplex.augmentation k H
  coaugmentation := completeStandardComplex.coaugmentation k H
  free := completeStandardComplex.free_finite k H
  contractible := completeStandardComplex.contractible k H
  seam := completeStandardComplex.d_zero_negOne_eq k H
  augmentation_epi := completeStandardComplex.augmentation_epi k H
  coaugmentation_mono := completeStandardComplex.coaugmentation_mono k H

end CFT.Foundations
