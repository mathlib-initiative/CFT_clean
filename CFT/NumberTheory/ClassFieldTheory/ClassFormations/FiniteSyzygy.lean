/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTNSyzygy


/-!
# The ℤ-free G-syzygy `0 → R → F → B → 0` of a **finite** G-module

For a finite group `Γ` and a **finite** `Γ`-representation `B : Rep ℤ Γ`
(`[Module.Finite ℤ B]`, equivalently `Finite ↑B`), we package the short exact
sequence of `Γ`-modules

  `0 → R → F → B → 0`

where

* `F = ℤ[Γ]^n` is a finite direct sum of copies of the regular representation
  (`syzygyModule`), an **induced/free** `Γ`-module: f.g. and `ℤ`-free, and (being
  induced) cohomologically trivial via `foundations:ind-acyclic`;
* the cover `F ⟶ B` (`syzygyCover`) is a `Γ`-equivariant **epimorphism**, built
  from a chosen `ℤ`-generating family of `B` (`Module.Finite.exists_fin`);
* `R = kernel (cover)` is the syzygy subrep; as a `ℤ`-submodule of the f.g. `ℤ`-free
  module `F` over the PID `ℤ` it is itself **f.g. and `ℤ`-free**.

Unlike the `ℤ`-free base case (`ClassFieldTheory.RelativeTNSyzygy`, which also
supplies a `ℤ`-linear splitting requiring `B` to be `ℤ`-free), here `B` is generally
**torsion**, so the sequence does *not* split over `ℤ` — that is exactly the input
regime the finite-coefficient Tate–Nakayama ladder needs.  The finiteness/freeness of
`F` and `R` is what feeds the outer verticals of the downstream five-lemma ladder.

## Main declarations

* `ClassFieldTheory.ZFreeSyzygy` — the packaged syzygy datum (`n`, a generating
  family, and the generating property).
* `ClassFieldTheory.ZFreeSyzygy.ofFinite` — the syzygy datum of a finite `B`,
  produced from `Module.Finite.exists_fin`.
* `ZFreeSyzygy.free` / `.cover` / `.kernelRep` / `.shortComplex` — `F`, `F ⟶ B`,
  `R`, and the short complex `R ⟶ F ⟶ B`.
* `ZFreeSyzygy.shortExact` — the SES `0 → R → F → B → 0`.
* `ZFreeSyzygy.isInduced_free`, `.epi_cover` — `F` induced, cover epi.
* `ZFreeSyzygy.finite_free`, `.free_free`, `.finite_kernel`, `.free_kernel` — the
  `Module.Finite ℤ` / `Module.Free ℤ` data for `F` and `R`.

blueprint.tex tn:nakayama-tate; cf:nakayama-tate-profinite (free-cover
`0 → R → F → A → 0` with `F`, `R` finitely generated and `ℤ`-free);
foundations:ind-acyclic (Prop. 1.10).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TateCohomology

namespace ClassFieldTheory

universe u

variable {Γ : Type} [Group Γ] [Finite Γ]

/-- **Packaged ℤ-free G-syzygy datum** for a `Γ`-module `B`: a natural number `n`, a
family `gen : Fin n → B`, and the witness that it `ℤ`-generates `B`.  All the
syzygy data (`F = ℤ[Γ]^n`, the cover, the kernel `R`, the SES, and the
finiteness/freeness instances) is derived from this datum via the base-case
constructions in `ClassFieldTheory.RelativeTNSyzygy`. -/
-- blueprint.tex tn:nakayama-tate; cf:nakayama-tate-profinite; foundations:ind-acyclic.
structure ZFreeSyzygy (B : Rep ℤ Γ) where
  /-- The number of copies of `ℤ[Γ]` in the free cover `F = ℤ[Γ]^n`. -/
  n : ℕ
  /-- A `ℤ`-generating family of `B`. -/
  gen : Fin n → B
  /-- The family `gen` `ℤ`-generates `B`. -/
  span_gen : Submodule.span ℤ (Set.range gen) = ⊤

namespace ZFreeSyzygy

variable {B : Rep ℤ Γ}

/-- **The syzygy datum of a finite `Γ`-module.**  Picks a finite `ℤ`-generating family
of `B` via `Module.Finite.exists_fin` (available since `[Module.Finite ℤ B]`). -/
-- blueprint.tex tn:nakayama-tate; cf:nakayama-tate-profinite.
noncomputable def ofFinite (B : Rep ℤ Γ) [Module.Finite ℤ B] : ZFreeSyzygy B where
  n := (Module.Finite.exists_fin (R := ℤ) (M := (B : Type))).choose
  gen := (Module.Finite.exists_fin (R := ℤ) (M := (B : Type))).choose_spec.choose
  span_gen := (Module.Finite.exists_fin (R := ℤ) (M := (B : Type))).choose_spec.choose_spec

variable (S : ZFreeSyzygy B)

/-- **The free/induced cover module** `F = ℤ[Γ]^n`. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); free `Γ`-module cover.
noncomputable abbrev free : Rep ℤ Γ := syzygyModule S.n

/-- **The `Γ`-equivariant cover** `F ⟶ B`. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); `ℤ[Γ]`-linear free cover.
noncomputable abbrev cover : S.free ⟶ B := syzygyCover S.gen

/-- **The syzygy subrep** `R = kernel (cover)`. -/
-- blueprint.tex tn:nakayama-tate; syzygy submodule of `F`.
noncomputable abbrev kernelRep : Rep ℤ Γ := syzygyKernel S.gen

/-- **The syzygy short complex** `R ⟶ F ⟶ B`. -/
-- blueprint.tex tn:nakayama-tate; syzygy SES.
noncomputable abbrev shortComplex : ShortComplex (Rep ℤ Γ) := syzygyShortComplex S.gen

omit [Finite Γ] in
/-- **The syzygy short exact sequence** `0 → R → F → B → 0`. -/
-- blueprint.tex tn:nakayama-tate; cf:nakayama-tate-profinite.
theorem shortExact : S.shortComplex.ShortExact := syzygyShortExact S.span_gen

/-- **`F = ℤ[Γ]^n` is an induced (hence cohomologically trivial) `Γ`-module.** -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10).
theorem isInduced_free : IsInduced S.free := isInduced_syzygyModule S.n

omit [Finite Γ] in
/-- **The cover `F ⟶ B` is an epimorphism.** -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); surjectivity of the cover.
theorem epi_cover : Epi S.cover := epi_syzygyCover S.span_gen

/-- **`F` is finitely generated over `ℤ`** (rank `n·|Γ|`). -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); f.g. of the cover `F`.
theorem finite_free : Module.Finite ℤ S.free := finite_syzygyModule S.n

/-- **`F` is `ℤ`-free** (a finite sum of copies of `ℤ[Γ] = Γ →₀ ℤ`). -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); `ℤ`-freeness of the cover `F`.
theorem free_free : Module.Free ℤ S.free := free_syzygyModule S.n

/-- **`R` is finitely generated over `ℤ`** (a `ℤ`-submodule of the f.g. `F`). -/
-- blueprint.tex tn:nakayama-tate; f.g. of the syzygy kernel `R`.
theorem finite_kernel [Module.Finite ℤ B] : Module.Finite ℤ S.kernelRep :=
  finite_syzygyKernel S.gen

/-- **`R` is `ℤ`-free** (a f.g. torsion-free `ℤ`-submodule of the free module `F` over
the PID `ℤ`). -/
-- blueprint.tex tn:nakayama-tate; `ℤ`-freeness of the syzygy kernel `R`.
theorem free_kernel [Module.Finite ℤ B] : Module.Free ℤ S.kernelRep :=
  free_syzygyKernel S.gen

end ZFreeSyzygy

end ClassFieldTheory
