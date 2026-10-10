/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedNormSnakeDeflation'

public import CFT.RepresentationTheory.Homological.ContCohomology.NormSnakeInputHomNegOne


/-!
# Position-3 kernel coherence C — change-of-group naturality of `kernelBridgeNegOne` (δ-free)

This module supplies the **δ-free, position-`3`-only** kernel presentation
change-of-group naturality lemma
`restrictedNormKerConjIso_kernelBridgeNegOne'` (with its coinvariants-level
companion `restrictedNormKerConjIso_kernelBridgeNegOne'_coinvBridge`), a helper
feeding the residual proof of
`ClassFieldTheory.restrictedTateδ_deflationCore_negOne'`
(task `class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-2-1-3`).

The surviving deliverable states that the degree-`(-1)` kernel presentation
`kernelBridgeNegOne` is natural with respect to the change-of-group Tate iso
`restrictedInfTransTateIso`: conjugating by the coefficient change-of-group
identifications `restrictedNormKerConjIso` matches the source and target kernel
bridges over `(G/V)/Q` and `G/U`.  It contains **no** `tateδ`/`normSESδ`, hence
is strictly smaller than the coupled parent residual and provable independently
of the `Q → G/U` δ-side transport.

## History (refuted double-count architecture, removed)

An earlier version of this module also advertised two theorems,
`restrictedDeflationTateNegOne_kernelMap'` and its `restrictedDeflationTateNegOne_factor'`
sublemma, intended to identify the restricted degree-`(-1)` modified deflation
with an honest transported kernel leg.  **Both were deleted** (session 6): they
were refuted as off by a factor of `|Q|` — they applied the norm `N_Q` twice
(a double-count), so the honest single-`N_Q` map
`restrictedDeflationTateNegOne` did not satisfy them.  Concrete finite witness:
`G = ℤ/2 × ℤ/2`, `U = ℤ/2`, `V = ⊥`, `A = ℤ/4` trivial, `c = 1` gives honest LHS
`[2] ≠ 0` versus double-count RHS `[4] = 0` in `Ĥ⁻¹(ℤ/2, ℤ/4)`.  The honest
grandparent proof of `restrictedTateδ_deflationCore_negOne'` is therefore
deferred to open proof task
`class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-2-1-3-3`; the child
tasks tracking the deleted lemmas were removed with them.

This module is
`class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-2-1-3-1`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation
open ContinuousCohomology TateCohomology

namespace ClassFieldTheory

/-- `Fintype` from `Finite`, as `port-source`'s file-level `attribute [local instance]
Fintype.ofFinite` did (the port standard forbids file-level attributes): the finite-group norms
in the statements below need it. Same idiom as `RestrictedNormSnakeDeflation'.lean`. -/
noncomputable local instance instFintypeOfFiniteRestrictedNormSnakeDeflationKerMap
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

section KernelMapKernelIsoKer

variable {k : Type u} [CommRing k]

/-- **`kernel.map` followed by the categorical→submodule kernel identification.**
For a `kernel.map` square in `ModuleCat k`, post-composing with
`ModuleCat.kernelIsoKer` of the target norm equals `ModuleCat.kernelIsoKer` of the
source followed by the honest `LinearMap.restrict` of the domain leg `p` to the
kernels.  This is the `kernelIsoKer.hom`-shaped companion of `kernel.lift_ι`
(`kernel.map ≫ kernel.ι = kernel.ι ≫ p`): the seam lemma
`restrictedNormKerConjIso_hom_ι` produces the change-of-group iso composed with
`kernelIsoKer(subrepUD).hom` (NOT `kernel.ι`), so collapsing the transported
kernel leg's two `kernel.map` factors against it requires this lemma rather than a
naive `kernel.lift_ι`.  Fully general (no group/norm/change-of-group content), so
seam-free. -/
@[reassoc]
theorem kernelMap_kernelIsoKer_hom {X Y X' Y' : ModuleCat.{u} k}
    (f : X ⟶ Y) (g : X' ⟶ Y') (p : X ⟶ X') (q : Y ⟶ Y')
    (w : f ≫ q = p ≫ g)
    (hp : ∀ x ∈ LinearMap.ker f.hom, p.hom x ∈ LinearMap.ker g.hom) :
    Limits.kernel.map f g p q w ≫ (ModuleCat.kernelIsoKer g).hom
      = (ModuleCat.kernelIsoKer f).hom ≫ ModuleCat.ofHom (p.hom.restrict hp) := by
  rw [← cancel_mono (ModuleCat.ofHom (LinearMap.ker g.hom).subtype), Category.assoc,
    ModuleCat.kernelIsoKer_hom_ker_subtype, Limits.kernel.lift_ι, Category.assoc]
  have hsub : ModuleCat.ofHom (p.hom.restrict hp)
        ≫ ModuleCat.ofHom (LinearMap.ker g.hom).subtype
      = ModuleCat.ofHom (LinearMap.ker f.hom).subtype ≫ p := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  rw [hsub, ← Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype]

/-- **Membership witness for a `kernel.map` domain leg.**  From the defining
square `w : f ≫ q = p ≫ g` of a `kernel.map`, the domain leg `p` sends the
kernel of `f` into the kernel of `g` (`g (p x) = q (f x) = q 0 = 0`).  This is the
generic `hp` hypothesis that `kernelMap_kernelIsoKer_hom` and `kernel.map` require;
factoring it out keeps the transported-leg closed form free of ad-hoc chases. -/
theorem kernelMap_mem {X Y X' Y' : ModuleCat.{u} k}
    (f : X ⟶ Y) (g : X' ⟶ Y') (p : X ⟶ X') (q : Y ⟶ Y')
    (w : f ≫ q = p ≫ g) {x : X} (hx : x ∈ LinearMap.ker f.hom) :
    p.hom x ∈ LinearMap.ker g.hom := by
  rw [LinearMap.mem_ker] at hx ⊢
  have hw : (p ≫ g).hom x = (f ≫ q).hom x := by rw [w]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hw
  rw [hw, hx, map_zero]

end KernelMapKernelIsoKer

section ModHomIsoHelper

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [Finite G]

/-- **Public re-derivation of the (Deflation-private) computational handle**
`modHomIso_tateNegOneToH0_H0Iso_mk`.  On the concrete modified-homology quotient,
the composite `modifiedHomologyZeroIsoTateNegOne ≫ tateNegOneToH0 ≫ (H₀ ≅ A_G)`
sends the class `[c]` of a norm-kernel element `c ∈ {}_{N_G}A` to its coinvariants
class `[c] ∈ A_G`.  (Local restatement of the public
`ContinuousCohomology.H0Iso_tateNegOneToH0_modHomIso_mk` of
`ContinuousCohomology.Deflation`.) -/
-- blueprint.tex profinite-cohom:homology-duality (Ĥ₀ ↪ H₀; tying map on a norm-kernel class)
private lemma modHomIso_tateNegOneToH0_H0Iso_mk'
    (A : Rep k G) (c : ContinuousCohomology.normKer A) :
    (groupHomology.H0Iso A).hom.hom
        ((tateNegOneToH0 A).hom
          ((modifiedHomologyZeroIsoTateNegOne A).hom.hom
            (Submodule.Quotient.mk c)))
      = ((Rep.coinvariantsMk k G).app A).hom (c : A.V) :=
  ContinuousCohomology.H0Iso_tateNegOneToH0_modHomIso_mk A c

/-- **The kernel-of-norm presentation on a norm-kernel class.**  The underlying coinvariants
vector of `tateCohomologyNegOneIsoKerNorm.hom (modifiedHomologyZeroIsoTateNegOne.hom [c])` is the
coinvariants class of `c`: `subtype ∘ tateCohomologyNegOneIsoKerNorm` is the tying composite
(`tateCohomologyNegOneIsoKerNorm_hom_subtype`), evaluated by
`modHomIso_tateNegOneToH0_H0Iso_mk'`. -/
-- blueprint.tex profinite-cohom:deflation (i) (kerNorm ↔ modHom presentation on a class [c])
private lemma tateCohomologyNegOneIsoKerNorm_modHomIso_mk_coe'
    (A : Rep k G) (c : ContinuousCohomology.normKer A) :
    (↑((tateCohomologyNegOneIsoKerNorm A).hom.hom
        ((modifiedHomologyZeroIsoTateNegOne A).hom.hom (Submodule.Quotient.mk c))) :
        (Rep.coinvariantsFunctor k G).obj A)
      = ((Rep.coinvariantsMk k G).app A).hom (c : A.V) := by
  have happ := congrArg (fun m => m.hom
      ((modifiedHomologyZeroIsoTateNegOne A).hom.hom (Submodule.Quotient.mk c)))
    (tateCohomologyNegOneIsoKerNorm_hom_subtype A)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Submodule.subtype_apply] at happ
  rw [happ]
  exact modHomIso_tateNegOneToH0_H0Iso_mk' A c


end ModHomIsoHelper

section CompatiblePairNegOneHelper

variable {k : Type u} [CommRing k] {H₁ H₂ : Type u} [Group H₁] [Group H₂]
  [Finite H₁] [Finite H₂]

/-- **The degree-`(-1)` compatible-pair Tate iso on a norm-kernel class.**  Evaluated form of
`tateCohomologyIsoOfCompatiblePair_negOne_conj`: through the modified-homology presentation
`modifiedHomologyZeroIsoTateNegOne`, the class `[d]` of a norm-kernel element over `B` goes to
the class `[compatibleNormKerMap e φ d]` over `A`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) (evaluated on a norm-kernel class)
private lemma tateCohomologyIsoOfCompatiblePair_negOne_hom_mk (e : H₁ ≃* H₂) {A : Rep k H₁}
    {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) (d : ContinuousCohomology.normKer B) :
    (tateCohomologyIsoOfCompatiblePair e φ (-1)).hom.hom
        ((modifiedHomologyZeroIsoTateNegOne B).hom.hom (Submodule.Quotient.mk d))
      = (modifiedHomologyZeroIsoTateNegOne A).hom.hom
          (Submodule.Quotient.mk (compatibleNormKerMap e φ d)) := by
  have happ := congrArg (fun m => m.hom (Submodule.Quotient.mk d))
    (tateCohomologyIsoOfCompatiblePair_negOne_conj e φ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  -- `happ : (modIso A).inv (Tate (modIso B [d])) = [compatibleNormKerMap e φ d]`;
  -- apply `(modIso A).hom` and cancel.
  apply_fun (modifiedHomologyZeroIsoTateNegOne A).hom.hom at happ
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply] at happ
  exact happ

end CompatiblePairNegOneHelper

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {A₁ A₂ A₃ : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}

-- The `_val` coherence-square rewrite and the compatible-pair conjugation both cross the
-- documented universe-`u₂` `|Q|` change-of-group coercion seam over the `.{u,u}`-pinned
-- `subrepUD` (`RestrictedNormSnakeDeflation.lean` module header, `RestrictedNormKerConj`
-- section): the `normCoinvariantsToInvariants` / `res`-coefficient `isDefEq` checks are the
-- seam the TRANSPORT-API does not cover.
-- Port note: builds at the default heartbeat budget and default transparency (measured).
/-- **Change-of-group–tying-map coherence** (the residual coinvariants-level
content of `restrictedNormKerConjIso_kernelBridgeNegOne'`).  After the categorical
kernel scaffolding of the kernel presentations has been discharged, the remaining
content is a coherence between the two independent constructions of the
change-of-group map at the coinvariants/`Ĥ⁻¹` level: the kernel-of-norm
presentation `tateCohomologyNegOneIsoKerNorm` of `subrepUD` followed by the
`LinearEquiv`-level kernel conjugation `restrictedH0CoeffNormNormKer_changeOfGroupIso`
and the underlying-vector inclusion `ker N_{subrep_U₃} ↪ (subrep_U₃)_{G/U}`, versus
the compatible-pair Tate iso `restrictedInfTransTateIso (-1)` followed by the tying
map `tateNegOneToH0 (subrep_U₃)` into `H₀` and the `H₀ ≅ (subrep_U₃)_{G/U}`
identification.

This is the pure change-of-group heart: it no longer mentions the categorical
kernels, the kernel bridges `kernelBridgeNegOne`, or the conjugation iso
`restrictedNormKerConjIso`; those are cancelled in the machine-checked reduction
`restrictedNormKerConjIso_kernelBridgeNegOne'` below.  The remaining proof chases
the coherence square `restrictedH0CoeffNormNormKer_changeOfGroupIso_val`
(`RestrictedNormSnakeDeflation.lean:401`) against the compatible-pair naturality
of `tateCohomologyIsoOfCompatiblePair` on the `Ĥ⁻¹ → A_G` tying map
(`tateCohomologyIsoOfCompatiblePair_negOne_comp_modifiedHomologyZeroToHomologyZero`,
`CFT/Foundations/TateGroupIsoNegOne.lean`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (change-of-group ↔ compatible-pair Tate iso via the deg-(-1) tying map;
--   coinvariants residual)
theorem restrictedNormKerConjIso_kernelBridgeNegOne'_coinvBridge
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (tateCohomologyNegOneIsoKerNorm (subrepUD.{u, u} h D.SU₃ D.hU₃)).hom
        ≫ (restrictedH0CoeffNormNormKer_changeOfGroupIso.{u, u}
            h D.SU₃ D.hU₃).toModuleIso.hom
        ≫ ModuleCat.ofHom (LinearMap.ker (normCoinvariantsToInvariants.{u, u}
            (Rep.subrepresentation (Rep.quotientToInvariants A₃ U.toSubgroup)
              D.SU₃ D.hU₃)).hom).subtype
      = (restrictedInfTransTateIso h D.SU₃ D.hU₃ (-1)).hom
        ≫ tateNegOneToH0
          (Rep.subrepresentation (Rep.quotientToInvariants A₃ U.toSubgroup) D.SU₃ D.hU₃)
        ≫ (groupHomology.H0Iso
            (Rep.subrepresentation (Rep.quotientToInvariants A₃ U.toSubgroup)
              D.SU₃ D.hU₃)).hom :=
  by
  -- Length (rule 6, ~55 lines with comments): necessary? Mostly — the chase is
  -- reduce-to-a-class, transport the class on each side, compare representatives. General
  -- lemmas extracted: the class-level transport by the compatible-pair iso
  -- (`tateCohomologyIsoOfCompatiblePair_negOne_hom_mk`) and the kernel-of-norm presentation on
  -- a class (`tateCohomologyNegOneIsoKerNorm_modHomIso_mk_coe'`), both above. What remains is
  -- the theorem-specific glue (the coherence square `…_changeOfGroupIso_val` and the
  -- `coinvariantsResEquiv`/`coinvariantsIsoEquiv` value lemmas); no construction is wrong and
  -- the strategy is direct, not circular.
  -- Abbreviate the change-of-group data: source rep `B = subrepUD`, target rep
  -- `A = subrep_U₃`, group relabelling
  -- `e = (QuotientGroup.quotientQuotientEquivQuotient V U h).symm`, coefficient
  -- iso `φ = restrictedInfTransCoeffIso : res e B ≅ A`.
  set A := Rep.subrepresentation (Rep.quotientToInvariants A₃ U.toSubgroup) D.SU₃ D.hU₃
    with hA
  set B := subrepUD.{u, u} h D.SU₃ D.hU₃ with hB
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  -- Write `x` as `modifiedHomologyZeroIsoTateNegOne B` of a norm-kernel class `[d]`.
  obtain ⟨w, rfl⟩ : ∃ w, (modifiedHomologyZeroIsoTateNegOne B).hom.hom w = x :=
    ⟨(modifiedHomologyZeroIsoTateNegOne B).inv.hom x, by
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]⟩
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
    ModuleCat.hom_ofHom, Submodule.subtype_apply, LinearEquiv.coe_toLinearMap]
  -- RHS transport: the compatible-pair Tate iso carries the class `[d]` (over `B`) to
  -- the class `[compatibleNormKerMap e φ d]` (over `A`), by `..._negOne_conj`.
  have hTate : (restrictedInfTransTateIso h D.SU₃ D.hU₃ (-1)).hom.hom
        ((modifiedHomologyZeroIsoTateNegOne B).hom.hom (Submodule.Quotient.mk d))
      = (modifiedHomologyZeroIsoTateNegOne A).hom.hom
          (Submodule.Quotient.mk
            (compatibleNormKerMap
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                (toSubgroup_le h)).symm
              (restrictedInfTransCoeffIso h D.SU₃ D.hU₃) d)) :=
    tateCohomologyIsoOfCompatiblePair_negOne_hom_mk _ _ d
  -- RHS: evaluate the tying composite on the transported class via the modified-homology
  -- computational handle `modHomIso_tateNegOneToH0_H0Iso_mk'`.
  rw [hTate, modHomIso_tateNegOneToH0_H0Iso_mk' A _, compatibleNormKerMap_coe]
  -- LHS: the underlying coinvariants class of the change-of-group image, via the coherence
  -- square `restrictedH0CoeffNormNormKer_changeOfGroupIso_val`.
  rw [restrictedH0CoeffNormNormKer_changeOfGroupIso_val]
  -- Reduce the source class `↑z` to `[d.val]`: `subtype ∘ tateCohomologyNegOneIsoKerNorm`
  -- is the tying composite, evaluated by the same handle over `B`.
  have hz : (↑((tateCohomologyNegOneIsoKerNorm B).hom.hom
        ((modifiedHomologyZeroIsoTateNegOne B).hom.hom (Submodule.Quotient.mk d))) :
        (Rep.coinvariantsFunctor k _).obj B)
      = ((Rep.coinvariantsMk k _).app B).hom (d : B.V) :=
    tateCohomologyNegOneIsoKerNorm_modHomIso_mk_coe' B d
  rw [hz]
  -- Both `coinvariantsMk` applications are `Representation.Coinvariants.mk`.
  simp only [Rep.coinvariantsMk_app_hom]
  -- Push the group relabelling and coefficient iso through the representative `d.val`.
  rw [show ((coinvariantsResEquiv
        (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup (toSubgroup_le h)
          ).symm B).symm
        (Representation.Coinvariants.mk B.ρ (d : B.V)))
      = Representation.Coinvariants.mk
          (Rep.res
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup (toSubgroup_le h)
              ).symm.toMonoidHom
            B).ρ (d : B.V) from by
      rw [LinearEquiv.symm_apply_eq]; exact (coinvariantsResEquiv_mk _ _ _).symm,
    coinvariantsIsoEquiv_mk]

-- The `kernelBridgeNegOne`/`kernelIsoKer` collapse over the `.{u, u}`-pinned `subrepUD`
-- crosses the documented universe-`u₂` coercion seam (`RestrictedNormSnakeDeflation.lean`
-- module header, `RestrictedNormKerConj` section): the `normCoinvariantsToInvariants`
-- `isDefEq` at the `kernelIsoKer` argument is the `|Q|` change-of-group seam the
-- TRANSPORT-API does not cover, so raise the heartbeat budget for this single
-- categorical-kernel reduction (ELABORATION.md technique 10).
set_option maxHeartbeats 400000 in
-- MEASURED (hygiene-heartbeats-27-1, re-measured in the port): times out at `isDefEq` at
-- 200000 (the `reassoc_of% hcollapse` rewrite), passes at 400000.
/-- **Change-of-group naturality of the degree-`(-1)` kernel presentation.**  The
kernel bridge `kernelBridgeNegOne (subrepUD …)` followed by the change-of-group
conjugation `restrictedNormKerConjIso` equals the change-of-group Tate iso
`restrictedInfTransTateIso (-1)` followed by the kernel bridge
`kernelBridgeNegOne (subrep_U₃)`.  Kernel-side companion of the coefficient
change-of-group identifications; δ-free, position-`3`.

Machine-checked reduction: cancelling the kernel mono `kernel.ι N_{subrep_U₃}`,
unfolding the kernel bridges (`kernelBridgeNegOne`, `restrictedNormKerConjIso`) and
cancelling the categorical kernel identifications `ModuleCat.kernelIsoKer`, reduces
the statement to the coinvariants-level coherence
`restrictedNormKerConjIso_kernelBridgeNegOne'_coinvBridge`, where all remaining
change-of-group content lives. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (kernel presentation natural w.r.t. change-of-group Tate iso)
theorem restrictedNormKerConjIso_kernelBridgeNegOne'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (kernelBridgeNegOne (subrepUD.{u, u} h D.SU₃ D.hU₃)).hom
        ≫ (restrictedNormKerConjIso.{u} h D.SU₃ D.hU₃).hom
      = (restrictedInfTransTateIso h D.SU₃ D.hU₃ (-1)).hom
        ≫ (kernelBridgeNegOne
            (Rep.subrepresentation (Rep.quotientToInvariants A₃ U.toSubgroup)
              D.SU₃ D.hU₃)).hom := by
  -- Cancel the kernel mono `kernel.ι N_{subrep_U₃}` on the right.
  refine (cancel_mono (kernel.ι (normCoinvariantsToInvariants.{u, u}
      (Rep.subrepresentation (Rep.quotientToInvariants A₃ U.toSubgroup) D.SU₃ D.hU₃)))).1 ?_
  -- RHS: chase `kernelBridgeNegOne_hom_ι` to the tying map `tateNegOneToH0 ≫ H0Iso`.
  rw [Category.assoc, Category.assoc,
    kernelBridgeNegOne_hom_ι
      (Rep.subrepresentation (Rep.quotientToInvariants A₃ U.toSubgroup) D.SU₃ D.hU₃)]
  -- Collapse `kernelBridgeNegOne.hom ≫ kernelIsoKer.hom = tateCohomologyNegOneIsoKerNorm.hom`
  -- in isolation (the universe-heavy `kernelIsoKer` `isDefEq` is confined to this `have`).
  have hcollapse :
      (kernelBridgeNegOne (subrepUD.{u, u} h D.SU₃ D.hU₃)).hom
          ≫ (ModuleCat.kernelIsoKer (normCoinvariantsToInvariants.{u, u}
              (subrepUD.{u, u} h D.SU₃ D.hU₃))).hom
        = (tateCohomologyNegOneIsoKerNorm (subrepUD.{u, u} h D.SU₃ D.hU₃)).hom := by
    rw [kernelBridgeNegOne, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  -- LHS: unfold the kernel conjugation, collapse `kernelIsoKer.inv ≫ kernel.ι = subtype`,
  -- then fold the leading two factors via `hcollapse`.
  rw [restrictedNormKerConjIso, Iso.trans_hom, Iso.trans_hom]
  simp only [Iso.symm_hom, Category.assoc]
  rw [ModuleCat.kernelIsoKer_inv_kernel_ι, reassoc_of% hcollapse]
  exact restrictedNormKerConjIso_kernelBridgeNegOne'_coinvBridge D

/-- **Closed form of the change-of-group kernel conjugation composed with the
target kernel mono** (the sole conjIso seam the transported kernel-leg closed
form crosses).  Unfolding `restrictedNormKerConjIso` and collapsing the trailing
`(kernelIsoKer N_{subrep_U₃}).inv ≫ kernel.ι` to the underlying-vector inclusion
(`ModuleCat.kernelIsoKer_inv_kernel_ι`), the conjugation iso's `.hom` followed by
`kernel.ι N_{subrep_U₃}` is the source kernel identification
`kernelIsoKer N_{subrepUD}` followed by the `LinearEquiv`-level change-of-group
kernel conjugation `restrictedH0CoeffNormNormKer_changeOfGroupIso` and the
coinvariants inclusion `ker N_{subrep_U₃} ↪ (subrep_U₃)_{G/U}`.

This is the reusable building block flagged by the parent's session-11 recon: it
isolates the change-of-group conjIso↔`kernel.ι` collapse (mirroring the LHS of
`restrictedNormKerConjIso_kernelBridgeNegOne'`) so that the transported kernel
leg's closed form `restrictedNormKerLegTransport' ≫ kernel.ι` reduces to two
`kernel.lift_ι` collapses of its `kernel.map` factors composed with this. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (change-of-group kernel conjugation ≫ target kernel mono, closed form)
theorem restrictedNormKerConjIso_hom_ι
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (restrictedNormKerConjIso.{u} h D.SU₃ D.hU₃).hom
        ≫ kernel.ι (normCoinvariantsToInvariants.{u, u}
            (Rep.subrepresentation (Rep.quotientToInvariants A₃ U.toSubgroup) D.SU₃ D.hU₃))
      = (ModuleCat.kernelIsoKer (normCoinvariantsToInvariants.{u, u}
            (subrepUD.{u, u} h D.SU₃ D.hU₃ :
              Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)))).hom
        ≫ (restrictedH0CoeffNormNormKer_changeOfGroupIso.{u, u} h D.SU₃ D.hU₃).toModuleIso.hom
        ≫ ModuleCat.ofHom (normCoinvariantsToInvariants.{u, u}
            (Rep.subrepresentation (Rep.quotientToInvariants A₃ U.toSubgroup)
              D.SU₃ D.hU₃)).hom.ker.subtype :=
    by
  rw [restrictedNormKerConjIso, Iso.trans_hom, Iso.trans_hom]
  simp only [Iso.symm_hom, Category.assoc]
  rw [ModuleCat.kernelIsoKer_inv_kernel_ι]

-- REMOVED (fix-1, refuted): `restrictedNormKerLegTransport'_kernelι` asserted the
-- OLD `N_Q²` closed form of `restrictedNormKerLegTransport'` (step-A `h0CoeffNorm`
-- `kernel.map` ≫ bridge `(coinv).map restrictedInvCoeffNormLE` `kernel.map` ≫
-- change-of-group conjIso).  After fix-1 the leg IS the honest single-`N_{U/V}`
-- `kernel.lift`, so that closed form is FALSE (off by `|Q|`); the theorem is
-- deleted rather than sorried.  Its only helper `restrictedNormKerConjIso_hom_ι`
-- (above) is now unused but kept (it is a true conjIso↔kernel.ι collapse).

-- REMOVED (refuted; task `…-3-negoneleg-refactor`, session 6).  Two theorems
-- previously lived here and have been DELETED because they are FALSE as stated:
--
--   * `restrictedDeflationTateNegOne_factor'` — asserted the honest single-`N_Q`
--     deflation `restrictedDeflationTateNegOne` equals
--     `deflationTateNegOne subrep_V₃ Q` (`N_Q`) ≫ `Ĥ⁻¹(restrictedInvCoeffNormLE)`
--     (`N_Q`) ≫ change-of-group, i.e. `N_Q` applied TWICE.
--   * `restrictedDeflationTateNegOne_kernelMap'` — asserted the conjugated honest
--     deflation equals the double-counting transported kernel leg
--     `restrictedNormKerLegTransport'`.
--
-- Both are off by `|Q| = [U:V]`.  Rigorous counterexample (see the refactor
-- task description): G = ℤ/2×ℤ/2, U = ℤ/2, V = ⊥, A = ℤ/4 trivial, c = 1 gives
-- honest LHS `[2] ≠ 0` but the double-count RHS `[4] = 0` in Ĥ⁻¹(ℤ/2, ℤ/4).
-- They were only consumed by the grandparent
-- `restrictedTateδ_deflationCore_negOne'`
-- (`RestrictedDeflationTateZeroCore.lean`), whose proof previously routed through
-- them and was therefore false-backed; that grandparent has been re-pointed to an
-- honest `sorry` (proof task `…-3`) to be discharged by a direct δ-naturality
-- chase on the honest single-`N_Q` transitions, WITHOUT any change-of-group
-- kernel snake.  See the refactor task notes (session 6) for the route.  The
-- true helper `restrictedNormKerConjIso_kernelBridgeNegOne'` (above) is kept.

end ClassFieldTheory
