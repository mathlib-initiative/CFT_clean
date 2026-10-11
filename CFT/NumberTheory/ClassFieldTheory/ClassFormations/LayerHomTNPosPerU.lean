/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerHomTNNaturalPos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryagin

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeHomTNPontryagin

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTNFaithfulPontryagin

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomLayerProfiniteFinite

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso


/-!
# Per-`U` positive-degree layer Nakayama–Tate `MulEquiv` (Pontryagin form, `i ≥ 2`)

This module states the **pointwise (per open normal `U`)** underlying `MulEquiv`
for the object-level positive-degree layer Nakayama–Tate isomorphism
`layerNakayamaTatePosIsoComponent` (`CFT/ClassFormations/LayerHomTNNaturalPos.lean`,
`class-formations-8-3-1-1-1`).  It is the positive-degree (inflation/colimit)
transpose of the `i ≤ 0` sibling `class-formations-8-1-1-1-2`.

Fix `G` profinite, `C` with `fm : FormationModule C`, `A : Rep ℤ G` finitely
generated and `ℤ`-free (`[Module.Finite ℤ A] [Module.Free ℤ A]`), discrete
(`hA : IsDiscrete A`), and a degree `2 ≤ i` (so the A-side degree `2 - i ≤ 0`).
For each `U : (OpenNormalSubgroup G)ᵒᵖ` the deliverable is a group isomorphism
```
Multiplicative ↥((finiteLayerSystem (Hom A C) i.toNat).obj U)
  ≃* PontryaginDual (Multiplicative ↥((tateProfiniteDiagram A (2 - i) _).obj U.unop))
```
i.e. `Multiplicative Hⁱ(G/U, Hom(A,C)^U) ≃* (Ĥ^{2-i}(G/U, A^U))ᵛ`, where the
**Hom side** is the positive-degree ordinary-cohomology finite layer
`groupCohomology (Rep.quotientToInvariants (Hom A C) U.unop) i.toNat` (`Ĥⁱ = Hⁱ`) and the **A side**
is the nonpositive-degree deflation Tate layer
`(tateCohomologyFunctor (2-i)).obj (Rep.quotientToInvariants A U.unop)`.

## Route (mirror of the `i ≤ 0` sibling, transposed)

For a general `U` (not necessarily acting trivially on `A`) the naive coefficient
identification `Hom(A,C)^U ≅ Hom(A^U, C^U)` is **false**; one reduces to a finite
quotient exactly as the finiteness route `finite_tateLayer_homRep`
(`HomLayerProfiniteFinite.lean`) does:

* choose an open normal `W ≤ U` acting trivially on `A` (`exists_openNormal_isFixedBy`),
  set `Γ = G ⧸ W`, `N = U/W`;
* apply the **positive-degree coefficient-reduction cohomology iso**
  (`class-formations-8-3-1-1-1-1-2`, the iso analogue of
  `homLayerCoeffReductionFinite`, built on `homFixedReductionIso`) to identify
  `Ĥⁱ(G/U, Hom(A,C)^U) ≅ Ĥⁱ(Γ/N, Hom(A^W, C^W)^N)`;
* apply the **relative finite Nakayama–Tate iso in Pontryagin form**
  (`class-formations-8-3-1-1-1-1-1`, based on the reusable finite-group heart
  `nakayamaTatePontryaginEquiv`, `class-formations-8-1-1-1-1`) to the finite group
  `Γ` with `A' = A^W`, `C' = C^W`, giving
  `Multiplicative Ĥⁱ(Γ/N, Hom(A^W,C^W)^N) ≃* PD(Multiplicative Ĥ^{2-i}(Γ/N, (A^W)^N))`;
* reconcile the degrees: on the Hom side pass `Ĥⁱ ↔ Hⁱ` via
  `tateCohomologyIsoGroupCohomology` (`i ≥ 1`) to match `finiteLayerSystem`; on the
  A side `(A^W)^N = A^U` matches `tateProfiniteDiagram A (2-i)`.

The two heavy inputs (the relative Nakayama–Tate duality **iso** and the
coefficient-reduction **iso**) do not yet exist — only their *finiteness* analogues
(`finite_relativeHomFixedLayer`, `homLayerCoeffReductionFinite`) are available.
They are therefore filed as prerequisite children
(`class-formations-8-3-1-1-1-1-1`, `class-formations-8-3-1-1-1-1-2`) and this
module's deliverable `homSidePosLayerPontryaginEquiv` is the final **assembly**
step, discharged by `class-formations-8-3-1-1-1-1-3`.

Once this lands, `class-formations-8-3-1-1-1` packages this per-`U` `MulEquiv` into
the `FiniteGrp` iso `layerNakayamaTatePosIsoComponent` exactly as
`finiteLayerPontryaginDualIsoComponent` (`LayerPontryaginDualNatural.lean`) does.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] {C : Rep ℤ G}

/-- **Canonical trivializing reduction subgroup** for the positive-degree layer
Nakayama–Tate assembly at `U`: `W := U.unop ⊓ W₀`, where `W₀` is a fixed open
normal subgroup acting trivially on `A` (`exists_openNormal_isFixedBy`).  Chosen
per object `U` so that `W ≤ U.unop` and `W` fixes `A`.  Exposed top-level (rather
than as a proof-local `Classical.choose`) so the per-factor equivs of
`homSidePosLayerPontryaginEquiv` and their naturality can be stated against a
shared, named reduction group. -/
-- blueprint.tex cf:nakayama-tate-profinite (per-`U` reduction subgroup, `i ≥ 2`)
noncomputable def posLayerRedW (hA : IsDiscrete A) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    OpenNormalSubgroup G :=
  U.unop ⊓ (exists_openNormal_isFixedBy A hA
    (by convert (inferInstance : Module.Finite ℤ A) using 2; exact Subsingleton.elim _ _)).choose

omit [Module.Free ℤ A] in
/-- `posLayerRedW A hA U` lies in the fixed trivializing group `W₀` it is cut out of
(the right-hand meet factor; API lemma, so consumers need not unfold `posLayerRedW`). -/
lemma posLayerRedW_le_fixer (hA : IsDiscrete A) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (posLayerRedW A hA U : Subgroup G) ≤ ((exists_openNormal_isFixedBy A hA
      (by convert (inferInstance : Module.Finite ℤ A) using 2; exact Subsingleton.elim _ _)
      ).choose : Subgroup G) :=
  inf_le_right

omit [Module.Free ℤ A] in
/-- `posLayerRedW A hA U` fixes `A`. -/
lemma posLayerRedW_isFixedBy (hA : IsDiscrete A) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    IsFixedBy A ((posLayerRedW A hA U : Subgroup G)) :=
  (exists_openNormal_isFixedBy A hA
    (by convert (inferInstance : Module.Finite ℤ A) using 2; exact Subsingleton.elim _ _)
    ).choose_spec.mono (posLayerRedW_le_fixer A hA U)

omit [Module.Free ℤ A] in
/-- `posLayerRedW A hA U ≤ U.unop`. -/
lemma posLayerRedW_le (hA : IsDiscrete A) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (posLayerRedW A hA U : Subgroup G) ≤ (U.unop : Subgroup G) :=
  inf_le_left

omit [Module.Free ℤ A] in
/-- **Monotonicity of the reduction subgroup along a transition.**  For a
transition `f : U ⟶ K` in `(OpenNormalSubgroup G)ᵒᵖ` (so `f.unop : K.unop ⟶
U.unop`, i.e. `K.unop ≤ U.unop`), the chosen reduction groups satisfy
`posLayerRedW A hA K ≤ posLayerRedW A hA U`.  Both share the *same* fixed
trivializing group `W₀ = (exists_openNormal_isFixedBy A hA _).choose`, so the
inequality is `K.unop ⊓ W₀ ≤ U.unop ⊓ W₀`, i.e. `inf_le_inf_right`.  This is the
single `W`-compatibility fact all three per-factor naturality lemmas of
`homSidePosLayerPontryaginEquiv` thread (the varying reduction group is the only
source of difficulty absent in the `i ≤ 0` sibling, whose coefficient is fixed). -/
-- blueprint.tex cf:nakayama-tate-profinite (reduction-subgroup monotonicity, `i ≥ 2`)
lemma posLayerRedW_le_of_unop_le (hA : IsDiscrete A) {U K : (OpenNormalSubgroup G)ᵒᵖ}
    (h : (K.unop : Subgroup G) ≤ (U.unop : Subgroup G)) :
    (posLayerRedW A hA K : Subgroup G) ≤ (posLayerRedW A hA U : Subgroup G) :=
  inf_le_inf_right _ h

/-- **Reduction-group quotient map across the two reduction worlds.**  For a
transition `f : U ⟶ K` in `(OpenNormalSubgroup G)ᵒᵖ` (so `K.unop ≤ U.unop` and
hence `W_K = posLayerRedW A hA K ≤ posLayerRedW A hA U = W_U` by
`posLayerRedW_le_of_unop_le`), this is the group homomorphism
`G ⧸ W_K →* G ⧸ W_U` induced by the identity on `G`, i.e.
`QuotientGroup.map W_K W_U (id) (W_K ≤ W_U)`.  It is the shared substrate on which
the two reduced-transition maps of `homSidePosLayerPontryaginEquiv` (the A-side
deflation and the Hom-side inflation) are built: both change reduction world by
descending along this map.  Pure group theory. -/
-- blueprint.tex cf:nakayama-tate-profinite (reduction-world quotient map, `i ≥ 2`)
-- `@[implicit_reducible]`: a transparent wrapper (`QuotientGroup.map` of `MonoidHom.id G`
-- between two known quotients; the inclusion is a Prop).
@[implicit_reducible]
noncomputable def posLayerRedInner (hA : IsDiscrete A)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K) :
    (G ⧸ (posLayerRedW A hA K : Subgroup G)) →* (G ⧸ (posLayerRedW A hA U : Subgroup G)) :=
  QuotientGroup.map (posLayerRedW A hA K : Subgroup G) (posLayerRedW A hA U : Subgroup G)
    (MonoidHom.id G)
    (by rw [Subgroup.comap_id]; exact posLayerRedW_le_of_unop_le A hA (leOfHom f.unop))

omit [Module.Free ℤ A] in
/-- Naturality of `mk'` against `posLayerRedInner`: on the nose
`posLayerRedInner A hA f (mk' W_K g) = mk' W_U g` (the identity on `G` is
transported through the two reduction-group quotients). -/
-- blueprint.tex cf:nakayama-tate-profinite (`mk'` naturality, `i ≥ 2`)
lemma posLayerRedInner_mk' (hA : IsDiscrete A)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K) (g : G) :
    posLayerRedInner A hA f (QuotientGroup.mk' (posLayerRedW A hA K : Subgroup G) g)
      = QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G) g := by
  simp only [posLayerRedInner, QuotientGroup.mk'_apply, QuotientGroup.map_mk, MonoidHom.id_apply]

omit [Module.Free ℤ A] in
/-- `posLayerRedInner` carries `N_K = K.unop.map (mk' W_K)` into
`N_U = U.unop.map (mk' W_U)`.  Uses `K.unop ≤ U.unop` and the `mk'` naturality
`posLayerRedInner_mk'`.  This is the compatibility fact `posLayerRedQ` consumes. -/
-- blueprint.tex cf:nakayama-tate-profinite (`N_K ↦ N_U` compatibility, `i ≥ 2`)
lemma posLayerRedInner_mapsTo (hA : IsDiscrete A)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K) :
    ((K.unop : Subgroup G).map (QuotientGroup.mk' (posLayerRedW A hA K : Subgroup G))).map
        (posLayerRedInner A hA f)
      ≤ (U.unop : Subgroup G).map (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G)) := by
  rw [Subgroup.map_le_iff_le_comap]
  rintro x hx
  rw [Subgroup.mem_map] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  rw [Subgroup.mem_comap, posLayerRedInner_mk']
  exact Subgroup.mem_map_of_mem _ (leOfHom f.unop hk)

/-- **Descended group homomorphism between the two reduced worlds.**  Building on
`posLayerRedInner` and the compatibility `posLayerRedInner_mapsTo`, this is the
map `(G ⧸ W_K) ⧸ N_K →* (G ⧸ W_U) ⧸ N_U` between the iterated reduction
quotients (`N_? = ?.unop.map (mk' W_?)`).  Both reduced-transition maps consume
`posLayerRedQ` as their change-of-group homomorphism.  Pure group theory. -/
-- blueprint.tex cf:nakayama-tate-profinite (descended reduced-world hom, `i ≥ 2`)
-- `@[implicit_reducible]`: a transparent wrapper (`QuotientGroup.map` of `posLayerRedInner`
-- between two known iterated quotients; the normality instances and inclusion are Props).
@[implicit_reducible]
noncomputable def posLayerRedQ (hA : IsDiscrete A)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K) :
    letI : ((K.unop : Subgroup G).map
        (QuotientGroup.mk' (posLayerRedW A hA K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((U.unop : Subgroup G).map
        (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    (((G ⧸ (posLayerRedW A hA K : Subgroup G)) ⧸
        ((K.unop : Subgroup G).map (QuotientGroup.mk' (posLayerRedW A hA K : Subgroup G)))) →*
      ((G ⧸ (posLayerRedW A hA U : Subgroup G)) ⧸
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))))) := by
  letI : ((K.unop : Subgroup G).map
      (QuotientGroup.mk' (posLayerRedW A hA K : Subgroup G))).Normal :=
    Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((U.unop : Subgroup G).map
      (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  exact QuotientGroup.map _ _ (posLayerRedInner A hA f)
    ((Subgroup.map_le_iff_le_comap).mp (posLayerRedInner_mapsTo A hA f))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Underlying `mk (mk x) ↦ mk x` computation of Noether's third isomorphism
equivalence (`QuotientGroup.quotientQuotientEquivQuotient`), the equiv-coe form
of `QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk`. -/
lemma quotientQuotientEquivQuotient_mk_mk (N M : Subgroup G) [N.Normal] [M.Normal]
    (h : N ≤ M) (x : G) :
    QuotientGroup.quotientQuotientEquivQuotient N M h
        (QuotientGroup.mk (QuotientGroup.mk x)) = QuotientGroup.mk x :=
  QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk N M h x

omit [Module.Free ℤ A] in
/-- **Noether-III compatibility triangle.**  Let
`eU : (G ⧸ W_U) ⧸ N_U ≃* G ⧸ U.unop` and `eK : (G ⧸ W_K) ⧸ N_K ≃* G ⧸ K.unop`
be the two-step Noether-third-isomorphism equivalences
(`QuotientGroup.quotientQuotientEquivQuotient`).  Then `posLayerRedQ` intertwines
the honest transition `QuotientGroup.map K.unop U.unop (id) (K.unop ≤ U.unop)`
with the reduction-world identification: `eU ∘ posLayerRedQ = (honest) ∘ eK`.
This is what lets the sibling reduced-transition maps rewrite the reduced
inflation/deflation as the honest one transported across `eU`/`eK`. -/
-- blueprint.tex cf:nakayama-tate-profinite (Noether-III naturality triangle, `i ≥ 2`)
lemma posLayerRedQ_naturality (hA : IsDiscrete A)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K) :
    letI : ((K.unop : Subgroup G).map
        (QuotientGroup.mk' (posLayerRedW A hA K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((U.unop : Subgroup G).map
        (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    (QuotientGroup.quotientQuotientEquivQuotient (posLayerRedW A hA U : Subgroup G)
        (U.unop : Subgroup G) (posLayerRedW_le A hA U)).toMonoidHom.comp
        (posLayerRedQ A hA f)
      = (QuotientGroup.map (K.unop : Subgroup G) (U.unop : Subgroup G) (MonoidHom.id G)
          (by rw [Subgroup.comap_id]; exact leOfHom f.unop)).comp
          (QuotientGroup.quotientQuotientEquivQuotient (posLayerRedW A hA K : Subgroup G)
            (K.unop : Subgroup G) (posLayerRedW_le A hA K)).toMonoidHom := by
  let : ((K.unop : Subgroup G).map
      (QuotientGroup.mk' (posLayerRedW A hA K : Subgroup G))).Normal :=
    Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((U.unop : Subgroup G).map
      (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  refine MonoidHom.ext fun x => ?_
  induction x using QuotientGroup.induction_on with
  | H y =>
    induction y using QuotientGroup.induction_on with
    | H g =>
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, posLayerRedQ,
        posLayerRedInner, QuotientGroup.map_mk, MonoidHom.id_apply]
      rw [quotientQuotientEquivQuotient_mk_mk, quotientQuotientEquivQuotient_mk_mk,
        QuotientGroup.map_mk, MonoidHom.id_apply]

/-- **Hom-side coefficient/degree reduction factor** of
`homSidePosLayerPontryaginEquiv`: `Hⁱ(G/U, Hom(A,C)^U) ≃* Ĥⁱ(Γ/N, Hom(A^W,C^W)^N)`
for `W = posLayerRedW A hA U`, `Γ = G ⧸ W`, `N = Ū = U/W`.  It composes the
`Ĥⁱ ↔ Hⁱ` comparison (`tateCohomologyIsoGroupCohomology`, `i ≥ 1`), the degree
relabel `(i.toNat : ℤ) = i`, and the coefficient-reduction cohomology iso
(`homLayerCoeffReductionCohomologyIso`). -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side reduction factor, `i ≥ 2`)
noncomputable def homSidePosLayerReductionEquiv (hA : IsDiscrete A) (i : ℤ) (hi : 2 ≤ i)
    (U : (OpenNormalSubgroup G)ᵒᵖ) :
    Multiplicative ↥((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj U)
      ≃* Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
          (Rep.quotientToInvariants
            ((Rep.ihom (Rep.quotientToInvariants A (posLayerRedW A hA U : Subgroup G))).obj
              (Rep.quotientToInvariants C (posLayerRedW A hA U : Subgroup G)))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))))) := by
  classical
  haveI : NeZero i.toNat := ⟨by omega⟩
  have hdeg : ((i.toNat : ℤ)) = i := Int.toNat_of_nonneg (by omega)
  have hW : IsFixedBy A ((posLayerRedW A hA U : Subgroup G)) := posLayerRedW_isFixedBy A hA U
  have hWU : (posLayerRedW A hA U : Subgroup G) ≤ (U.unop : Subgroup G) := posLayerRedW_le A hA U
  letI : (posLayerRedW A hA U : Subgroup G).Normal := (posLayerRedW A hA U).isNormal'
  letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  let hom1 :=
    (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U.unop : Subgroup G)) i.toNat).symm
  let homcast :
      tateCohomology
          (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U.unop : Subgroup G)) ((i.toNat : ℤ))
        ≅ tateCohomology
          (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U.unop : Subgroup G)) i :=
    eqToIso (by rw [hdeg])
  let homred := homLayerCoeffReductionCohomologyIso A C U.unop (posLayerRedW A hA U) hW hWU i
  exact AddEquiv.toMultiplicative (hom1 ≪≫ homcast ≪≫ homred).toLinearEquiv.toAddEquiv

/-- **A-side dualization factor** of `homSidePosLayerPontryaginEquiv`:
`PD(Ĥ^{2-i}(Γ/N, (A^W)^N)) ≃* PD(Ĥ^{2-i}(G/U, A^U))`, the Pontryagin dual of the
Noether-III reconciliation `(A^W)^N ≅ A^U` (`infTransEquiv`/`infTransCoeffIso`)
dualized via `pontryaginDualLayerCongr`. -/
-- blueprint.tex cf:nakayama-tate-profinite (A-side dualization factor, `i ≥ 2`)
noncomputable def homSidePosLayerASideEquiv (hA : IsDiscrete A) (i : ℤ) (hi : 2 ≤ i)
    (U : (OpenNormalSubgroup G)ᵒᵖ) :
    PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants
              (Rep.quotientToInvariants A (posLayerRedW A hA U : Subgroup G))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))))))
      ≃* PontryaginDual (Multiplicative
        ↥((tateProfiniteDiagram A (2 - i) (by omega)).obj U.unop)) := by
  classical
  have hWU : (posLayerRedW A hA U : Subgroup G) ≤ (U.unop : Subgroup G) := posLayerRedW_le A hA U
  letI : (posLayerRedW A hA U : Subgroup G).Normal := (posLayerRedW A hA U).isNormal'
  letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  let aIso :=
    TateCohomology.tateCohomologyIsoOfCompatiblePair
      (QuotientGroup.quotientQuotientEquivQuotient (posLayerRedW A hA U : Subgroup G)
        (U.unop : Subgroup G) hWU).symm
      (TateCohomology.infTransCoeffIso A (posLayerRedW A hA U : Subgroup G)
        (U.unop : Subgroup G) hWU) (2 - i)
  exact pontryaginDualLayerCongr aIso.symm

/-- **Reduced A-side transition map** across the two reduction worlds `W_K ≤ W_U`.
For a transition `f : U ⟶ K` in `(OpenNormalSubgroup G)ᵒᵖ` (so `K.unop ≤ U.unop`),
this is the Pontryagin dual of the reduced **deflation** on the nonpositive-degree
A-side layer, a group homomorphism
```
PD(Ĥ^{2-i}((G/W_U)/N_U, (A^{W_U})^{N_U}))  →*  PD(Ĥ^{2-i}((G/W_K)/N_K, (A^{W_K})^{N_K}))
```
shared by the per-factor naturality factors `class-formations-8-3-1-1-1-1-4-2`
(relative NT, target) and `-4-3` (A-side dualization, source) of
`homSidePosLayerPontryaginEquiv`.

Since `2 ≤ i` we have `2 - i ≤ 0`, so this is a nonpositive-degree
(homology/deflation) transition matching `tateProfiniteTransition`; the honest
reduced deflation runs finer→coarser (`K`-world → `U`-world) and the Pontryagin
dual reverses the arrow to the stated `U ⟶ K` direction.

**Construction (transported route).** Each reduced A layer is identified with the
honest deflation layer `(tateProfiniteDiagram A (2-i)).obj U.unop = Ĥ^{2-i}(G/U, A^U)`
via the A-side factor `homSidePosLayerASideEquiv` (the Noether-III
coefficient/group reconciliation `(A^{W_U})^{N_U} ≅ A^U`,
`infTransEquiv`/`infTransCoeffIso`, dualized).  Between the honest layers we apply
the honest deflation transition of `aSidePosLayerDualFunctor`, whose underlying
content-bearing map is `tateProfiniteTransition A hUK (2-i)`.  Transporting back
via the `K`-world factor gives the reduced transition.  The genuine
deflation content lives inside `aSidePosLayerDualFunctor.map` — no fake or weaker
map is introduced here. -/
-- blueprint.tex cf:nakayama-tate-profinite (reduced A-side transition, `i ≥ 2`)
noncomputable def homSidePosLayerReducedATransition (hA : IsDiscrete A) (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K) :
    PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants
              (Rep.quotientToInvariants A (posLayerRedW A hA U : Subgroup G))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))))))
      →* PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants
              (Rep.quotientToInvariants A (posLayerRedW A hA K : Subgroup G))
              ((K.unop : Subgroup G).map
                (QuotientGroup.mk' (posLayerRedW A hA K : Subgroup G)))))) :=
  (homSidePosLayerASideEquiv A hA i hi K).symm.toMonoidHom.comp
    (((PontryaginDual.map
          (layerHomToMulCont
            ((tateProfiniteDiagram A (2 - i) (by omega)).map f.unop))).toMonoidHom).comp
      (homSidePosLayerASideEquiv A hA i hi U).toMonoidHom)

omit [Module.Free ℤ A] in
/-- **Computational unfolding** of `homSidePosLayerReducedATransition` into its
transported three-factor form: dualize/transport into the honest `U`-layer via
`homSidePosLayerASideEquiv`, apply the honest deflation-dual
`PontryaginDual.map (layerHomToMulCont (tateProfiniteDiagram A (2-i)).map f.unop)`,
and transport back via `(homSidePosLayerASideEquiv K).symm`.  This is the form the
naturality factors `-4-2`/`-4-3` rewrite against to state their squares.  Proved
by `rfl` (composition of monoid homs). -/
theorem homSidePosLayerReducedATransition_apply (hA : IsDiscrete A) (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (χ : PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants
              (Rep.quotientToInvariants A (posLayerRedW A hA U : Subgroup G))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))))))) :
    homSidePosLayerReducedATransition A hA i hi f χ
      = (homSidePosLayerASideEquiv A hA i hi K).symm
          (PontryaginDual.map
            (layerHomToMulCont ((tateProfiniteDiagram A (2 - i) (by omega)).map f.unop))
            (homSidePosLayerASideEquiv A hA i hi U χ)) := rfl

omit [Module.Free ℤ A] in
/-- **Honest-transition form** of the unfolding: the middle deflation-dual step
is exactly `(aSidePosLayerDualFunctor A (2-i) _).map f` applied.  This lets factor
`-4-3` (A-side dualization) state its naturality square directly against the
honest A-side layer-dual functor. -/
theorem homSidePosLayerReducedATransition_apply_aSide (hA : IsDiscrete A) (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (χ : PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants
              (Rep.quotientToInvariants A (posLayerRedW A hA U : Subgroup G))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))))))) :
    homSidePosLayerReducedATransition A hA i hi f χ
      = (homSidePosLayerASideEquiv A hA i hi K).symm
          ((aSidePosLayerDualFunctor A (2 - i) (by omega)).map f
            (homSidePosLayerASideEquiv A hA i hi U χ)) := by
  rw [homSidePosLayerReducedATransition_apply, aSidePosLayerDualFunctor_map_apply]

omit [Module.Free ℤ A] in
/-- **Per-transition naturality of the A-side dualization factor**
`homSidePosLayerASideEquiv` (`i ≥ 2`).  For a transition `f : U ⟶ K` in
`(OpenNormalSubgroup G)ᵒᵖ` (so `f.unop : K.unop ⟶ U.unop`, `K.unop ≤ U.unop`), the
A-side factor intertwines
  * on the **source** (reduced) side, the reduced A-side transition
    `homSidePosLayerReducedATransition` across the different reduction worlds
    `W_K = posLayerRedW A hA K ≤ W_U = posLayerRedW A hA U`, and
  * on the **target** (honest) side, the Pontryagin dual of the honest A-side
    **deflation** transition of `tateProfiniteDiagram A (2 - i)` along `f.unop`,
    `PontryaginDual.map (layerHomToMulCont ((tateProfiniteDiagram A (2-i)).map f.unop))`.

The naturality square is the A-side leg of the per-factor decomposition of
`homSidePosLayerPontryaginEquiv` (assembled in `class-formations-8-3-1-1-2`); its
genuine deflation content is carried by `aSidePosLayerDualFunctor.map` and by the
relative-NT factor `class-formations-8-3-1-1-1-1-4-2`, so against the transported
reduced transition (`homSidePosLayerReducedATransition`, from
`class-formations-8-3-1-1-1-1-4-4-2`) the square reduces to
`MulEquiv.apply_symm_apply`. -/
-- blueprint.tex cf:nakayama-tate-profinite (A-side dualization factor naturality, `i ≥ 2`)
theorem homSidePosLayerASideEquiv_naturality (hA : IsDiscrete A) (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (χ : PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants
              (Rep.quotientToInvariants A (posLayerRedW A hA U : Subgroup G))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))))))) :
    homSidePosLayerASideEquiv A hA i hi K
        (homSidePosLayerReducedATransition A hA i hi f χ)
      = PontryaginDual.map
          (layerHomToMulCont ((tateProfiniteDiagram A (2 - i) (by omega)).map f.unop))
          (homSidePosLayerASideEquiv A hA i hi U χ) := by
  rw [homSidePosLayerReducedATransition_apply, MulEquiv.apply_symm_apply]

-- `respectTransparency.types`: `(tateProfiniteDiagram …).obj U ≡
-- (tateCohomologyFunctor …).obj (Rep.quotientToInvariants …)` carrier seam.
omit [Module.Free ℤ A] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Honest-functor form** of `homSidePosLayerASideEquiv_naturality`: the target
deflation-dual is stated as `(aSidePosLayerDualFunctor A (2-i) _).map f` applied,
matching the A-side layer-dual functor that appears in the assembled
`layerNakayamaTatePosNatIso` naturality square. -/
-- blueprint.tex cf:nakayama-tate-profinite (A-side dualization factor naturality, functor form,
-- `i ≥ 2`)
theorem homSidePosLayerASideEquiv_naturality_aSide (hA : IsDiscrete A) (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (χ : PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants
              (Rep.quotientToInvariants A (posLayerRedW A hA U : Subgroup G))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))))))) :
    homSidePosLayerASideEquiv A hA i hi K
        (homSidePosLayerReducedATransition A hA i hi f χ)
      = (aSidePosLayerDualFunctor A (2 - i) (by omega)).map f
          (homSidePosLayerASideEquiv A hA i hi U χ) := by
  rw [homSidePosLayerReducedATransition_apply_aSide, MulEquiv.apply_symm_apply]

end ClassFieldTheory
