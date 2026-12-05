import Lean.Util.CollectAxioms
import Mathlib.AlgebraicGeometry.Gluing
import PrimalitySheafVerification.ManuscriptAudit.CuspNormalizedNativeOverlap

/-! The projective line is the usual gluing of two polynomial lines by
inversion. Its identification with the actual proper cusp normalization
is given by the literal normalized charts. -/

namespace ManuscriptAudit.CuspNormalizedProjectiveLine

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CuspProjectiveNormalization (normalizedCusp)
open CuspNormalizedNativeCharts (affineInclusion lineInclusion)
open CuspNormalizedNativeOverlap (toAffine overlap_isPullback charts_cover)
open CuspChartIntersection (laurentToAffineLine)

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u
variable (K : Type u) [Field K]

private abbrev B := Spec (CommRingCat.of (Polynomial K))
private abbrev L := Spec (CommRingCat.of (LaurentPolynomial K))

private instance overlapAffine_open : IsOpenImmersion (toAffine K) := by
  let e := Scheme.Spec.mapIso (LaurentPolynomial.invert (R := K)).toRingEquiv.toCommRingCatIso.op
  have h : toAffine K = e.hom ≫ laurentToAffineLine K := by
    change Spec.map (CommRingCat.ofHom (CuspYChartOverlapAlgebra.lineLaurent K).toRingHom) =
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := K)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (LaurentPolynomial K)))
    rw [← Spec.map_comp]
    rfl
  rw [h]
  infer_instance

private def overlapIn : Bool → (L K ⟶ B K)
  | false => toAffine K
  | true => laurentToAffineLine K

private abbrev diagram := WidePushoutShape.wideSpan (L K) (fun _ : Bool ↦ B K) (overlapIn K)

private instance diagram_open {i j : WidePushoutShape Bool} (f : i ⟶ j) :
    IsOpenImmersion ((diagram K).map f) := by
  cases f with
  | id i =>
    change IsOpenImmersion ((diagram K).map (𝟙 i))
    rw [(diagram K).map_id]
    infer_instance
  | init b =>
    cases b
    · exact inferInstanceAs (IsOpenImmersion (toAffine K))
    · exact inferInstanceAs (IsOpenImmersion (laurentToAffineLine K))

/-- The projective line given by its standard two-chart construction. -/
abbrev projectiveLine : Scheme.{u} := colimit (diagram K)

abbrev chart (b : Bool) : B K ⟶ projectiveLine K := colimit.ι (diagram K) (some b)

private def chartMap : Bool → (B K ⟶ normalizedCusp K)
  | false => affineInclusion K
  | true => lineInclusion K

private def cover : (normalizedCusp K).OpenCover where
  I₀ := Bool
  X _ := B K
  f := chartMap K
  mem₀ := by
    change Presieve.ofArrows (fun _ : Bool ↦ B K) (chartMap K) ∈
      Scheme.precoverage @IsOpenImmersion (normalizedCusp K)
    apply (Scheme.ofArrows_mem_precoverage_iff @IsOpenImmersion).mpr
    refine ⟨?_, ?_⟩
    · intro x
      have hx : x ∈ (affineInclusion K).opensRange ⊔ (lineInclusion K).opensRange := by
        rw [charts_cover]
        trivial
      change x ∈ Set.range (affineInclusion K) ∨ x ∈ Set.range (lineInclusion K) at hx
      rcases hx with ⟨a, ha⟩ | ⟨b, hb⟩
      · exact ⟨false, a, ha⟩
      · exact ⟨true, b, hb⟩
    · intro i
      cases i
      · exact inferInstanceAs (IsOpenImmersion (affineInclusion K))
      · exact inferInstanceAs (IsOpenImmersion (lineInclusion K))

private def cocone : Cocone (diagram K) :=
  WidePushoutShape.mkCocone (toAffine K ≫ affineInclusion K) (chartMap K) (by
    intro i
    cases i
    · rfl
    · exact (overlap_isPullback K).w.symm)

private def toNormalized : projectiveLine K ⟶ normalizedCusp K :=
  colimit.desc (diagram K) (cocone K)

private theorem chart_toNormalized (b : Bool) :
    chart K b ≫ toNormalized K = chartMap K b :=
  colimit.ι_desc (cocone K) (some b)

private theorem chart_overlap (b : Bool) :
    overlapIn K b ≫ chart K b = colimit.ι (diagram K) none :=
  colimit.w (diagram K) (WidePushoutShape.Hom.init b)

private theorem compat_forward :
    pullback.fst ((cover K).f false) ((cover K).f true) ≫ chart K false =
    pullback.snd _ _ ≫ chart K true := by
  let h := overlap_isPullback K
  apply (cancel_epi h.isoPullback.hom).mp
  change h.isoPullback.hom ≫ pullback.fst (affineInclusion K) (lineInclusion K) ≫ chart K false =
    h.isoPullback.hom ≫ pullback.snd (affineInclusion K) (lineInclusion K) ≫ chart K true
  rw [← Category.assoc, ← Category.assoc, h.isoPullback_hom_fst, h.isoPullback_hom_snd]
  exact (chart_overlap K false).trans (chart_overlap K true).symm

private theorem compat (a b : Bool) :
    pullback.fst ((cover K).f a) ((cover K).f b) ≫ chart K a =
    pullback.snd _ _ ≫ chart K b := by
  cases a <;> cases b
  · have h : pullback.fst ((cover K).f false) ((cover K).f false) =
        pullback.snd ((cover K).f false) ((cover K).f false) :=
      (cancel_mono ((cover K).f false)).mp pullback.condition
    rw [h]
  · exact compat_forward K
  · apply (cancel_epi (pullbackSymmetry ((cover K).f false) ((cover K).f true)).hom).mp
    rw [pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
    exact (compat_forward K).symm
  · have h : pullback.fst ((cover K).f true) ((cover K).f true) =
        pullback.snd ((cover K).f true) ((cover K).f true) :=
      (cancel_mono ((cover K).f true)).mp pullback.condition
    rw [h]

private def fromNormalized : normalizedCusp K ⟶ projectiveLine K :=
  (cover K).glueMorphisms (chart K) (compat K)

private theorem chart_fromNormalized (b : Bool) :
    chartMap K b ≫ fromNormalized K = chart K b :=
  (cover K).ι_glueMorphisms _ _ b

private theorem chart_roundTrip (b : Bool) :
    chart K b ≫ toNormalized K ≫ fromNormalized K = chart K b := by
  rw [← Category.assoc, chart_toNormalized, chart_fromNormalized]

/-- The proper cusp normalization is the projective line as an actual scheme. -/
def projectiveLineIso : projectiveLine K ≅ normalizedCusp K where
  hom := toNormalized K
  inv := fromNormalized K
  hom_inv_id := by
    apply colimit.hom_ext
    intro i
    simp only [Category.comp_id]
    cases i with
    | some b => exact chart_roundTrip K b
    | none =>
      change colimit.ι (diagram K) none ≫ toNormalized K ≫ fromNormalized K = _
      rw [← chart_overlap K false, Category.assoc, chart_roundTrip]
  inv_hom_id := by
    apply (cover K).hom_ext
    intro b
    change chartMap K b ≫ fromNormalized K ≫ toNormalized K = chartMap K b ≫ 𝟙 _
    rw [← Category.assoc, chart_fromNormalized, chart_toNormalized, Category.comp_id]

end
end ManuscriptAudit.CuspNormalizedProjectiveLine

open Lean Elab Command in
run_cmd do
  let n := ``ManuscriptAudit.CuspNormalizedProjectiveLine.projectiveLineIso
  let ax ← collectAxioms n
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  unless ax.all (fun a ↦ allowed.contains a) do
    throwError m!"{n} depends on unexpected axioms {ax}"
  logInfo m!"{n} uses {ax}"
