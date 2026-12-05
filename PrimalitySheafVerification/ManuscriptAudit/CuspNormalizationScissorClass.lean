import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.ArithmeticLineModel
import PrimalitySheafVerification.ManuscriptAudit.CuspChartIntersection
import PrimalitySheafVerification.ManuscriptAudit.CuspVarietyDefect

/-! The affine cusp and its actual normalization have the same class in
the geometric scissor group. Both decompose into a punctured line and a point. -/

namespace ManuscriptAudit.CuspNormalizationScissorClass

open AlgebraicGeometry CategoryTheory
open ArithmeticLineModel (lineMap line_smooth)
open AffineCuspSmoothLocus (cuspToBase punctured puncturedToCusp)
open CuspChartIntersection (laurentToAffineLine)
open CuspPunctured (CuspSubalgebra cuspSquare paper2_cusp_punctured_coordinate_equiv)
open CuspVarietyDefect (cuspVar pointVar puncturedVar affine_cusp_scissor_defect)
open VarietyScissorGroup (Variety classOf)

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable (K : Type) [Field K]

private abbrev B := Localization.Away (cuspSquare K)
private abbrev L := LaurentPolynomial K
private abbrev Line := Spec (CommRingCat.of (Polynomial K))
private abbrev Base := Spec (CommRingCat.of K)

/-- The affine line over the same base field as the cusp. -/
def affineLineVar : Variety K := by
  letI : Smooth (lineMap K) := line_smooth K
  let f := Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))
  refine ⟨Over.mk (lineMap K), ?_, ?_, ?_, ?_⟩
  · change LocallyOfFiniteType (lineMap K)
    infer_instance
  · exact inferInstanceAs (QuasiCompact f)
  · exact inferInstanceAs (IsSeparated f)
  · exact inferInstanceAs (AlgebraicGeometry.IsReduced (Line K))

private def origin : Base K ⟶ Line K :=
  Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff : Polynomial K →+* K))

private theorem coeff_surjective :
    Function.Surjective (Polynomial.constantCoeff : Polynomial K →+* K) := by
  intro a
  exact ⟨Polynomial.C a, by simp⟩

private theorem origin_closed : IsClosedImmersion (origin K) :=
  IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Polynomial.constantCoeff : Polynomial K →+* K)) (coeff_surjective K)

private theorem origin_over : origin K ≫ lineMap K = 𝟙 (Base K) := by
  have h : CommRingCat.ofHom (algebraMap K (Polynomial K)) ≫
      CommRingCat.ofHom (Polynomial.constantCoeff : Polynomial K →+* K) =
        𝟙 (CommRingCat.of K) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change (Polynomial.constantCoeff : Polynomial K →+* K) (Polynomial.C a) = a
    simp
  rw [origin, lineMap, ← Spec.map_comp, h, Spec.map_id]

private def punctureIso : punctured K ≅ Spec (CommRingCat.of (L K)) :=
  (Scheme.Spec.mapIso
    (paper2_cusp_punctured_coordinate_equiv K).toRingEquiv.toCommRingCatIso.op).symm

private def puncture : punctured K ⟶ Line K :=
  (punctureIso K).hom ≫ laurentToAffineLine K

private theorem puncture_open : IsOpenImmersion (puncture K) := by
  change IsOpenImmersion ((punctureIso K).hom ≫ laurentToAffineLine K)
  infer_instance

private theorem cuspPuncture_over :
    puncturedToCusp K ≫ cuspToBase K =
      Spec.map (CommRingCat.ofHom (algebraMap K (B K))) := by
  unfold puncturedToCusp cuspToBase
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (IsScalarTower.algebraMap_eq K (CuspSubalgebra K) (B K)).symm

private theorem puncture_over :
    puncture K ≫ lineMap K = puncturedToCusp K ≫ cuspToBase K := by
  let e := (paper2_cusp_punctured_coordinate_equiv K).symm
  letI : IsScalarTower K (Polynomial K) (L K) :=
    IsScalarTower.of_algebraMap_eq fun a => (Polynomial.toLaurentAlg.commutes a).symm
  rw [cuspPuncture_over]
  change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (L K)))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) = _
  rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change e (algebraMap (Polynomial K) (L K) (algebraMap K (Polynomial K) a)) =
    algebraMap K (B K) a
  rw [← IsScalarTower.algebraMap_apply K (Polynomial K) (L K)]
  exact e.commutes a

private theorem origin_mem_iff (x : Line K) :
    (Polynomial.X : Polynomial K) ∈ x.asIdeal ↔ x ∈ Set.range (origin K) := by
  let f : Polynomial K →+* K := Polynomial.constantCoeff
  constructor
  · intro hx
    have hSpan : RingHom.ker f = Ideal.span {(Polynomial.X : Polynomial K)} := by
      ext g
      rw [RingHom.mem_ker, Ideal.mem_span_singleton, ← pow_one (Polynomial.X : Polynomial K),
        Polynomial.X_pow_dvd_iff]
      change g.coeff 0 = 0 ↔ ∀ n < 1, g.coeff n = 0
      refine ⟨?_, fun h ↦ h 0 (by decide)⟩
      intro h n hn
      have hn0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
      simpa only [hn0] using h
    have hle : RingHom.ker f ≤ x.asIdeal := by
      rw [hSpan]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    have hm := RingHom.ker_isMaximal_of_surjective f (coeff_surjective K)
    have he := hm.eq_of_le x.isPrime.ne_top hle
    refine ⟨IsLocalRing.closedPoint K, ?_⟩
    apply PrimeSpectrum.ext
    change Ideal.comap f (IsLocalRing.maximalIdeal K) = x.asIdeal
    rw [IsLocalRing.maximalIdeal_eq_bot]
    exact he
  · rintro ⟨z, rfl⟩
    change f Polynomial.X ∈ z.asIdeal
    have h : f Polynomial.X = 0 := by simp [f]
    rw [h]
    exact Ideal.zero_mem _

private theorem puncture_range :
    Set.range (puncture K) = (Set.range (origin K))ᶜ := by
  have h : Set.range (puncture K) = Set.range (laurentToAffineLine K) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨(punctureIso K).hom a, (Scheme.Hom.comp_apply _ _ _).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(punctureIso K).inv a, by
        rw [puncture, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]⟩
  rw [h]
  let U : (Line K).Opens := PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K)
  have hLaurent : Set.range (laurentToAffineLine K) = (U : Set (Line K)) := by
    change Set.range (PrimeSpectrum.comap (algebraMap (Polynomial K) (L K))) =
      ↑(PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K))
    exact PrimeSpectrum.localization_away_comap_range (L K) Polynomial.X
  rw [hLaurent]
  ext x
  change x ∈ PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) ↔
    x ∈ (Set.range (origin K))ᶜ
  rw [PrimeSpectrum.mem_basicOpen, Set.mem_compl_iff]
  exact not_congr (origin_mem_iff K x)

private def originArrow : (pointVar K).val ⟶ (affineLineVar K).val :=
  Over.homMk (origin K) (origin_over K)

private def punctureArrow : (puncturedVar K).val ⟶ (affineLineVar K).val :=
  Over.homMk (puncture K) (puncture_over K)

theorem affineLine_scissor_defect :
    classOf K (affineLineVar K) - classOf K (puncturedVar K) = classOf K (pointVar K) :=
  VarietyScissorGroup.class_sub_open_eq_closed K (originArrow K) (punctureArrow K)
    (origin_closed K) (puncture_open K) (puncture_range K)

/-- The actual affine cusp is cut-and-paste equivalent to its affine-line normalization. -/
theorem affineCusp_class_eq_affineLine :
    classOf K (cuspVar K) = classOf K (affineLineVar K) := by
  calc
    classOf K (cuspVar K) = classOf K (pointVar K) + classOf K (puncturedVar K) :=
      sub_eq_iff_eq_add.mp (affine_cusp_scissor_defect K)
    _ = classOf K (affineLineVar K) :=
      (sub_eq_iff_eq_add.mp (affineLine_scissor_defect K)).symm

end
end ManuscriptAudit.CuspNormalizationScissorClass

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ManuscriptAudit.CuspNormalizationScissorClass.affineLine_scissor_defect,
      ``ManuscriptAudit.CuspNormalizationScissorClass.affineCusp_class_eq_affineLine] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"
