import Lean.Util.CollectAxioms
import Mathlib.AlgebraicGeometry.Noetherian
import PrimalitySheafVerification.ManuscriptAudit.AffineCuspSmoothPuncture
import PrimalitySheafVerification.ManuscriptAudit.CuspProperEtaleLocalization
import PrimalitySheafVerification.ManuscriptAudit.CuspRelativePowerOpenRanges

/-! The smooth locus of the proper cusp is exactly the complement in its
native étale localization triangle, including the smooth point at infinity. -/

namespace ManuscriptAudit.CuspProperSmoothLocus

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open CuspProperCompactification (affineOpen affineOpen_toBase cuspInPlane projectiveCusp
  projectiveCuspToBase standardPlaneGrading)
open CuspProperEtaleLocalization (complement origin)
open CuspProperYChart (affine_chart_cover lineOpen lineOpen_inPlane)
open CuspRelativePowerOpenRanges (affine_preimage_line_square)
open CuspYChartAlgebra (evalYChart evalYChart_mk evalYPolynomial grading lineInPlane
  X_mem_one yChartι)
open SmallEtaleGeometricBaseChange (cuspOrigin cuspPuncturedOpen)
open CuspPunctured (cuspSquare)

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

private theorem constant_mem_zero (a : K) :
    (MvPolynomial.C a : MvPolynomial (Fin 3) K) ∈ grading K 0 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C (Fin 3) a)

private def constants : K →+* grading K 0 where
  toFun a := ⟨MvPolynomial.C a, constant_mem_zero K a⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' a b := Subtype.ext (map_add MvPolynomial.C a b)

private theorem evaluation_constants (a : K) :
    evalYChart K (fromZeroRingHom (grading K) _ (constants K a)) =
      algebraMap K (Polynomial K) a := by
  change evalYChart K (Away.mk (grading K) (X_mem_one K 1) 0 (MvPolynomial.C a)
    (by simpa only [zero_nsmul] using constant_mem_zero K a)) = _
  rw [evalYChart_mk]
  simpa only [MvPolynomial.algebraMap_eq] using (evalYPolynomial K).commutes a

/-- The actual chart at infinity lies over the usual affine-line structure morphism. -/
theorem lineOpen_toBase :
    lineOpen K ≫ projectiveCuspToBase K =
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
  unfold projectiveCuspToBase
  rw [← Category.assoc, lineOpen_inPlane]
  change lineInPlane K ≫
      (Proj.toSpecZero (grading K) ≫ Spec.map (CommRingCat.ofHom (constants K))) = _
  unfold lineInPlane
  simp only [Category.assoc, yChartι, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact evaluation_constants K

local instance cuspLocallyOfFinitePresentation : LocallyOfFinitePresentation (projectiveCuspToBase K) := by
  letI : IsProper (projectiveCuspToBase K) := CuspProperCompactification.projectiveCusp_isProper K
  infer_instance

private theorem smoothLocus_congr {U V : Scheme.{u}} {f g : U ⟶ V}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (h : f = g) :
    f.smoothLocus = g.smoothLocus := by
  subst g
  rfl

private theorem smooth_preimage_line :
    (lineOpen K) ⁻¹ᵁ (projectiveCuspToBase K).smoothLocus = ⊤ := by
  rw [(lineOpen K).preimage_smoothLocus_eq (projectiveCuspToBase K)]
  haveI : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr (show Algebra.Smooth K (Polynomial K) from {}))
  exact (smoothLocus_congr (lineOpen_toBase K)).trans (Scheme.Hom.smoothLocus_eq_top _)

private theorem smooth_preimage_affine :
    (affineOpen K) ⁻¹ᵁ (projectiveCuspToBase K).smoothLocus = cuspPuncturedOpen K := by
  rw [(affineOpen K).preimage_smoothLocus_eq (projectiveCuspToBase K)]
  have h : affineOpen K ≫ projectiveCuspToBase K = AffineCuspSmoothLocus.cuspToBase K :=
    affineOpen_toBase K
  letI : LocallyOfFinitePresentation (AffineCuspSmoothLocus.cuspToBase K) :=
    h ▸ (inferInstance : LocallyOfFinitePresentation (affineOpen K ≫ projectiveCuspToBase K))
  exact (smoothLocus_congr h).trans (AffineCuspSmoothPuncture.smoothLocus_eq_puncture K)

private theorem origin_not_in_line (a : Spec (CommRingCat.of K)) :
    (affineOpen K) (cuspOrigin K a) ∉ Set.range (lineOpen K) := by
  intro ha
  have h : cuspOrigin K a ∈ ((affineOpen K) ⁻¹ᵁ (lineOpen K).opensRange) := ha
  rw [affine_preimage_line_square] at h
  change cuspSquare K ∉ (cuspOrigin K a).asIdeal at h
  apply h
  change CuspDelta.cuspOriginResidue K (cuspSquare K) ∈ a.asIdeal
  have hZero : CuspDelta.cuspOriginResidue K (cuspSquare K) = 0 := by
    change Polynomial.constantCoeff ((Polynomial.X : Polynomial K) ^ 2) = 0
    simp
  rw [hZero]
  exact Ideal.zero_mem _

variable [IsSepClosed K]

/-- The native proper localization triangle removes exactly the singular locus. -/
theorem smoothLocus_eq_complement :
    (projectiveCuspToBase K).smoothLocus = complement K := by
  ext x
  have hCover : x ∈ (affineOpen K).opensRange ⊔ (lineOpen K).opensRange := by
    rw [affine_chart_cover]
    trivial
  change x ∈ Set.range (affineOpen K) ∨ x ∈ Set.range (lineOpen K) at hCover
  rcases hCover with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · change a ∈ (affineOpen K) ⁻¹ᵁ (projectiveCuspToBase K).smoothLocus ↔
      (affineOpen K) a ∉ Set.range (origin K)
    rw [smooth_preimage_affine]
    change a ∉ Set.range (cuspOrigin K) ↔ (affineOpen K) a ∉ Set.range (origin K)
    constructor
    · intro ha h
      obtain ⟨z, hz⟩ := h
      apply ha
      exact ⟨z, (affineOpen K).isOpenEmbedding.injective hz⟩
    · intro ha h
      obtain ⟨z, hz⟩ := h
      exact ha ⟨z, congrArg (affineOpen K) hz⟩
  · change b ∈ (lineOpen K) ⁻¹ᵁ (projectiveCuspToBase K).smoothLocus ↔
      (lineOpen K) b ∉ Set.range (origin K)
    rw [smooth_preimage_line]
    constructor
    · rintro - ⟨a, ha⟩
      exact origin_not_in_line K a ⟨b, ha.symm⟩
    · intro _
      trivial

end
end ManuscriptAudit.CuspProperSmoothLocus

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ManuscriptAudit.CuspProperSmoothLocus.lineOpen_toBase,
      ``ManuscriptAudit.CuspProperSmoothLocus.smoothLocus_eq_complement] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"
