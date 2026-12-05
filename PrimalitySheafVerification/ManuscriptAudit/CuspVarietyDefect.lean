import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.VarietyScissorGroup
import PrimalitySheafVerification.ManuscriptAudit.AffineCuspSmoothPuncture

/-! Paper 2, physical p. 40: in the actual cut-and-paste group of varieties,
the affine cusp minus its smooth open is its rational origin. -/

namespace ManuscriptAudit.CuspVarietyDefect

open AlgebraicGeometry CategoryTheory
open AffineCuspSmoothLocus (cusp cuspToBase punctured puncturedToCusp)
open CuspPunctured (CuspSubalgebra cuspSquare)
open SmallEtaleGeometricBaseChange (cuspOrigin cuspOrigin_closedImmersion cuspPuncturedOpen)
open VarietyScissorGroup (Variety classOf)

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable (K : Type) [Field K]

/-- The actual affine cusp defines a reduced finite-type variety. -/
def cuspVar : Variety K := by
  refine ⟨Over.mk (cuspToBase K), ?_, ?_, ?_, ?_⟩
  · change LocallyOfFiniteType (cuspToBase K)
    infer_instance
  · exact inferInstanceAs (QuasiCompact (Spec.map
      (CommRingCat.ofHom (algebraMap K (CuspSubalgebra K)))))
  · exact inferInstanceAs (IsSeparated (Spec.map
      (CommRingCat.ofHom (algebraMap K (CuspSubalgebra K)))))
  · exact inferInstanceAs (AlgebraicGeometry.IsReduced (cusp K))

/-- The closed rational origin is one base point. -/
def pointVar : Variety K := by
  let X := Spec (CommRingCat.of K)
  refine ⟨Over.mk (𝟙 X), ?_, ?_, ?_, ?_⟩
  · change LocallyOfFiniteType (𝟙 X)
    infer_instance
  · change QuasiCompact (𝟙 X)
    infer_instance
  · change IsSeparated (𝟙 X)
    infer_instance
  · exact inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of K)))

/-- The actual puncture is the localization of the cusp at its square coordinate. -/
def puncturedVar : Variety K := by
  let f := puncturedToCusp K
  let g := cuspToBase K
  have hF : QuasiCompact f := inferInstanceAs (QuasiCompact (Spec.map
    (CommRingCat.ofHom (algebraMap (CuspSubalgebra K) (Localization.Away (cuspSquare K))))))
  have hG : QuasiCompact g := inferInstanceAs (QuasiCompact (Spec.map
    (CommRingCat.ofHom (algebraMap K (CuspSubalgebra K)))))
  letI : QuasiCompact f := hF
  letI : QuasiCompact g := hG
  letI : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion (puncturedToCusp K))
  letI : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (cuspToBase K))
  letI : IsSeparated g := inferInstanceAs (IsSeparated (Spec.map
    (CommRingCat.ofHom (algebraMap K (CuspSubalgebra K)))))
  refine ⟨Over.mk (f ≫ g), ?_, ?_, ?_, ?_⟩
  · change LocallyOfFiniteType (f ≫ g)
    infer_instance
  · change QuasiCompact (f ≫ g)
    infer_instance
  · change IsSeparated (f ≫ g)
    infer_instance
  · exact inferInstanceAs (AlgebraicGeometry.IsReduced (punctured K))

private theorem origin_over : cuspOrigin K ≫ cuspToBase K = 𝟙 _ := by
  unfold cuspToBase
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (Polynomial.constantCoeff : Polynomial K →+* K) (Polynomial.C a) = a
  simp

private def originArrow : (pointVar K).val ⟶ (cuspVar K).val :=
  Over.homMk (cuspOrigin K) (origin_over K)

private def punctureArrow : (puncturedVar K).val ⟶ (cuspVar K).val :=
  Over.homMk (puncturedToCusp K) rfl

private theorem ranges_complement :
    Set.range (puncturedToCusp K) = (Set.range (cuspOrigin K))ᶜ := by
  let U : (cusp K).Opens := PrimeSpectrum.basicOpen (cuspSquare K)
  have hRange : Set.range (puncturedToCusp K) = (U : Set (cusp K)) := by
    change Set.range (PrimeSpectrum.comap
      (algebraMap (CuspSubalgebra K) (Localization.Away (cuspSquare K)))) =
        ↑(PrimeSpectrum.basicOpen (cuspSquare K))
    exact PrimeSpectrum.localization_away_comap_range (Localization.Away (cuspSquare K)) (cuspSquare K)
  have hSmooth : (cuspToBase K).smoothLocus = U :=
    AffineCuspSmoothLocus.smoothLocus_eq_basicOpen K
  rw [hRange, ← hSmooth, AffineCuspSmoothPuncture.smoothLocus_eq_puncture]
  rfl

/-- The literal geometric defect class equals the class of the rational point. -/
theorem affine_cusp_scissor_defect :
    classOf K (cuspVar K) - classOf K (puncturedVar K) = classOf K (pointVar K) :=
  VarietyScissorGroup.class_sub_open_eq_closed K (originArrow K) (punctureArrow K)
    (cuspOrigin_closedImmersion K) (inferInstanceAs (IsOpenImmersion (puncturedToCusp K)))
    (ranges_complement K)

end
end ManuscriptAudit.CuspVarietyDefect

open Lean Elab Command in
run_cmd do
  let name := ``ManuscriptAudit.CuspVarietyDefect.affine_cusp_scissor_defect
  let ax ← collectAxioms name
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  unless ax.all (fun a ↦ allowed.contains a) do
    throwError m!"{name} depends on unexpected axioms {ax}"
  logInfo m!"{name} uses {ax}"
