import Lean.Util.CollectAxioms
import Mathlib.Analysis.Calculus.ContDiff.Comp
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddMaassFluxTransport
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddMaassCovariantGradient
import PrimalitySheafVerification.ManuscriptAudit.Paper8CompactCurrentGreen

/-! The projected covariant flux has zero global curl integral on the actual level-four domain. -/

namespace ManuscriptAudit.Paper8OddMaassFluxGreen

open Set UpperHalfPlane MeasureTheory ModularForm
open Paper8OddMaassHilbertCore Paper8OddMaassCovariantGradient Paper8OddMaassFluxTransport
open Paper8ModularHeightCutoff Paper8CompactCurrentGreen Paper8MaassTraceCurl
open Paper8MaassCovariantGeometry Paper8ActualEtaSquaredModularity Paper8OddGlobalCutoffEnergy
open scoped ContDiff MatrixGroups ModularForm

noncomputable section

def ambientCovariantFlux (F G : ℂ → ℂ) (v w : ℂ) : ℂ :=
  ((starRingEnd ℂ) (G w) / (w.im : ℂ)) *
    ((w.im : ℂ) * fderiv ℝ F w v + (Complex.I / 4) * (v.re : ℂ) * F w)

def ambientProjectedFlux (P : ℂ →L[ℝ] ℝ) (F G : ℂ → ℂ) (w : ℂ) : ℂ :=
  (P (ambientCovariantFlux F G Complex.I w) : ℂ) +
    Complex.I * (P (ambientCovariantFlux F G 1 w) : ℂ)

theorem ambientCovariantFlux_coe (F G : ℂ → ℂ) (v : ℂ) (z : ℍ) :
    ambientCovariantFlux F G v z = sesquilinearCovariantFlux F G z v := by
  rw [sesquilinearCovariantFlux_apply, maassCovariantValue, ambientCovariantFlux, UpperHalfPlane.coe_im]

theorem ambientProjectedFlux_coe (P : ℂ →L[ℝ] ℝ) (F G : ℂ → ℂ) (z : ℍ) :
    ambientProjectedFlux P F G z = realProjectedFluxForm P F G z := by
  unfold ambientProjectedFlux realProjectedFluxForm
  rw [ambientCovariantFlux_coe, ambientCovariantFlux_coe]

private theorem core_directional_contDiffOn (f : OddSmoothCompactCore) (v : ℂ) :
    ContDiffOn ℝ 1 (fun w : ℂ => fderiv ℝ (f : ℂ → ℂ) w v) {w : ℂ | 0 < w.im} := by
  let S : Set ℂ := {w : ℂ | 0 < w.im}
  let L (w : ℂ) := (w, v)
  have hS : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hL : ContDiff ℝ 1 L := contDiff_id.prodMk contDiff_const
  have hMap : MapsTo L S (S ×ˢ (univ : Set ℂ)) := fun _ hw => ⟨hw, mem_univ _⟩
  have hF : ContDiffOn ℝ 2 (f : ℂ → ℂ) S := f.2.2.1.of_le (by norm_num)
  have h := (hF.contDiffOn_fderivWithin_apply (m := 1) hS.uniqueDiffOn (by norm_num)).comp
    hL.contDiffOn hMap
  refine h.congr fun w hw => ?_
  change fderiv ℝ (f : ℂ → ℂ) w v = fderivWithin ℝ (f : ℂ → ℂ) S w v
  rw [fderivWithin_of_isOpen hS hw]

theorem ambientCovariantFlux_contDiffOn (f g : OddSmoothCompactCore) (v : ℂ) :
    ContDiffOn ℝ 1 (ambientCovariantFlux (f : ℂ → ℂ) (g : ℂ → ℂ) v) {w : ℂ | 0 < w.im} := by
  let S : Set ℂ := {w : ℂ | 0 < w.im}
  have hF : ContDiffOn ℝ 1 (f : ℂ → ℂ) S := f.2.2.1.of_le (by norm_num)
  have hG : ContDiffOn ℝ 1 (g : ℂ → ℂ) S := g.2.2.1.of_le (by norm_num)
  have hIm : ContDiffOn ℝ 1 (fun w : ℂ => (w.im : ℂ)) S :=
    (Complex.ofRealCLM.comp Complex.imCLM).contDiff.contDiffOn
  have hConj : ContDiffOn ℝ 1 (fun w : ℂ => (starRingEnd ℂ) ((g : ℂ → ℂ) w)) S :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hG
  have hIm₀ (w : ℂ) (hw : w ∈ S) : (w.im : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (show 0 < w.im from hw).ne'
  exact (hConj.div hIm hIm₀).mul
    ((hIm.mul (core_directional_contDiffOn f v)).add (contDiffOn_const.mul hF))

theorem ambientProjectedFlux_contDiffOn (P : ℂ →L[ℝ] ℝ) (f g : OddSmoothCompactCore) :
    ContDiffOn ℝ 1 (ambientProjectedFlux P (f : ℂ → ℂ) (g : ℂ → ℂ)) {w : ℂ | 0 < w.im} := by
  have h (v : ℂ) : ContDiffOn ℝ 1
      (fun w : ℂ => (P (ambientCovariantFlux (f : ℂ → ℂ) (g : ℂ → ℂ) v w) : ℂ))
      {w : ℂ | 0 < w.im} :=
    (Complex.ofRealCLM.comp P).contDiff.comp_contDiffOn (ambientCovariantFlux_contDiffOn f g v)
  exact (h Complex.I).add (contDiffOn_const.mul (h 1))

private theorem ambientProjectedFlux_slash (P : ℂ →L[ℝ] ℝ) (f g : OddSmoothCompactCore)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    (fun z : ℍ => ambientProjectedFlux P (f : ℂ → ℂ) (g : ℂ → ℂ) z) ∣[(2 : ℤ)] γ =
      fun z : ℍ => ambientProjectedFlux P (f : ℂ → ℂ) (g : ℂ → ℂ) z := by
  funext z
  rw [SL_slash_apply, ← denominator_eq, zpow_neg, zpow_ofNat]
  change ambientProjectedFlux P (f : ℂ → ℂ) (g : ℂ → ℂ) (γ • z : ℍ) *
        ((denominator γ z) ^ 2)⁻¹ = ambientProjectedFlux P (f : ℂ → ℂ) (g : ℂ → ℂ) z
  rw [ambientProjectedFlux_coe, ambientProjectedFlux_coe]
  have h := realProjectedFluxForm_weight_two P f.2.1 g.2.1 (oddCore_differentiableAt f)
    (⟨γ, hγ⟩ : CongruenceSubgroup.Gamma0 4) z
  change realProjectedFluxForm P (f : ℂ → ℂ) (g : ℂ → ℂ) (γ • z) = _ at h
  rw [h]
  field_simp [denominator_ne_zero γ z] <;> ring

theorem integral_ambientProjectedFlux_curl_zero (P : ℂ →L[ℝ] ℝ) (f g : OddSmoothCompactCore) :
    (∫ z in levelFourCells, weightedCurl (ambientProjectedFlux P (f : ℂ → ℂ) (g : ℂ → ℂ)) z) = 0 := by
  obtain ⟨B, hB⟩ := g.2.2.2
  have hSupport (z : ℍ) (hz : max B 0 < maximumHeight z) :
      ambientProjectedFlux P (f : ℂ → ℂ) (g : ℂ → ℂ) z = 0 := by
    have h := hB z ((le_max_left _ _).trans_lt hz)
    simp [ambientProjectedFlux, ambientCovariantFlux, h]
  have hNeg : (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 4 := by
    change ((((-1 : SL(2, ℤ)).1 1 0 : ℤ) : ZMod 4) = 0)
    have h : (-1 : SL(2, ℤ)).1 1 0 = 0 := by
      simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Matrix.one_apply]
    rw [h, Int.cast_zero]
  exact integral_compact_current_zero (CongruenceSubgroup.Gamma0 4) hNeg _ (B := max B 0)
    (le_max_right _ _) (ambientProjectedFlux_contDiffOn P f g) hSupport (ambientProjectedFlux_slash P f g)

end
end ManuscriptAudit.Paper8OddMaassFluxGreen

open Lean Elab Command in
run_cmd do
  let name := ``ManuscriptAudit.Paper8OddMaassFluxGreen.integral_ambientProjectedFlux_curl_zero
  let ax ← collectAxioms name
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := ax.filter fun x => !allowed.contains x
  unless bad.isEmpty do
    throwError m!"{name} depends on unexpected axioms {bad}"
  logInfo m!"{name} uses {ax}"
