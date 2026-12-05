import Lean.Util.CollectAxioms
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.Convex
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCrossDerivativeBound
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCrossPoincareUnfold

/-! Termwise horizontal differentiation of the genuine cross-cusp Poincaré series. -/

namespace ManuscriptAudit.Paper8OddCrossHorizontalDerivative

open Set Filter UpperHalfPlane MaassLaplacian
open Paper8MaassCovariantGeometry Paper8MaassCovariantPullback
open Paper8OddCrossPoincareConvergence Paper8OddCrossPoincareHeight Paper8OddCrossPoincareTranslate
open Paper8OddCrossPoincareKernel Paper8OddCrossPoincareUnfold Paper8OddCrossScaledRows
open Paper8OddCrossDerivativeBound
open scoped MatrixGroups Topology

noncomputable section

private theorem ambientSeed_differentiableAt (s : ℂ) (z : ℍ) :
    DifferentiableAt ℝ (oddCrossAmbientSeed s) (z : ℂ) := by
  have hHeight : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ) ^ s) z.im := by
    by_cases hs : s = 0
    · simp only [hs, Complex.cpow_zero]
      fun_prop
    · exact (hasDerivAt_ofReal_cpow_const z.im_ne_zero hs).differentiableAt
  have hIm : DifferentiableAt ℝ Complex.im (z : ℂ) := Complex.imCLM.differentiableAt
  have hE : Differentiable ℂ (fun w : ℂ => exponentialPhase ((oddInfinityFrequency : ℂ) * w)) := by
    unfold exponentialPhase
    fun_prop
  exact (hHeight.comp (z : ℂ) hIm).mul (hE.differentiableAt.restrictScalars ℝ)

private theorem ambientTerm_differentiableAt (s : ℂ) (z : ℍ) (i : CrossIndex) :
    DifferentiableAt ℝ (oddCrossAmbientTerm s i) (z : ℂ) := by
  let q : ℍ := realDiagonalWidthFour • z
  let g : SL(2, ℤ) := crossRowElement i
  have hS := oddMaassPullback_differentiableAt g (ModularGroup.S • q)
    (ambientSeed_differentiableAt s (g • (ModularGroup.S • q : ℍ)))
  have hG := oddMaassPullback_differentiableAt ModularGroup.S q hS
  have hL : DifferentiableAt ℝ (fun w : ℂ => (4 : ℂ) * w) (z : ℂ) := by fun_prop
  rw [show (q : ℂ) = (4 : ℂ) * (z : ℂ) from realDiagonalWidthFour_smul_coe z] at hG
  exact (hG.comp (z : ℂ) hL).const_mul _

private theorem crossRow_height_le_unitStrip (z : ℍ) (hz : |z.re| ≤ 1) (i : CrossIndex) :
    (scaledCrossMatrix i.2.1 • translatePoint i.2.2 z).im ≤
      z.im * (2 + 18 / z.im ^ 2) := by
  rcases i with ⟨D, A, n⟩
  have hC : crossHeightConstant z ≤ 2 + 18 / z.im ^ 2 := by
    unfold crossHeightConstant
    have hSquare : 2 * (|z.re| + 2) ^ 2 ≤ 18 := by
      nlinarith [sq_nonneg (|z.re| + 2), mul_nonneg (abs_nonneg z.re) (sub_nonneg.mpr hz)]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hSquare (sq_nonneg _))
  have hD : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le D))
  have hN : (1 : ℝ) ≤ |(n : ℝ)| + 1 := by linarith [abs_nonneg (n : ℝ)]
  have hDen : (1 : ℝ) ≤ (2 * ((D + 1 : ℕ) : ℝ)) ^ 2 * (|(n : ℝ)| + 1) ^ 2 := by
    have hD' : (1 : ℝ) ≤ 2 * ((D + 1 : ℕ) : ℝ) := by linarith
    have hD₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hD' 2
    have hN₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hN 2
    simpa only [one_pow, one_mul] using mul_le_mul hD₂ hN₂
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) ^ 2) (sq_nonneg (2 * ((D + 1 : ℕ) : ℝ)))
  calc
    _ ≤ z.im * crossHeightConstant z /
        ((2 * ((D + 1 : ℕ) : ℝ)) ^ 2 * (|(n : ℝ)| + 1) ^ 2) :=
      scaledCross_translate_height_le (Nat.succ_pos D) A z n
    _ ≤ z.im * crossHeightConstant z :=
      div_le_self (mul_nonneg z.im_pos.le (crossHeightConstant_pos z).le) hDen
    _ ≤ _ := mul_le_mul_of_nonneg_left hC z.im_pos.le

private theorem norm_quarterI : ‖(Complex.I / 4 : ℂ)‖ = (1 / 4 : ℝ) := by
  rw [norm_div, Complex.norm_I, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
    Complex.norm_real] <;> norm_num

private theorem norm_oddCrossAmbientTerm_horizontal (s : ℂ) (z : ℍ) (i : CrossIndex)
    (hz : |z.re| ≤ 1) :
    z.im * ‖fderiv ℝ (oddCrossAmbientTerm s i) (z : ℂ) 1‖ ≤
      (‖s‖ + (z.im * (2 + 18 / z.im ^ 2)) * ‖oddCrossPhaseSlope‖ + 1 / 2) *
        ‖actualCrossPhase z i * oddCrossSeed s z i‖ := by
  let w : ℍ := scaledCrossMatrix i.2.1 • translatePoint i.2.2 z
  let v := fderiv ℝ (oddCrossAmbientTerm s i) (z : ℂ) 1
  let Q := (Complex.I / 4) * oddCrossAmbientTerm s i z
  have hC : (z.im : ℂ) * v = maassCovariantValue (oddCrossAmbientTerm s i) z 1 - Q := by
    unfold maassCovariantValue Q v
    simp only [Complex.one_re, Complex.ofReal_one, mul_one, add_sub_cancel_right]
  have hQ : ‖Q‖ = (1 / 4 : ℝ) * ‖oddCrossSeed s z i‖ := by
    simp only [Q, oddCrossAmbientTerm_coe, norm_mul, norm_quarterI, actualCrossPhase_norm, one_mul]
  have hNorm : ‖maassCovariantValue (oddCrossAmbientTerm s i) z 1‖ ≤
      (‖s‖ + w.im * ‖oddCrossPhaseSlope‖ + 1 / 4) * ‖oddCrossSeed s z i‖ := by
    simpa only [norm_one, mul_one] using norm_oddCrossAmbientTerm_covariantValue s z i 1
  have hW : w.im ≤ z.im * (2 + 18 / z.im ^ 2) := crossRow_height_le_unitStrip z hz i
  have hCoeff :
      ‖s‖ + w.im * ‖oddCrossPhaseSlope‖ + 1 / 4 + 1 / 4 ≤
        ‖s‖ + (z.im * (2 + 18 / z.im ^ 2)) * ‖oddCrossPhaseSlope‖ + 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_right hW (norm_nonneg oddCrossPhaseSlope)]
  calc
    _ = ‖(z.im : ℂ) * v‖ := by
      simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z.im_pos]
    _ ≤ ‖maassCovariantValue (oddCrossAmbientTerm s i) z 1‖ + ‖Q‖ := by
      rw [hC]
      exact norm_sub_le _ _
    _ ≤ (‖s‖ + w.im * ‖oddCrossPhaseSlope‖ + 1 / 4) * ‖oddCrossSeed s z i‖ +
        (1 / 4 : ℝ) * ‖oddCrossSeed s z i‖ := add_le_add hNorm hQ.le
    _ ≤ _ := by
      rw [← add_mul]
      simp only [norm_mul, actualCrossPhase_norm, one_mul]
      exact mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _)

set_option maxHeartbeats 1600000 in
/-- On the interior of a unit strip the horizontal derivative passes through the genuine row sum. -/
theorem hasDerivAt_oddCross_rowSum_horizontal (s : ℂ) (hs : 1 < s.re)
    {x y : ℝ} (hy : 0 < y) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => ∑' i : CrossIndex,
        actualCrossPhase (pointAtHeight t hy) i * oddCrossSeed s (pointAtHeight t hy) i)
      (∑' i : CrossIndex, fderiv ℝ (oddCrossAmbientTerm s i) (complexPoint x y) 1) x := by
  obtain ⟨M, hM, hBound⟩ := exists_summable_crossMajorant_on_unit_strip s hs hy
  let C : ℝ := ‖s‖ + (y * (2 + 18 / y ^ 2)) * ‖oddCrossPhaseSlope‖ + 1 / 2
  let f (i : CrossIndex) (t : ℝ) := oddCrossAmbientTerm s i (complexPoint t y)
  let f' (i : CrossIndex) (t : ℝ) := fderiv ℝ (oddCrossAmbientTerm s i) (complexPoint t y) 1
  have hD (i : CrossIndex) (t : ℝ) (_ : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (f i) (f' i t) t := by
    have hPoint : HasDerivAt (fun u : ℝ => complexPoint u y) (1 : ℂ) t := by
      simpa only [complexPoint, id_eq, Complex.ofReal_one] using
        ((hasDerivAt_id t).ofReal_comp).add_const ((y : ℂ) * Complex.I)
    exact (ambientTerm_differentiableAt s (pointAtHeight t hy) i).hasFDerivAt.comp_hasDerivAt t hPoint
  have hDNorm (i : CrossIndex) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ‖f' i t‖ ≤ (C / y) * M i := by
    let z := pointAtHeight t hy
    have hY : z.im = y := pointAtHeight_im t hy
    have hX : |z.re| ≤ 1 := by
      rw [show z.re = t from pointAtHeight_re t hy, abs_of_pos ht.1]
      exact ht.2.le
    have h := norm_oddCrossAmbientTerm_horizontal s z i hX
    rw [hY] at h
    have hC : 0 ≤ C := by unfold C; positivity
    have hB := h.trans (mul_le_mul_of_nonneg_left (hBound z hY hX i) hC)
    change y * ‖f' i t‖ ≤ C * M i at hB
    rw [div_mul_eq_mul_div₀]
    exact (le_div_iff₀ hy).2 (by rwa [mul_comm ‖f' i t‖ y])
  have hS : Summable (fun i : CrossIndex => f i x) := by
    apply Summable.of_norm
    have h := actualOddCrossSeries_summable s hs (pointAtHeight x hy)
    exact h.congr (fun i => by rw [show f i x = oddCrossAmbientTerm s i
      (pointAtHeight x hy) from rfl, oddCrossAmbientTerm_coe])
  have hT := hasDerivAt_tsum_of_isPreconnected (hM.mul_left (C / y)) isOpen_Ioo
    (convex_Ioo (0 : ℝ) 1).isPreconnected hD hDNorm hx hS hx
  apply hT.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t =>
    tsum_congr fun i => (oddCrossAmbientTerm_coe s (pointAtHeight t hy) i).symm

private theorem oddCrossAmbientTerm_directional_bound (s : ℂ) (z : ℍ) (i : CrossIndex) (v : ℂ) :
    let w : ℍ := scaledCrossMatrix i.2.1 • translatePoint i.2.2 z
    z.im * ‖fderiv ℝ (oddCrossAmbientTerm s i) (z : ℂ) v‖ ≤
      (‖s‖ + w.im * ‖oddCrossPhaseSlope‖ + 1 / 2) * ‖v‖ * ‖oddCrossSeed s z i‖ := by
  dsimp only
  let w : ℍ := scaledCrossMatrix i.2.1 • translatePoint i.2.2 z
  let Q := (Complex.I / 4) * (v.re : ℂ) * oddCrossAmbientTerm s i z
  have hC : (z.im : ℂ) * fderiv ℝ (oddCrossAmbientTerm s i) (z : ℂ) v =
      maassCovariantValue (oddCrossAmbientTerm s i) z v - Q := by
    unfold maassCovariantValue Q
    rw [add_sub_cancel_right]
  have hRe : ‖(v.re : ℂ)‖ ≤ ‖v‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using Complex.abs_re_le_norm v
  have hQ : ‖Q‖ ≤ ((1 / 4 : ℝ) * ‖v‖) * ‖oddCrossSeed s z i‖ := by
    simp only [Q, oddCrossAmbientTerm_coe, norm_mul, norm_quarterI, actualCrossPhase_norm, one_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRe (by norm_num)) (norm_nonneg _)
  calc
    _ = ‖(z.im : ℂ) * fderiv ℝ (oddCrossAmbientTerm s i) (z : ℂ) v‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z.im_pos]
    _ ≤ ‖maassCovariantValue (oddCrossAmbientTerm s i) z v‖ + ‖Q‖ := by
      rw [hC]
      exact norm_sub_le _ _
    _ ≤ ((‖s‖ + w.im * ‖oddCrossPhaseSlope‖ + 1 / 4) * ‖v‖) * ‖oddCrossSeed s z i‖ +
        ((1 / 4 : ℝ) * ‖v‖) * ‖oddCrossSeed s z i‖ :=
      add_le_add (norm_oddCrossAmbientTerm_covariantValue s z i v) hQ
    _ = _ := by ring

set_option maxHeartbeats 2200000 in
/-- The cross-row sum admits the normally convergent spatial derivative in both real directions. -/
theorem hasFDerivAt_oddCrossAmbient_rowSum (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    HasFDerivAt (fun p : ℂ => ∑' i : CrossIndex, oddCrossAmbientTerm s i p)
      (∑' i : CrossIndex, fderiv ℝ (oddCrossAmbientTerm s i) (z : ℂ)) (z : ℂ) := by
  let ρ : ℝ := z.im / 2
  let b : ℝ := z.im + ρ
  let R : ℝ := |z.re| + ρ
  let U := Metric.ball (z : ℂ) ρ
  have hρ : 0 < ρ := half_pos z.im_pos
  have hz : (z : ℂ) ∈ U := Metric.mem_ball_self hρ
  have hBox (p : ℂ) (hp : p ∈ U) : ρ ≤ p.im ∧ p.im ≤ b ∧ |p.re| ≤ R := by
    have hDist : ‖p - (z : ℂ)‖ < ρ := by
      simpa only [dist_eq_norm] using
        (Metric.mem_ball.mp (show p ∈ Metric.ball (z : ℂ) ρ from hp))
    have hIm := abs_lt.mp ((Complex.abs_im_le_norm (p - (z : ℂ))).trans_lt hDist)
    rw [Complex.sub_im, UpperHalfPlane.coe_im] at hIm
    have hRe := (Complex.abs_re_le_norm (p - (z : ℂ))).trans hDist.le
    rw [Complex.sub_re, UpperHalfPlane.coe_re] at hRe
    refine ⟨?_, ?_, ?_⟩
    · dsimp [ρ] at hIm ⊢
      linarith [hIm.1]
    · dsimp [b]
      linarith [hIm.2]
    · have hAbs : |p.re| ≤ |p.re - z.re| + |z.re| := by
        simpa only [sub_add_cancel] using abs_add_le (p.re - z.re) z.re
      exact hAbs.trans (add_le_add hRe le_rfl)
  obtain ⟨M, hM, hRowHeight⟩ := exists_summable_crossHeightMajorant_on_box
    (σ := s.re) (b := b) (R := R) hs hρ
  have hMnn (i : CrossIndex) : 0 ≤ M i := by
    have h := hBox (z : ℂ) hz
    exact (Real.rpow_nonneg (by exact (scaledCrossMatrix i.2.1 •
      translatePoint i.2.2 z : ℍ).im_pos.le) _).trans (hRowHeight z h.1 h.2.1 h.2.2 i)
  let H : ℝ := 1 + ∑' i : CrossIndex, M i
  have hH : 0 ≤ H := add_nonneg zero_le_one (tsum_nonneg hMnn)
  let C : ℝ := (‖s‖ + H * ‖oddCrossPhaseSlope‖ + 1 / 2) / ρ
  have hC : 0 ≤ C := by
    unfold C
    positivity
  have hDiff (i : CrossIndex) (p : ℂ) (hp : p ∈ U) :
      HasFDerivAt (oddCrossAmbientTerm s i) (fderiv ℝ (oddCrossAmbientTerm s i) p) p :=
    (ambientTerm_differentiableAt s ⟨p, hρ.trans_le (hBox p hp).1⟩ i).hasFDerivAt
  have hDNorm (i : CrossIndex) (p : ℂ) (hp : p ∈ U) :
      ‖fderiv ℝ (oddCrossAmbientTerm s i) p‖ ≤ C * M i := by
    let v : ℍ := ⟨p, hρ.trans_le (hBox p hp).1⟩
    let w : ℍ := scaledCrossMatrix i.2.1 • translatePoint i.2.2 v
    have h := hBox p hp
    have hW : w.im ^ s.re ≤ M i := hRowHeight v h.1 h.2.1 h.2.2 i
    have hHeight : w.im ≤ H := by
      have hMle : M i ≤ ∑' i : CrossIndex, M i := hM.le_tsum i (fun j _ => hMnn j)
      by_cases hOne : 1 ≤ w.im
      · have hPow : w.im ≤ w.im ^ s.re := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hOne hs.le
        exact (hPow.trans (hW.trans hMle)).trans (by dsimp [H]; linarith)
      · exact (le_of_not_ge hOne).trans (by dsimp [H]; linarith [tsum_nonneg hMnn])
    have hSeed : ‖oddCrossSeed s v i‖ ≤ M i := (oddCrossSeed_norm_le s v i).trans hW
    have hCoeff :
        ‖s‖ + w.im * ‖oddCrossPhaseSlope‖ + 1 / 2 ≤ ‖s‖ + H * ‖oddCrossPhaseSlope‖ + 1 / 2 := by
      linarith [mul_le_mul_of_nonneg_right hHeight (norm_nonneg oddCrossPhaseSlope)]
    change ‖fderiv ℝ (oddCrossAmbientTerm s i) (v : ℂ)‖ ≤ C * M i
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (hMnn i))
    intro d
    have hRaw := oddCrossAmbientTerm_directional_bound s v i d
    have hTyped : v.im * ‖fderiv ℝ (oddCrossAmbientTerm s i) (v : ℂ) d‖ ≤
        (‖s‖ + w.im * ‖oddCrossPhaseSlope‖ + 1 / 2) * ‖d‖ * ‖oddCrossSeed s v i‖ := hRaw
    have hMain : ρ * ‖fderiv ℝ (oddCrossAmbientTerm s i) (v : ℂ) d‖ ≤
        (‖s‖ + H * ‖oddCrossPhaseSlope‖ + 1 / 2) * ‖d‖ * M i := by
      calc
        _ ≤ v.im * ‖fderiv ℝ (oddCrossAmbientTerm s i) (v : ℂ) d‖ :=
          mul_le_mul_of_nonneg_right h.1 (norm_nonneg _)
        _ ≤ _ := hTyped
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _)) hSeed
          (norm_nonneg _) (by positivity)
    unfold C
    rw [div_mul_eq_mul_div₀, div_mul_eq_mul_div₀]
    apply (le_div_iff₀ hρ).2
    calc
      _ = ρ * ‖fderiv ℝ (oddCrossAmbientTerm s i) (v : ℂ) d‖ := mul_comm _ _
      _ ≤ (‖s‖ + H * ‖oddCrossPhaseSlope‖ + 1 / 2) * ‖d‖ * M i := hMain
      _ = _ := by ring
  have hSum : Summable (fun i : CrossIndex => oddCrossAmbientTerm s i (z : ℂ)) := by
    apply Summable.of_norm
    simpa only [oddCrossAmbientTerm_coe] using actualOddCrossSeries_summable s hs z
  exact hasFDerivAt_tsum_of_isPreconnected (hM.mul_left C) Metric.isOpen_ball
    (convex_ball (z : ℂ) ρ).isPreconnected hDiff hDNorm hz hSum hz

end
end ManuscriptAudit.Paper8OddCrossHorizontalDerivative

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.Paper8OddCrossHorizontalDerivative.hasDerivAt_oddCross_rowSum_horizontal,
      ``ManuscriptAudit.Paper8OddCrossHorizontalDerivative.hasFDerivAt_oddCrossAmbient_rowSum] do
    let ax ← collectAxioms name
    let bad := ax.filter fun x => !allowed.contains x
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
