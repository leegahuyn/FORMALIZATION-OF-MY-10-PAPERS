import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCrossPoincareTranslate

/-! Pointwise covariant derivative bounds for the genuine cross-cusp Poincaré summands. -/

namespace ManuscriptAudit.Paper8OddCrossDerivativeBound

open UpperHalfPlane Paper8MaassCovariantGeometry
open Paper8OddCrossPoincareTranslate Paper8OddCrossPoincareConvergence Paper8OddCrossPoincareHeight
open Paper8OddCrossPoincareKernel Paper8OddCrossScaledRows
open scoped MatrixGroups

noncomputable section

private theorem oddCrossHeight_hasDerivAt (s : ℂ) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s * (y : ℂ) ^ (s - 1)) y := by
  by_cases hs : s = 0
  · simpa only [hs, Complex.cpow_zero, zero_mul] using hasDerivAt_const y (1 : ℂ)
  · exact hasDerivAt_ofReal_cpow_const hy.ne' hs

def oddCrossPhaseSlope : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * (oddInfinityFrequency : ℂ)

private theorem oddCrossSeedPhase_hasDerivAt (z : ℂ) :
    HasDerivAt (fun w : ℂ => exponentialPhase ((oddInfinityFrequency : ℂ) * w))
        (oddCrossPhaseSlope * exponentialPhase ((oddInfinityFrequency : ℂ) * z)) z := by
  have hEq : (fun w : ℂ => exponentialPhase ((oddInfinityFrequency : ℂ) * w)) =
      (fun w : ℂ => Complex.exp (oddCrossPhaseSlope * w)) := by
    funext w
    unfold exponentialPhase oddCrossPhaseSlope
    rw [mul_assoc (2 * (Real.pi : ℂ) * Complex.I)]
  have hLin : HasDerivAt (fun w : ℂ => oddCrossPhaseSlope * w) oddCrossPhaseSlope z := by
    simpa only [id_eq, mul_one] using
      HasDerivAt.const_mul oddCrossPhaseSlope (hasDerivAt_id z)
  have h := (Complex.hasDerivAt_exp (oddCrossPhaseSlope * z)).comp z hLin
  rw [hEq]
  simpa only [Function.comp_apply, mul_comm] using h

set_option maxHeartbeats 1000000 in
theorem oddCrossAmbientSeed_covariantValue (s : ℂ) (z : ℍ) (v : ℂ) :
    maassCovariantValue (oddCrossAmbientSeed s) z v =
      (s * (v.im : ℂ) + (z.im : ℂ) * oddCrossPhaseSlope * v +
        (Complex.I / 4) * (v.re : ℂ)) * oddCrossAmbientSeed s z := by
  let W : ℂ := z
  let E : ℂ → ℂ := fun w => exponentialPhase ((oddInfinityFrequency : ℂ) * w)
  let r (w : ℂ) : ℂ := (w.im : ℂ) ^ s
  have hHeight := (oddCrossHeight_hasDerivAt s z.im z.im_pos).hasFDerivAt.comp W
    (Complex.imCLM.hasFDerivAt (x := W))
  have hE := (oddCrossSeedPhase_hasDerivAt W).complexToReal_fderiv
  have h := (hHeight.mul hE).fderiv
  have hD : fderiv ℝ (oddCrossAmbientSeed s) (z : ℂ) v =
      r W * ((oddCrossPhaseSlope * E W) * v) +
        E W * ((v.im : ℂ) * (s * (z.im : ℂ) ^ (s - 1))) := by
    have hv := congrArg (fun D : ℂ →L[ℝ] ℂ => D v) h
    simpa only [oddCrossAmbientSeed, r, E, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul, Complex.imCLM_apply, smul_eq_mul] using hv
  have hShift : (z.im : ℂ) * (z.im : ℂ) ^ (s - 1) = (z.im : ℂ) ^ s := by
    have hz : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
    calc
      _ = (z.im : ℂ) ^ (1 : ℂ) * (z.im : ℂ) ^ (s - 1) := by rw [Complex.cpow_one]
      _ = _ := by rw [← Complex.cpow_add 1 (s - 1) hz, show (1 : ℂ) + (s - 1) = s by ring]
  unfold maassCovariantValue
  rw [hD]
  calc
    _ = (z.im : ℂ) * (r W * (oddCrossPhaseSlope * E W * v)) +
        (s * (v.im : ℂ)) * ((z.im : ℂ) * (z.im : ℂ) ^ (s - 1)) * E W +
        (Complex.I / 4) * (v.re : ℂ) * oddCrossAmbientSeed s z := by ring
    _ = _ := by
      rw [hShift]
      change _ = (s * (v.im : ℂ) + (z.im : ℂ) * oddCrossPhaseSlope * v +
        (Complex.I / 4) * (v.re : ℂ)) * (r W * E W)
      change (z.im : ℂ) * (r W * (oddCrossPhaseSlope * E W * v)) +
        (s * (v.im : ℂ)) * r W * E W + (Complex.I / 4) * (v.re : ℂ) * (r W * E W) = _
      ring

theorem norm_oddCrossAmbientSeed_covariantValue (s : ℂ) (z : ℍ) (v : ℂ) :
    ‖maassCovariantValue (oddCrossAmbientSeed s) z v‖ ≤
      ((‖s‖ + z.im * ‖oddCrossPhaseSlope‖ + 1 / 4) * ‖v‖) * ‖oddCrossAmbientSeed s z‖ := by
  rw [oddCrossAmbientSeed_covariantValue, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hIm : ‖(v.im : ℂ)‖ ≤ ‖v‖ := by simpa only [Complex.norm_real, Real.norm_eq_abs] using Complex.abs_im_le_norm v
  have hRe : ‖(v.re : ℂ)‖ ≤ ‖v‖ := by simpa only [Complex.norm_real, Real.norm_eq_abs] using Complex.abs_re_le_norm v
  have hY : ‖(z.im : ℂ)‖ = z.im := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos z.im_pos]
  have hQuarter : ‖(Complex.I / 4 : ℂ)‖ = (1 / 4 : ℝ) := by
    rw [norm_div, Complex.norm_I, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      Complex.norm_real] <;> norm_num
  calc
    _ ≤ ‖s * (v.im : ℂ) + (z.im : ℂ) * oddCrossPhaseSlope * v‖ +
        ‖(Complex.I / 4) * (v.re : ℂ)‖ := norm_add_le _ _
    _ ≤ (‖s * (v.im : ℂ)‖ + ‖(z.im : ℂ) * oddCrossPhaseSlope * v‖) +
        ‖(Complex.I / 4) * (v.re : ℂ)‖ := add_le_add_right (norm_add_le _ _) _
    _ ≤ ‖s‖ * ‖v‖ + (z.im * ‖oddCrossPhaseSlope‖) * ‖v‖ + (1 / 4 : ℝ) * ‖v‖ := by
      simp only [norm_mul, hY, hQuarter]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hIm (norm_nonneg s)) le_rfl)
        (mul_le_mul_of_nonneg_left hRe (by norm_num))
    _ = _ := by ring

theorem norm_oddCrossAmbientTerm_covariantValue (s : ℂ) (z : ℍ) (i : CrossIndex) (v : ℂ) :
    let w : ℍ := scaledCrossMatrix i.2.1 • translatePoint i.2.2 z
    ‖maassCovariantValue (oddCrossAmbientTerm s i) z v‖ ≤
      ((‖s‖ + w.im * ‖oddCrossPhaseSlope‖ + 1 / 4) * ‖v‖) * ‖oddCrossSeed s z i‖ := by
  dsimp only
  rw [oddCrossAmbientTerm_covariantValue]
  let w : ℍ := scaledCrossMatrix i.2.1 • translatePoint i.2.2 z
  let q : ℍ := realDiagonalWidthFour • z
  let g : SL(2, ℤ) := crossRowElement i
  have h := norm_oddCrossAmbientSeed_covariantValue s w
    (moebiusFrameRotation g (ModularGroup.S • q) * (moebiusFrameRotation ModularGroup.S q * v))
  change ‖actualCrossPhase z i * maassCovariantValue (oddCrossAmbientSeed s) w
      (moebiusFrameRotation g (ModularGroup.S • q) * (moebiusFrameRotation ModularGroup.S q * v))‖ ≤ _
  change ‖maassCovariantValue (oddCrossAmbientSeed s) w _‖ ≤
    ((‖s‖ + w.im * ‖oddCrossPhaseSlope‖ + 1 / 4) * ‖_‖) * ‖oddCrossSeed s z i‖ at h
  simpa only [norm_mul, actualCrossPhase_norm, norm_moebiusFrameRotation, one_mul] using h

end
end ManuscriptAudit.Paper8OddCrossDerivativeBound

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.Paper8OddCrossDerivativeBound.oddCrossAmbientSeed_covariantValue,
      ``ManuscriptAudit.Paper8OddCrossDerivativeBound.norm_oddCrossAmbientSeed_covariantValue,
      ``ManuscriptAudit.Paper8OddCrossDerivativeBound.norm_oddCrossAmbientTerm_covariantValue] do
    let ax ← collectAxioms name
    let bad := ax.filter fun x => !allowed.contains x
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
