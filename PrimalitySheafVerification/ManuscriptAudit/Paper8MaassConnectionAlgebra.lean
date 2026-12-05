import Lean.Util.CollectAxioms
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-! Exact cancellation of the hyperbolic connection correction and invariance under frame rotation. -/

namespace ManuscriptAudit.Paper8MaassConnectionAlgebra

noncomputable section

theorem hyperbolic_connection_correction_cancel {d v : ℂ} {c y : ℝ}
    (hd : d ≠ 0) (hy : y ≠ 0) (hIm : d.im = c * y) :
    (((c : ℂ) * v / d).im) / 2 + v.re / (4 * y) -
      ((((starRingEnd ℂ) d / d) * v).re) / (4 * y) = 0 := by
  have hD : d - (starRingEnd ℂ) d = 2 * Complex.I * ((c * y : ℝ) : ℂ) := by
    apply Complex.ext
    · norm_num [Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.mul_im]
    · norm_num [Complex.sub_im, Complex.conj_im, Complex.mul_re, Complex.mul_im, hIm] <;> ring
  have hEq : v - ((starRingEnd ℂ) d / d) * v =
      (2 * Complex.I * ((c * y : ℝ) : ℂ)) * (v / d) := by
    field_simp [hd]
    linear_combination v * hD
  have hRe := congrArg Complex.re hEq
  have hR : ((2 * Complex.I * ((c * y : ℝ) : ℂ)) * (v / d)).re =
      -(2 * c * y * (v / d).im) := by
    have hRe₀ : (2 * Complex.I * ((c * y : ℝ) : ℂ)).re = 0 := by
      norm_num [Complex.mul_re, Complex.mul_im]
    have hIm₀ : (2 * Complex.I * ((c * y : ℝ) : ℂ)).im = 2 * c * y := by
      norm_num [Complex.mul_re, Complex.mul_im] <;> ring
    rw [Complex.mul_re, hRe₀, hIm₀, zero_mul, zero_sub]
  change v.re - (((starRingEnd ℂ) d / d) * v).re = _ at hRe
  rw [hR] at hRe
  have hC : (((c : ℂ) * v / d).im) = c * (v / d).im := by
    rw [mul_div_assoc]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [hC]
  calc
    _ = (2 * c * y * (v / d).im + (v.re - (((starRingEnd ℂ) d / d) * v).re)) / (4 * y) := by
      field_simp [hy] <;> ring
    _ = 0 := by rw [hRe]; ring

private theorem complex_norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem realLinear_complex_components (A : ℂ →L[ℝ] ℂ) (z : ℂ) :
    A z = (z.re : ℂ) * A 1 + (z.im : ℂ) * A Complex.I := by
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simpa only [Complex.real_smul, mul_one] using Complex.re_add_im z
  calc
    A z = A (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg A hz.symm
    _ = _ := by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

theorem realLinear_complex_unitRotation_energy (A : ℂ →L[ℝ] ℂ) {r : ℂ} (hr : ‖r‖ = 1) :
    ‖A r‖ ^ 2 + ‖A (Complex.I * r)‖ ^ 2 = ‖A 1‖ ^ 2 + ‖A Complex.I‖ ^ 2 := by
  have hUnit : r.re ^ 2 + r.im ^ 2 = 1 := by rw [← complex_norm_sq, hr, one_pow]
  calc
    _ = (r.re ^ 2 + r.im ^ 2) * (‖A 1‖ ^ 2 + ‖A Complex.I‖ ^ 2) := by
      rw [realLinear_complex_components A r, realLinear_complex_components A (Complex.I * r)]
      simp only [complex_norm_sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    _ = _ := by rw [hUnit, one_mul]

/-- The sesquilinear cross term is independent of a unit rotation of the real tangent frame. -/
theorem realLinear_complex_unitRotation_pairing (A B : ℂ →L[ℝ] ℂ) {r : ℂ} (hr : ‖r‖ = 1) :
    (starRingEnd ℂ) (A r) * B r + (starRingEnd ℂ) (A (Complex.I * r)) * B (Complex.I * r) =
      (starRingEnd ℂ) (A 1) * B 1 + (starRingEnd ℂ) (A Complex.I) * B Complex.I := by
  have hUnit : r.re ^ 2 + r.im ^ 2 = 1 := by rw [← complex_norm_sq, hr, one_pow]
  calc
    _ = ((r.re ^ 2 + r.im ^ 2 : ℝ) : ℂ) *
        ((starRingEnd ℂ) (A 1) * B 1 + (starRingEnd ℂ) (A Complex.I) * B Complex.I) := by
      rw [realLinear_complex_components A r, realLinear_complex_components A (Complex.I * r),
        realLinear_complex_components B r, realLinear_complex_components B (Complex.I * r)]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, mul_one,
        zero_sub, sub_zero, zero_add, add_zero, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.ofReal_add,
        Complex.ofReal_pow, Complex.ofReal_neg]
      ring
    _ = _ := by rw [hUnit, Complex.ofReal_one, one_mul]

end
end ManuscriptAudit.Paper8MaassConnectionAlgebra

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.Paper8MaassConnectionAlgebra.hyperbolic_connection_correction_cancel,
      ``ManuscriptAudit.Paper8MaassConnectionAlgebra.realLinear_complex_unitRotation_energy,
      ``ManuscriptAudit.Paper8MaassConnectionAlgebra.realLinear_complex_unitRotation_pairing] do
    let ax ← collectAxioms name
    let bad := ax.filter fun x => !allowed.contains x
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
