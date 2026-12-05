import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCrossZetaFactorization
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCrossPoincareUnfold

/-! The explicit arithmetic zeta remainder converges absolutely to the right of Re(s) = 1/2. -/

namespace ManuscriptAudit.Paper8OddCrossZetaRemainder

open Filter Set MeasureTheory MaassLaplacian Paper8OddCrossScaledRows
open Paper8OddCrossPoincareKernel Paper8OddCrossPoincareRowKernel Paper8OddCrossPoincareUnfold
open Paper8OddCrossZetaFactorization
open scoped Topology

noncomputable section

def crossCorrection (y c u : ℝ) : ℂ :=
  exponentialPhase (-(oddInfinityFrequency : ℂ) / ((c : ℂ) ^ 2 * complexPoint u y))

private def dampingConstant : ℝ := 2 * Real.pi * oddInfinityFrequency

private theorem dampingConstant_pos : 0 < dampingConstant := by
  unfold dampingConstant oddInfinityFrequency
  positivity

private theorem point_norm_ge {y : ℝ} (hy : 0 < y) (u : ℝ) : y ≤ ‖complexPoint u y‖ := by
  have h := Complex.abs_im_le_norm (complexPoint u y)
  rw [complexPoint_im, abs_of_pos hy] at h
  exact h

private def correctionExponent (y c u : ℝ) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I *
    (-(oddInfinityFrequency : ℂ) / ((c : ℂ) ^ 2 * complexPoint u y))

private theorem correctionExponent_norm {y c : ℝ} (hc : 0 < c) (u : ℝ) :
    ‖correctionExponent y c u‖ = dampingConstant / (c ^ 2 * ‖complexPoint u y‖) := by
  have hμ : 0 < oddInfinityFrequency := by norm_num [oddInfinityFrequency]
  unfold correctionExponent dampingConstant
  simp [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_pos hμ, abs_of_pos hc] <;> ring

private theorem correctionExponent_norm_le {y c : ℝ} (hy : 0 < y) (hc : 0 < c) (u : ℝ) :
    ‖correctionExponent y c u‖ ≤ dampingConstant / (c ^ 2 * y) := by
  rw [correctionExponent_norm hc]
  exact div_le_div_of_nonneg_left dampingConstant_pos.le (by positivity)
    (mul_le_mul_of_nonneg_left (point_norm_ge hy u) (sq_nonneg c))

private theorem crossCorrection_continuous {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Continuous (crossCorrection y c) := by
  have hP : Continuous (fun u : ℝ => complexPoint u y) := by unfold complexPoint; fun_prop
  have hN (u : ℝ) : ((c : ℂ) ^ 2 * complexPoint u y) ≠ 0 := by
    have hW : 0 < ‖complexPoint u y‖ := hy.trans_le (point_norm_ge hy u)
    exact mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc.ne')) (norm_pos_iff.mp hW)
  apply Complex.continuous_exp.comp
  exact continuous_const.mul (continuous_const.div (continuous_const.mul hP) hN)

private theorem crossCorrection_ne_zero (y c u : ℝ) : crossCorrection y c u ≠ 0 :=
  Complex.exp_ne_zero _

private theorem crossLeadingKernel_quotient (s : ℂ) {y : ℝ} (hy : 0 < y) (u : ℝ) :
    crossLeadingKernel s y u = crossRealKernel s y 1 u / crossCorrection y 1 u := by
  rw [crossRealKernel_factor s hy zero_lt_one, crossModulusFactor, one_pow, inv_one, Complex.ofReal_one,
    Complex.one_cpow, one_mul]
  have hEq : crossRemainderKernel s y 1 u = crossLeadingKernel s y u * (crossCorrection y 1 u - 1) := rfl
  rw [hEq]
  apply (eq_div_iff (crossCorrection_ne_zero y 1 u)).2
  ring

theorem crossLeadingKernel_continuous (s : ℂ) {y : ℝ} (hy : 0 < y) :
    Continuous (crossLeadingKernel s y) := by
  have hF : crossLeadingKernel s y = (fun u => crossRealKernel s y 1 u / crossCorrection y 1 u) :=
    funext (crossLeadingKernel_quotient s hy)
  rw [hF]
  exact (crossRealKernel_continuous s hy zero_lt_one).div
    (crossCorrection_continuous hy zero_lt_one) (crossCorrection_ne_zero y 1)

private theorem lower_crossCorrection {y : ℝ} (hy : 0 < y) (u : ℝ) :
    Real.exp (-(dampingConstant / y)) ≤ ‖crossCorrection y 1 u‖ := by
  have h := correctionExponent_norm_le hy zero_lt_one u
  simp only [one_pow, one_mul] at h
  change _ ≤ ‖Complex.exp (correctionExponent y 1 u)‖
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((neg_le_neg h).trans
    (abs_le.mp (Complex.abs_re_le_norm (correctionExponent y 1 u))).1)

theorem crossLeadingKernel_integrable (s : ℂ) (hs : (1 / 2 : ℝ) < s.re) {y : ℝ} (hy : 0 < y) :
    Integrable (crossLeadingKernel s y) := by
  refine ((crossRealKernel_integrable s hs hy zero_lt_one).norm.const_mul
    (Real.exp (dampingConstant / y))).mono' (crossLeadingKernel_continuous s hy).aestronglyMeasurable ?_
  refine Eventually.of_forall (fun u => ?_)
  rw [crossLeadingKernel_quotient s hy, norm_div]
  calc
    _ ≤ ‖crossRealKernel s y 1 u‖ / Real.exp (-(dampingConstant / y)) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (Real.exp_pos _) (lower_crossCorrection hy u)
    _ = _ := by rw [Real.exp_neg, div_inv_eq_mul, mul_comm]

def crossRemainderConstant (y : ℝ) : ℝ :=
  (dampingConstant / y) * Real.exp (dampingConstant / y)

theorem crossRemainderConstant_nonneg {y : ℝ} (hy : 0 < y) :
    0 ≤ crossRemainderConstant y := by
  unfold crossRemainderConstant
  exact mul_nonneg (div_nonneg dampingConstant_pos.le hy.le) (Real.exp_pos _).le

theorem crossRemainderKernel_norm_le (s : ℂ) {y c : ℝ} (hy : 0 < y) (hc : 1 ≤ c) (u : ℝ) :
    ‖crossRemainderKernel s y c u‖ ≤ (crossRemainderConstant y / c ^ 2) * ‖crossLeadingKernel s y u‖ := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hE := correctionExponent_norm_le hy hc0 u
  have hc2 : 1 ≤ c ^ 2 := by nlinarith [sq_nonneg (c - 1)]
  have hValue : ‖correctionExponent y c u‖ ≤ dampingConstant / y :=
    hE.trans (div_le_div_of_nonneg_left dampingConstant_pos.le hy (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc2 hy.le))
  have hDiff : ‖crossCorrection y c u - 1‖ ≤
      ‖correctionExponent y c u‖ * Real.exp ‖correctionExponent y c u‖ := by
    change ‖Complex.exp (correctionExponent y c u) - 1‖ ≤ _
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (correctionExponent y c u) 1
  have hBound := hDiff.trans (mul_le_mul hE (Real.exp_le_exp.mpr hValue)
    (Real.exp_pos _).le (div_nonneg dampingConstant_pos.le (by positivity)))
  change ‖crossLeadingKernel s y u * (crossCorrection y c u - 1)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ ‖crossLeadingKernel s y u‖ * ((dampingConstant / (c ^ 2 * y)) *
        Real.exp (dampingConstant / y)) := mul_le_mul_of_nonneg_left hBound (norm_nonneg _)
    _ = _ := by
      unfold crossRemainderConstant
      field_simp [hc0.ne', hy.ne'] <;> ring

theorem crossRemainderKernel_integrable (s : ℂ) (hs : (1 / 2 : ℝ) < s.re) {y c : ℝ}
    (hy : 0 < y) (hc : 1 ≤ c) : Integrable (crossRemainderKernel s y c) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hC : Continuous (crossRemainderKernel s y c) :=
    (crossLeadingKernel_continuous s hy).mul ((crossCorrection_continuous hy hc0).sub continuous_const)
  refine ((crossLeadingKernel_integrable s hs hy).norm.const_mul
    (crossRemainderConstant y / c ^ 2)).mono' hC.aestronglyMeasurable ?_
  exact Eventually.of_forall (crossRemainderKernel_norm_le s hy hc)

theorem norm_integral_crossRemainderKernel_le (s : ℂ) (hs : (1 / 2 : ℝ) < s.re) {y c : ℝ}
    (hy : 0 < y) (hc : 1 ≤ c) :
    ‖∫ u : ℝ, crossRemainderKernel s y c u‖ ≤
      (crossRemainderConstant y / c ^ 2) * ∫ u : ℝ, ‖crossLeadingKernel s y u‖ := by
  have hK := crossRemainderKernel_integrable s hs hy hc
  have hL := (crossLeadingKernel_integrable s hs hy).norm.const_mul (crossRemainderConstant y / c ^ 2)
  calc
    _ ≤ ∫ u : ℝ, ‖crossRemainderKernel s y c u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, (crossRemainderConstant y / c ^ 2) * ‖crossLeadingKernel s y u‖ :=
      integral_mono hK.norm hL (crossRemainderKernel_norm_le s hy hc)
    _ = _ := integral_const_mul _ _

def oddCrossRemainderTerm (s : ℂ) (y : ℝ) (D : ℕ) : ℂ :=
  oddCrossZetaTerm s D * ∫ u : ℝ, crossRemainderKernel s y (2 * ((D + 1 : ℕ) : ℝ)) u

theorem oddCrossRemainderTerm_abs_summable (s : ℂ) (hs : (1 / 2 : ℝ) < s.re) {y : ℝ} (hy : 0 < y) :
    Summable (fun D : ℕ => ‖oddCrossRemainderTerm s y D‖) := by
  let L := ∫ u : ℝ, ‖crossLeadingKernel s y u‖
  let C := (2 : ℝ) ^ (-2 * s.re) * (crossRemainderConstant y / 4) * L
  have hL : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)
  have hR := crossRemainderConstant_nonneg hy
  have hS : Summable (fun D : ℕ => ((D : ℝ) + 1) ^ (-1 - 2 * s.re)) :=
    ((Real.summable_one_div_nat_add_rpow 1 (1 + 2 * s.re)).2 (by linarith)).congr (fun D => by
      rw [abs_of_nonneg (by positivity : 0 ≤ (D : ℝ) + 1), one_div,
        ← Real.rpow_neg (by positivity : 0 ≤ (D : ℝ) + 1)]
      congr 1
      ring)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hS.mul_left C)
  intro D
  let N : ℝ := (D : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  have hc : 1 ≤ 2 * ((D + 1 : ℕ) : ℝ) := by
    push_cast
    have hn : 0 ≤ (D : ℝ) := by positivity
    linarith
  have hB := norm_integral_crossRemainderKernel_le s hs hy hc
  have hTerm := mul_le_mul (norm_oddCrossZetaTerm_le s D) hB (norm_nonneg _)
    (by positivity : 0 ≤ (2 : ℝ) ^ (-2 * s.re) * ((D : ℝ) + 1) ^ (1 - 2 * s.re))
  rw [oddCrossRemainderTerm, norm_mul]
  refine hTerm.trans_eq ?_
  push_cast
  change (2 : ℝ) ^ (-2 * s.re) * N ^ (1 - 2 * s.re) *
    (crossRemainderConstant y / (2 * N) ^ 2 * L) = C * N ^ (-1 - 2 * s.re)
  have hPow : N ^ (-1 - 2 * s.re) = N ^ (1 - 2 * s.re) * (N ^ 2)⁻¹ := by
    rw [show (-1 - 2 * s.re : ℝ) = (1 - 2 * s.re) + (-2) by ring, Real.rpow_add hN,
      Real.rpow_neg hN.le, show N ^ (2 : ℝ) = N ^ (2 : ℕ) from Real.rpow_natCast N 2]
  rw [hPow]
  unfold C
  field_simp [hN.ne'] <;> ring

theorem crossLeadingKernel_norm_le_on_band (s : ℂ) {σ τ y : ℝ} (hy : 0 < y)
    (hσ : σ ≤ s.re) (hτ : s.re ≤ τ) (u : ℝ) :
    ‖crossLeadingKernel s y u‖ ≤
      (max 1 (1 / y)) ^ (τ - σ) * ‖crossLeadingKernel (σ : ℂ) y u‖ := by
  let a : ℝ := y / (u ^ 2 + y ^ 2)
  let B : ℝ := max 1 (1 / y)
  have ha : 0 < a := by unfold a; positivity
  have hB : 1 ≤ B := le_max_left _ _
  have haB : a ≤ B := by
    have hSq : y ^ 2 ≤ u ^ 2 + y ^ 2 := by linarith [sq_nonneg u]
    have hOne : y / y ^ 2 = 1 / y := by field_simp [hy.ne'] <;> ring
    exact ((div_le_div_of_nonneg_left hy.le (sq_pos_of_pos hy) hSq).trans_eq hOne).trans (le_max_right _ _)
  have hP : a ^ s.re ≤ B ^ (τ - σ) * a ^ σ := by
    rw [show s.re = (s.re - σ) + σ by ring, Real.rpow_add ha]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow ha.le haB (sub_nonneg.mpr hσ)).trans
        (Real.rpow_le_rpow_of_exponent_le hB (by linarith))) (Real.rpow_nonneg ha.le _)
  unfold crossLeadingKernel
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha, Complex.ofReal_re]
  calc
    _ ≤ ‖(starRingEnd ℂ) (normalizedNegativeRoot (complexPoint u y))‖ *
        (B ^ (τ - σ) * a ^ σ) * ‖exponentialPhase (-(oddZeroFrequency : ℂ) * (u : ℂ))‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

private theorem norm_oddCrossZetaTerm_le_half (s : ℂ) (hs : (1 / 2 : ℝ) < s.re) (D : ℕ) :
    ‖oddCrossZetaTerm s D‖ ≤ 1 / 2 := by
  have hN : 1 ≤ (D : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) D]
  have h₁ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (show -2 * s.re ≤ (-1 : ℝ) by linarith)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hN (show 1 - 2 * s.re ≤ (0 : ℝ) by linarith)
  have h := (norm_oddCrossZetaTerm_le s D).trans
    (mul_le_mul h₁ h₂ (by positivity) (by positivity))
  simpa only [Real.rpow_zero, mul_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_one, one_div] using h

/-- The genuine zeta remainder has one summable modulus majorant on every closed band in its half-plane. -/
theorem exists_oddCrossRemainder_majorant_on_band {σ τ y : ℝ}
    (hσ : (1 / 2 : ℝ) < σ) (hy : 0 < y) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ (s : ℂ), σ ≤ s.re → s.re ≤ τ →
      ∀ D : ℕ, ‖oddCrossRemainderTerm s y D‖ ≤ M D := by
  let L := ∫ u : ℝ, ‖crossLeadingKernel (σ : ℂ) y u‖
  let B := (max (1 : ℝ) (1 / y)) ^ (τ - σ)
  let C := (crossRemainderConstant y / 8) * (B * L)
  let M : ℕ → ℝ := fun D => C * (((D : ℝ) + 1) ^ 2)⁻¹
  have hSeries : Summable (fun D : ℕ => (((D : ℝ) + 1) ^ 2)⁻¹) :=
    ((Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)).congr fun D => by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (D : ℝ) + 1), one_div,
        show ((D : ℝ) + 1) ^ (2 : ℝ) = ((D : ℝ) + 1) ^ (2 : ℕ) from
          Real.rpow_natCast _ 2]
  refine ⟨M, hSeries.mul_left C, fun s hlo hhi D => ?_⟩
  have hs : (1 / 2 : ℝ) < s.re := hσ.trans_le hlo
  have hs₀ : (1 / 2 : ℝ) < (σ : ℂ).re := by simpa only [Complex.ofReal_re] using hσ
  have hL : (∫ u : ℝ, ‖crossLeadingKernel s y u‖) ≤ B * L := by
    rw [← integral_const_mul]
    exact integral_mono (crossLeadingKernel_integrable s hs hy).norm
      ((crossLeadingKernel_integrable (σ : ℂ) hs₀ hy).norm.const_mul B)
      (crossLeadingKernel_norm_le_on_band s hy hlo hhi)
  let c : ℝ := 2 * ((D + 1 : ℕ) : ℝ)
  have hc : 1 ≤ c := by
    unfold c
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) D]
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hR : 0 ≤ crossRemainderConstant y := crossRemainderConstant_nonneg hy
  have hI : ‖∫ u : ℝ, crossRemainderKernel s y c u‖ ≤
      (crossRemainderConstant y / c ^ 2) * (B * L) :=
    (norm_integral_crossRemainderKernel_le s hs hy hc).trans
      (mul_le_mul_of_nonneg_left hL (div_nonneg hR (sq_nonneg _)))
  rw [oddCrossRemainderTerm, norm_mul]
  calc
    _ ≤ (1 / 2 : ℝ) * ((crossRemainderConstant y / c ^ 2) * (B * L)) :=
      mul_le_mul (norm_oddCrossZetaTerm_le_half s hs D) hI (norm_nonneg _) (by norm_num)
    _ = M D := by
      unfold M C c
      push_cast
      field_simp [show (D : ℝ) + 1 ≠ 0 by positivity] <;> ring

private theorem crossLeadingKernel_norm_add_half (s : ℂ) {y : ℝ} (hy : 0 < y) (u : ℝ) :
    ‖crossLeadingKernel (s + 1 / 2) y u‖ =
      (Real.sqrt y / ‖complexPoint u y‖) * ‖crossLeadingKernel s y u‖ := by
  let a : ℝ := y / (u ^ 2 + y ^ 2)
  have ha : 0 < a := by unfold a; positivity
  have hRe : (complexPoint u y).re = u := by simp [complexPoint, Complex.mul_re]
  have hNorm : ‖complexPoint u y‖ ^ 2 = u ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hRe, complexPoint_im]
    ring
  have hSqrt : Real.sqrt a = Real.sqrt y / ‖complexPoint u y‖ := by
    unfold a
    rw [← hNorm, Real.sqrt_div hy.le, Real.sqrt_sq (norm_nonneg _)]
  have hShift : (s + 1 / 2 : ℂ).re = s.re + 1 / 2 := by norm_num [Complex.add_re]
  unfold crossLeadingKernel
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha, hShift,
    Real.rpow_add ha, ← Real.sqrt_eq_rpow, hSqrt]
  ring

/-- The extra inverse-distance decay of the actual remainder moves the integrable bound by half a power. -/
theorem crossRemainderKernel_norm_le_shifted (s : ℂ) {y c : ℝ} (hy : 0 < y) (hc : 1 ≤ c) (u : ℝ) :
    ‖crossRemainderKernel s y c u‖ ≤
      (dampingConstant * Real.exp (dampingConstant / y) / (c ^ 2 * Real.sqrt y)) *
        ‖crossLeadingKernel (s + 1 / 2) y u‖ := by
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hW : 0 < ‖complexPoint u y‖ := hy.trans_le (point_norm_ge hy u)
  have hS : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have hc₂ : 1 ≤ c ^ 2 := by nlinarith [sq_nonneg (c - 1)]
  have hVal : ‖correctionExponent y c u‖ ≤ dampingConstant / y :=
    (correctionExponent_norm_le hy hc₀ u).trans
      (div_le_div_of_nonneg_left dampingConstant_pos.le hy (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₂ hy.le))
  have hDiff : ‖crossCorrection y c u - 1‖ ≤
      ‖correctionExponent y c u‖ * Real.exp ‖correctionExponent y c u‖ := by
    change ‖Complex.exp (correctionExponent y c u) - 1‖ ≤ _
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (correctionExponent y c u) 1
  have hExp := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hVal)
    (norm_nonneg (correctionExponent y c u))
  change ‖crossLeadingKernel s y u * (crossCorrection y c u - 1)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ ‖crossLeadingKernel s y u‖ *
        (‖correctionExponent y c u‖ * Real.exp (dampingConstant / y)) :=
      mul_le_mul_of_nonneg_left (hDiff.trans hExp) (norm_nonneg _)
    _ = _ := by
      rw [correctionExponent_norm hc₀, crossLeadingKernel_norm_add_half s hy u]
      field_simp [hc₀.ne', hW.ne', hS.ne'] <;> ring

private theorem crossRemainderKernel_integrable_on_positive_half (s : ℂ) (hs : 0 < s.re) {y c : ℝ}
    (hy : 0 < y) (hc : 1 ≤ c) : Integrable (crossRemainderKernel s y c) := by
  have hShift : (1 / 2 : ℝ) < (s + 1 / 2 : ℂ).re := by
    norm_num [Complex.add_re] <;> linarith
  let A := dampingConstant * Real.exp (dampingConstant / y) / (c ^ 2 * Real.sqrt y)
  have hCont : Continuous (crossRemainderKernel s y c) :=
    (crossLeadingKernel_continuous s hy).mul ((crossCorrection_continuous hy (zero_lt_one.trans_le hc)).sub continuous_const)
  refine ((crossLeadingKernel_integrable (s + 1 / 2) hShift hy).norm.const_mul A).mono'
    hCont.aestronglyMeasurable ?_
  exact Eventually.of_forall (crossRemainderKernel_norm_le_shifted s hy hc)

/-- In particular, the arithmetic remainder is uniformly absolutely summable across the line Re(s)=1/2. -/
theorem exists_oddCrossRemainder_majorant_on_positive_band {σ τ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ (s : ℂ), σ ≤ s.re → s.re ≤ τ →
      ∀ D : ℕ, ‖oddCrossRemainderTerm s y D‖ ≤ M D := by
  let L := ∫ u : ℝ, ‖crossLeadingKernel ((σ + 1 / 2 : ℝ) : ℂ) y u‖
  let B := (max (1 : ℝ) (1 / y)) ^ ((τ + 1 / 2) - (σ + 1 / 2))
  let A := dampingConstant * Real.exp (dampingConstant / y) / Real.sqrt y
  let C := (A / 4) * (B * L)
  let M : ℕ → ℝ := fun D => C * ((D : ℝ) + 1) ^ (-1 - 2 * σ)
  have hS : Summable (fun D : ℕ => ((D : ℝ) + 1) ^ (-1 - 2 * σ)) :=
    ((Real.summable_one_div_nat_add_rpow 1 (1 + 2 * σ)).2 (by linarith)).congr (fun D => by
      rw [abs_of_nonneg (by positivity : 0 ≤ (D : ℝ) + 1), one_div,
        ← Real.rpow_neg (by positivity : 0 ≤ (D : ℝ) + 1)]
      congr 1
      ring)
  refine ⟨M, hS.mul_left C, fun s hs₁ hs₂ D => ?_⟩
  have hs : 0 < s.re := hσ.trans_le hs₁
  have hShift (t : ℂ) : (t + 1 / 2 : ℂ).re = t.re + 1 / 2 := by norm_num [Complex.add_re]
  have hs' : (1 / 2 : ℝ) < (s + 1 / 2 : ℂ).re := by rw [hShift]; linarith
  have hs₀ : (1 / 2 : ℝ) < (((σ + 1 / 2 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; linarith
  have hL : (∫ u : ℝ, ‖crossLeadingKernel (s + 1 / 2) y u‖) ≤ B * L := by
    rw [← integral_const_mul]
    apply integral_mono (crossLeadingKernel_integrable (s + 1 / 2) hs' hy).norm
      ((crossLeadingKernel_integrable ((σ + 1 / 2 : ℝ) : ℂ) hs₀ hy).norm.const_mul B)
    intro u
    exact crossLeadingKernel_norm_le_on_band (s + 1 / 2) hy
      (by rw [hShift]; linarith) (by rw [hShift]; linarith) u
  let N : ℝ := (D : ℝ) + 1
  let c : ℝ := 2 * ((D + 1 : ℕ) : ℝ)
  have hN1 : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) D]
  have hN : 0 < N := zero_lt_one.trans_le hN1
  have hcEq : c = 2 * N := by unfold c N; push_cast <;> rfl
  have hc : 1 ≤ c := by rw [hcEq]; linarith
  have hA : 0 ≤ A :=
    div_nonneg (mul_nonneg dampingConstant_pos.le (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  have hF : dampingConstant * Real.exp (dampingConstant / y) / (c ^ 2 * Real.sqrt y) = A / c ^ 2 := by
    unfold A
    rw [div_div, mul_comm (Real.sqrt y)]
  have hI : ‖∫ u : ℝ, crossRemainderKernel s y c u‖ ≤ (A / c ^ 2) * (B * L) := by
    calc
      _ ≤ ∫ u : ℝ, ‖crossRemainderKernel s y c u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, (A / c ^ 2) * ‖crossLeadingKernel (s + 1 / 2) y u‖ := by
        refine integral_mono (crossRemainderKernel_integrable_on_positive_half s hs hy hc).norm
          ((crossLeadingKernel_integrable (s + 1 / 2) hs' hy).norm.const_mul (A / c ^ 2)) ?_
        intro u
        simpa only [hF] using crossRemainderKernel_norm_le_shifted s hy hc u
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hL (div_nonneg hA (sq_nonneg _))
  have hBound : ‖oddCrossZetaTerm s D‖ ≤ N ^ (1 - 2 * σ) := by
    have h₂ : (2 : ℝ) ^ (-2 * s.re) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (show -2 * s.re ≤ 0 by linarith)
    have hNpow : N ^ (1 - 2 * s.re) ≤ N ^ (1 - 2 * σ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h := mul_le_mul h₂ hNpow (Real.rpow_nonneg hN.le _) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [one_mul] using (norm_oddCrossZetaTerm_le s D).trans h
  rw [oddCrossRemainderTerm, norm_mul]
  calc
    _ ≤ N ^ (1 - 2 * σ) * ((A / c ^ 2) * (B * L)) :=
      mul_le_mul hBound hI (norm_nonneg _) (Real.rpow_nonneg hN.le _)
    _ = M D := by
      have hPow : N ^ (-1 - 2 * σ) = N ^ (1 - 2 * σ) * (N ^ 2)⁻¹ := by
        rw [show (-1 - 2 * σ : ℝ) = (1 - 2 * σ) + (-2) by ring, Real.rpow_add hN,
          Real.rpow_neg hN.le, show N ^ (2 : ℝ) = N ^ (2 : ℕ) from Real.rpow_natCast N 2]
      unfold M C
      change _ = (A / 4) * (B * L) * N ^ (-1 - 2 * σ)
      rw [hcEq, hPow]
      field_simp [hN.ne'] <;> ring

/-- The scaled radial residue of the arithmetic remainder vanishes throughout the right half-plane. -/
theorem oddCrossRemainder_radial_scaled_tendsto_zero {c : ℂ} (hc : 0 < c.re) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * (∑' D : ℕ, oddCrossRemainderTerm ((ε : ℂ) + c) y D))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM, hBound⟩ := exists_oddCrossRemainder_majorant_on_positive_band
    (σ := c.re / 2) (τ := c.re + 1) (half_pos hc) hy
  let K := ∑' D : ℕ, M D
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hOne : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hN : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖(ε : ℂ) * (∑' D : ℕ, oddCrossRemainderTerm ((ε : ℂ) + c) y D)‖ ≤ ε * K := by
    filter_upwards [hPos, hOne] with ε hε hε₁
    have hLo : c.re / 2 ≤ ((ε : ℂ) + c).re := by
      rw [Complex.add_re, Complex.ofReal_re]
      linarith
    have hHi : ((ε : ℂ) + c).re ≤ c.re + 1 := by
      rw [Complex.add_re, Complex.ofReal_re]
      linarith
    have hb := hBound ((ε : ℂ) + c) hLo hHi
    have hSum : Summable (fun D : ℕ => ‖oddCrossRemainderTerm ((ε : ℂ) + c) y D‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hM
    have hNorm : ‖∑' D : ℕ, oddCrossRemainderTerm ((ε : ℂ) + c) y D‖ ≤ K :=
      (norm_tsum_le_tsum_norm hSum).trans (tsum_le_tsum hb hSum hM)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left hNorm hε.le
  have hK : Tendsto (fun ε : ℝ => ε * K) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      ((continuous_id.mul continuous_const : Continuous (fun ε : ℝ => ε * K)).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hN hK

end
end ManuscriptAudit.Paper8OddCrossZetaRemainder

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.Paper8OddCrossZetaRemainder.oddCrossRemainderTerm_abs_summable,
      ``ManuscriptAudit.Paper8OddCrossZetaRemainder.crossLeadingKernel_norm_le_on_band,
      ``ManuscriptAudit.Paper8OddCrossZetaRemainder.exists_oddCrossRemainder_majorant_on_band,
      ``ManuscriptAudit.Paper8OddCrossZetaRemainder.crossRemainderKernel_norm_le_shifted,
      ``ManuscriptAudit.Paper8OddCrossZetaRemainder.exists_oddCrossRemainder_majorant_on_positive_band,
      ``ManuscriptAudit.Paper8OddCrossZetaRemainder.oddCrossRemainder_radial_scaled_tendsto_zero] do
    let ax ← collectAxioms name
    let bad := ax.filter fun x => !allowed.contains x
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
