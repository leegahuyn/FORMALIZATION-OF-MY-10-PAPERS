import Lean.Util.CollectAxioms
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCrossLeadingConvolution

/-! Large-height nonvanishing of the actual leading cross-cusp Gamma convolution. -/

namespace ManuscriptAudit.Paper8OddCrossLeadingNonzero

open Filter MeasureTheory Set
open Paper8OddCrossLeadingConvolution Paper8OddCrossScaledRows Paper8OddCrossZetaFactorization
open scoped Topology

noncomputable section

/-- The weighted positive-ray integral in the literal leading Fourier convolution. -/
def crossLeadingRay (a b : ℂ) (ν R : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (b - 1) * (((ν + t : ℝ)) : ℂ) ^ (a - 1) *
    Complex.exp (-(R : ℂ) * (t : ℂ))

private def scaledLeadingRayIntegrand (a b : ℂ) (ν R t : ℝ) : ℂ :=
  (t : ℂ) ^ (b - 1) * (((ν + t / R : ℝ)) : ℂ) ^ (a - 1) * Complex.exp (-(t : ℂ))

private theorem scale_crossLeadingRay (a b : ℂ) (ν : ℝ) {R : ℝ} (hR : 0 < R) :
    (R : ℂ) ^ b * crossLeadingRay a b ν R =
      ∫ t in Ioi (0 : ℝ), scaledLeadingRayIntegrand a b ν R t := by
  let F := scaledLeadingRayIntegrand a b ν R
  have hPow : (R : ℂ) ^ b = (R : ℂ) * (R : ℂ) ^ (b - 1) := by
    calc
      _ = (R : ℂ) ^ ((1 : ℂ) + (b - 1)) := by rw [show (1 : ℂ) + (b - 1) = b by ring]
      _ = _ := by rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hR.ne'), Complex.cpow_one]
  have hPoint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (R : ℂ) ^ (b - 1) * ((t : ℂ) ^ (b - 1) * (((ν + t : ℝ)) : ℂ) ^ (a - 1) *
        Complex.exp (-(R : ℂ) * (t : ℂ))) = F (R * t) := by
    change 0 < t at ht
    have hDiv : R * t / R = t := by field_simp [hR.ne'] <;> ring
    unfold F scaledLeadingRayIntegrand
    rw [hDiv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hR.le ht.le]
    ring
  have hIntegral : (R : ℂ) ^ (b - 1) * crossLeadingRay a b ν R =
      ∫ t in Ioi (0 : ℝ), F (R * t) := by
    unfold crossLeadingRay
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi hPoint
  have hSubstitute : (∫ t in Ioi (0 : ℝ), F (R * t)) = ((R⁻¹ : ℝ) : ℂ) * ∫ t in Ioi (0 : ℝ), F t := by
    rw [integral_comp_mul_left_Ioi F 0 hR, mul_zero, Complex.real_smul]
  change (R : ℂ) ^ b * crossLeadingRay a b ν R = ∫ t in Ioi (0 : ℝ), F t
  rw [hPow, mul_assoc, hIntegral, hSubstitute, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne',
    Complex.ofReal_one, one_mul]

set_option maxHeartbeats 2400000 in
/-- The large-rate normalization has a nonzero Gamma limit for every positive real part of the second exponent. -/
theorem tendsto_scaled_crossLeadingRay (a b : ℂ) {ν : ℝ} (hν : 0 < ν) (hb : 0 < b.re) :
    Tendsto (fun R : ℝ => (R : ℂ) ^ b * crossLeadingRay a b ν R) atTop
      (𝓝 ((ν : ℂ) ^ (a - 1) * Complex.Gamma b)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let α := (a - 1).re
  let β := (b - 1).re
  let p := max 0 α
  let C : ℝ := max ((ν + 1) ^ p) (ν ^ α)
  let M (t : ℝ) := C * (Real.exp (-t) * t ^ β + Real.exp (-t) * t ^ (β + p))
  let F := scaledLeadingRayIntegrand a b ν
  let G (t : ℝ) := (t : ℂ) ^ (b - 1) * (ν : ℂ) ^ (a - 1) * Complex.exp (-(t : ℂ))
  have hp : 0 ≤ p := le_max_left _ _
  have hC : 0 ≤ C := (Real.rpow_nonneg (by positivity : 0 ≤ ν + 1) _).trans (le_max_left _ _)
  have hβ : 0 < β + 1 := by
    unfold β
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hM : Integrable M μ := by
    have h₁ : Integrable (fun t : ℝ => Real.exp (-t) * t ^ β) μ := by
      simpa only [add_sub_cancel_right] using Real.GammaIntegral_convergent hβ
    have h₂ : Integrable (fun t : ℝ => Real.exp (-t) * t ^ (β + p)) μ := by
      simpa only [add_sub_cancel_right] using
        Real.GammaIntegral_convergent (show 0 < β + p + 1 by linarith)
    exact (h₁.add h₂).const_mul C
  have hPower (R t : ℝ) (hR : 1 ≤ R) (ht : 0 < t) :
      (ν + t / R) ^ α ≤ C * (1 + t ^ p) := by
    have hR₀ : 0 < R := zero_lt_one.trans_le hR
    have hBase : ν ≤ ν + t / R := le_add_of_nonneg_right (div_nonneg ht.le hR₀.le)
    have hTop : ν + t / R ≤ ν + t := add_le_add le_rfl (div_le_self ht.le hR)
    have htP := Real.rpow_nonneg ht.le p
    by_cases hα : 0 ≤ α
    · have hpEq : p = α := max_eq_right hα
      have hReduce := Real.rpow_le_rpow (hν.le.trans hBase) hTop hα
      by_cases ht₁ : t ≤ 1
      · have hSmall : (ν + t) ^ α ≤ (ν + 1) ^ p := by
          rw [hpEq]
          exact Real.rpow_le_rpow (by positivity) (add_le_add le_rfl ht₁) hα
        exact (hReduce.trans (hSmall.trans (le_max_left _ _))).trans (by nlinarith [mul_nonneg hC htP])
      · have ht₁' : 1 ≤ t := le_of_not_ge ht₁
        have hLarge : ν + t ≤ (ν + 1) * t := by
          nlinarith [mul_nonneg hν.le (sub_nonneg.mpr ht₁')]
        have hScale : (ν + t) ^ α ≤ C * t ^ p := by
          refine (Real.rpow_le_rpow (by positivity) hLarge hα).trans ?_
          rw [Real.mul_rpow (by positivity : 0 ≤ ν + 1) ht.le, ← hpEq]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) htP
        exact (hReduce.trans hScale).trans (by nlinarith)
    · exact ((Real.rpow_le_rpow_of_nonpos hν hBase (le_of_not_ge hα)).trans
        (le_max_right _ _)).trans (by nlinarith [mul_nonneg hC htP])
  have hMeas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (F R) μ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR₀ : 0 < R := zero_lt_one.trans_le hR
    have hFirst : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (b - 1)) (Ioi 0) :=
      Complex.continuous_ofReal.continuousOn.cpow_const (fun t ht => Complex.ofReal_mem_slitPlane.2 ht)
    have hSecondBase : Continuous (fun t : ℝ => ((ν + t / R : ℝ) : ℂ)) := by fun_prop
    have hSecond : ContinuousOn (fun t : ℝ => ((ν + t / R : ℝ) : ℂ) ^ (a - 1)) (Ioi 0) :=
      hSecondBase.continuousOn.cpow_const (fun t ht =>
        Complex.ofReal_mem_slitPlane.2 (add_pos_of_pos_of_nonneg hν (div_nonneg (le_of_lt ht) hR₀.le)))
    have hExp : Continuous (fun t : ℝ => Complex.exp (-(t : ℂ))) := by fun_prop
    exact ((hFirst.mul hSecond).mul hExp.continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hBound : ∀ᶠ R : ℝ in atTop, ∀ᵐ t ∂μ, ‖F R t‖ ≤ M t := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := ht
    have hR₀ : 0 < R := zero_lt_one.trans_le hR
    have hBase : 0 < ν + t / R := add_pos_of_pos_of_nonneg hν (div_nonneg ht₀.le hR₀.le)
    unfold F scaledLeadingRayIntegrand
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht₀,
      Complex.norm_cpow_eq_rpow_re_of_pos hBase, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    calc
      _ ≤ t ^ β * (C * (1 + t ^ p)) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hPower R t hR ht₀) (Real.rpow_nonneg ht₀.le _))
          (Real.exp_pos _).le
      _ = M t := by unfold M; rw [Real.rpow_add ht₀]; ring
  have hLim : ∀ᵐ t ∂μ, Tendsto (fun R : ℝ => F R t) atTop (𝓝 (G t)) := by
    refine Eventually.of_forall fun t => ?_
    have hInv : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hArg : Tendsto (fun R : ℝ => ν + t / R) atTop (𝓝 ν) := by
      simpa only [div_eq_mul_inv, mul_zero, add_zero] using
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hInv) :
          Tendsto (fun R : ℝ => ν + t * R⁻¹) atTop (𝓝 (ν + t * 0)))
    have hBase : Tendsto (fun R : ℝ => ((ν + t / R : ℝ) : ℂ)) atTop (𝓝 (ν : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hArg
    have hPow : Tendsto (fun R : ℝ => ((ν + t / R : ℝ) : ℂ) ^ (a - 1)) atTop
        (𝓝 ((ν : ℂ) ^ (a - 1))) :=
      (Complex.continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 hν)).tendsto.comp hBase
    exact (tendsto_const_nhds.mul hPow).mul tendsto_const_nhds
  have hInt : (∫ t, G t ∂μ) = (ν : ℂ) ^ (a - 1) * Complex.Gamma b := by
    rw [Complex.Gamma_eq_integral hb, Complex.GammaIntegral, ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    unfold G
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
    ring
  have h := tendsto_integral_filter_of_dominated_convergence M hMeas hBound hM hLim
  rw [hInt] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => ?_)
  exact (scale_crossLeadingRay a b ν hR).symm

theorem eventually_crossLeadingRay_ne_zero (a b : ℂ) {ν : ℝ} (hν : 0 < ν) (hb : 0 < b.re) :
    ∀ᶠ R : ℝ in atTop, crossLeadingRay a b ν R ≠ 0 := by
  have hVal : (ν : ℂ) ^ (a - 1) * Complex.Gamma b ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hν.ne')))
      (Complex.Gamma_ne_zero_of_re_pos hb)
  have hOpen : {z : ℂ | z ≠ 0} ∈ 𝓝 ((ν : ℂ) ^ (a - 1) * Complex.Gamma b) :=
    isOpen_compl_singleton.mem_nhds hVal
  exact ((tendsto_scaled_crossLeadingRay a b hν hb).eventually hOpen).mono fun R hR =>
    (mul_ne_zero_iff.mp hR).2

theorem exists_crossLeadingGammaConvolution_ne_zero (s : ℂ) (hs : (1 / 4 : ℝ) < s.re) :
    ∃ y > (0 : ℝ), crossLeadingGammaConvolution s y (-oddZeroFrequency) ≠ 0 := by
  have hν : 0 < oddZeroFrequency := by norm_num [oddZeroFrequency]
  have hb : 0 < (s + 1 / 4 : ℂ).re := by norm_num [Complex.add_re] <;> linarith
  obtain ⟨R, hR, hNZ⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (eventually_crossLeadingRay_ne_zero (s - 1 / 4) (s + 1 / 4) hν hb)).exists
  let y := R / (4 * Real.pi)
  have hy : 0 < y := div_pos hR (by positivity)
  have hRate : 4 * Real.pi * y = R := by unfold y; field_simp [Real.pi_ne_zero] <;> ring
  refine ⟨y, hy, ?_⟩
  rw [crossLeadingGammaConvolution_at_negative_frequency]
  apply mul_ne_zero (Complex.exp_ne_zero _)
  change (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s + 1 / 4 - 1) *
      (((oddZeroFrequency + t : ℝ)) : ℂ) ^ (s - 1 / 4 - 1) *
      Complex.exp (-(4 * (Real.pi : ℂ) * (y : ℂ) * (t : ℂ)))) ≠ 0
  have hRateC : ((R : ℝ) : ℂ) = 4 * (Real.pi : ℂ) * (y : ℂ) := by exact_mod_cast hRate.symm
  unfold crossLeadingRay at hNZ
  rw [hRateC] at hNZ
  simpa only [neg_mul, mul_assoc] using hNZ

theorem exists_crossLeadingKernel_integral_ne_zero (s : ℂ) (hs : (5 / 4 : ℝ) < s.re) :
    ∃ y > (0 : ℝ), (∫ u : ℝ, crossLeadingKernel s y u) ≠ 0 := by
  obtain ⟨y, hy, hConv⟩ := exists_crossLeadingGammaConvolution_ne_zero s (by linarith)
  refine ⟨y, hy, fun hZero => ?_⟩
  have hEq := integral_crossLeadingKernel_eq_gammaConvolution s hs hy
  rw [hZero, mul_zero] at hEq
  exact (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne')))
    hConv) hEq.symm

/-- The explicit Gamma formula for the first cross-cusp coefficient. -/
def crossLeadingFourierGammaValue (s : ℂ) (y : ℝ) : ℂ :=
  ((y : ℂ) ^ s / crossLeadingGammaFourierFactor s) *
    crossLeadingGammaConvolution s y (-oddZeroFrequency)

theorem crossLeadingFourierGammaValue_eq_integral (s : ℂ) (hs : (5 / 4 : ℝ) < s.re)
    {y : ℝ} (hy : 0 < y) :
    crossLeadingFourierGammaValue s y = ∫ u : ℝ, crossLeadingKernel s y u := by
  have hA := crossLeadingGammaFourierFactor_ne_zero s (by linarith)
  unfold crossLeadingFourierGammaValue
  rw [div_mul_eq_mul_div₀]
  apply (div_eq_iff hA).2
  simpa only [mul_comm] using (integral_crossLeadingKernel_eq_gammaConvolution s hs hy).symm

theorem exists_crossLeadingFourierGammaValue_ne_zero (s : ℂ) (hs : (1 / 4 : ℝ) < s.re) :
    ∃ y > (0 : ℝ), crossLeadingFourierGammaValue s y ≠ 0 := by
  obtain ⟨y, hy, hConv⟩ := exists_crossLeadingGammaConvolution_ne_zero s hs
  exact ⟨y, hy, mul_ne_zero
    (div_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne')))
      (crossLeadingGammaFourierFactor_ne_zero s hs)) hConv⟩

end
end ManuscriptAudit.Paper8OddCrossLeadingNonzero

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.Paper8OddCrossLeadingNonzero.tendsto_scaled_crossLeadingRay,
      ``ManuscriptAudit.Paper8OddCrossLeadingNonzero.exists_crossLeadingGammaConvolution_ne_zero,
      ``ManuscriptAudit.Paper8OddCrossLeadingNonzero.exists_crossLeadingKernel_integral_ne_zero,
      ``ManuscriptAudit.Paper8OddCrossLeadingNonzero.crossLeadingFourierGammaValue_eq_integral,
      ``ManuscriptAudit.Paper8OddCrossLeadingNonzero.exists_crossLeadingFourierGammaValue_ne_zero] do
    let ax ← collectAxioms name
    let bad := ax.filter fun x => !allowed.contains x
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
