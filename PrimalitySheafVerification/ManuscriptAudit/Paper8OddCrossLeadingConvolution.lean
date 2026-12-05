import Lean.Util.CollectAxioms
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PrimalitySheafVerification.ManuscriptAudit.Paper8ComplexGammaLaplace
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCrossLeadingPowers
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCrossZetaRemainder

/-! The genuine leading arithmetic kernel is the inverse Fourier value of a Gamma convolution. -/

namespace ManuscriptAudit.Paper8OddCrossLeadingConvolution

open Filter Set MeasureTheory MaassLaplacian
open Paper8ComplexGammaLaplace Paper8OddCrossLeadingPowers Paper8OddCrossPoincareKernel
open Paper8OddCrossScaledRows Paper8OddCrossZetaFactorization Paper8OddCrossZetaRemainder
open scoped FourierTransform Topology Convolution

noncomputable section

private theorem cpow_mul_of_arg {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.arg + y.arg ∈ Ioc (-Real.pi) Real.pi) (s : ℂ) :
    (x * y) ^ s = x ^ s * y ^ s := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hx hy), Complex.cpow_def_of_ne_zero hx,
    Complex.cpow_def_of_ne_zero hy, (Complex.log_mul_eq_add_log_iff hx hy).2 h, add_mul, Complex.exp_add]

private theorem cpow_real_mul {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ≠ 0) (s : ℂ) :
    ((c : ℂ) * w) ^ s = (c : ℂ) ^ s * w ^ s := by
  refine cpow_mul_of_arg (Complex.ofReal_ne_zero.mpr hc.ne') hw ?_ s
  rw [Complex.arg_ofReal_of_nonneg hc.le, zero_add]
  exact ⟨Complex.neg_pi_lt_arg w, Complex.arg_le_pi w⟩

/-- The convolution with negative frequency support in its second Gamma profile. -/
def crossLeadingGammaConvolution (s : ℂ) (y : ℝ) : ℝ → ℂ :=
  (gammaLaplaceProfile (s + 1 / 4) (2 * Real.pi * y)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
    (fun t : ℝ => gammaLaplaceProfile (s - 1 / 4) (2 * Real.pi * y) (-t))

def crossLeadingGammaFourierFactor (s : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ (-(s + 1 / 4)) * Complex.I ^ (-(s + 1 / 4)) * Complex.Gamma (s + 1 / 4) *
    ((2 * (Real.pi : ℂ)) ^ (-(s - 1 / 4)) * (-Complex.I) ^ (-(s - 1 / 4)) * Complex.Gamma (s - 1 / 4))

private theorem gammaLaplaceProfile_reflected_integrable {a : ℂ} {y : ℝ}
    (ha : 0 < a.re) (hy : 0 < y) :
    Integrable (fun t : ℝ => gammaLaplaceProfile a y (-t)) :=
  (integrable_gammaLaplaceProfile ha hy).comp_measurePreserving (Measure.measurePreserving_neg _)

private theorem gammaLaplaceProfile_continuous {a : ℂ} (ha : 1 < a.re) (y : ℝ) :
    Continuous (gammaLaplaceProfile a y) := by
  let F (t : ℝ) := (t : ℂ) ^ (a - 1) * Complex.exp (-(y : ℂ) * (t : ℂ))
  have hExp : 0 < (a - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hF : ContinuousOn F (Ici (0 : ℝ)) := by
    intro t ht
    have h₀ : 0 ≤ ((t : ℂ)).re := by simpa only [Complex.ofReal_re] using ht
    have hPow : ContinuousAt (fun u : ℝ => (u : ℂ) ^ (a - 1)) t :=
      (Complex.continuousAt_cpow_const_of_re_pos (Or.inl h₀) hExp).comp
        Complex.continuous_ofReal.continuousAt
    exact (hPow.mul (by fun_prop)).continuousWithinAt
  have hEq : gammaLaplaceProfile a y = fun t => F (max t 0) := by
    funext t
    by_cases ht : 0 < t
    · rw [max_eq_left ht.le, gammaLaplaceProfile, indicator_of_mem ht] <;> rfl
    · have ha₀ : a - 1 ≠ 0 := fun h => hExp.ne' (by rw [h, Complex.zero_re])
      simp only [gammaLaplaceProfile, indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
        max_eq_right (le_of_not_gt ht), F, Complex.ofReal_zero, Complex.zero_cpow ha₀, zero_mul]
  rw [hEq, ← continuousOn_univ]
  exact hF.comp (continuous_id.max continuous_const).continuousOn (fun t _ => le_max_right _ _)

private theorem gammaLaplaceProfile_norm_bddAbove {a : ℂ} (ha : 1 < a.re) {y : ℝ} (hy : 0 < y) :
    BddAbove (range fun t : ℝ => ‖gammaLaplaceProfile a y t‖) := by
  have hC : Continuous (fun t : ℝ => ‖gammaLaplaceProfile a y t‖) :=
    (gammaLaplaceProfile_continuous ha y).norm
  have htend : Tendsto (fun t : ℝ => ‖gammaLaplaceProfile a y t‖) atTop (𝓝 0) := by
    refine (Real.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a.re - 1) y hy).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [gammaLaplaceProfile, indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht), norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re, Complex.norm_exp,
      Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  obtain ⟨T, hT⟩ := eventually_atTop.1 (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let A : ℝ := max T 1
  have hCompact : IsCompact ((fun t : ℝ => ‖gammaLaplaceProfile a y t‖) '' Icc (0 : ℝ) A) :=
    isCompact_Icc.image hC
  obtain ⟨M, hM⟩ := hCompact.bddAbove
  refine ⟨max M 1, ?_⟩
  rintro _ ⟨t, rfl⟩
  by_cases ht : t ≤ 0
  · rw [gammaLaplaceProfile, indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from not_lt_of_ge ht), norm_zero]
    exact zero_le_one.trans (le_max_right _ _)
  by_cases hA : t ≤ A
  · exact (hM ⟨t, ⟨le_of_not_ge ht, hA⟩, rfl⟩).trans (le_max_left _ _)
  · exact (hT t ((le_max_left T 1).trans (le_of_not_ge hA))).le.trans (le_max_right _ _)

private theorem plus_minus_quarter_re (s : ℂ) :
    (s + 1 / 4 : ℂ).re = s.re + 1 / 4 ∧ (s - 1 / 4 : ℂ).re = s.re - 1 / 4 := by
  have h : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num [Complex.ofReal_div]
  simp only [h, Complex.add_re, Complex.sub_re, Complex.ofReal_re, and_self]

theorem fourier_crossLeadingGammaConvolution (s : ℂ) (hs : (1 / 4 : ℝ) < s.re) {y : ℝ}
    (hy : 0 < y) (u : ℝ) :
    𝓕 (crossLeadingGammaConvolution s y) u =
      crossLeadingGammaFourierFactor s * (complexPoint u y) ^ (1 / 4 - s) *
        ((starRingEnd ℂ) (complexPoint u y)) ^ (-(1 / 4 : ℂ) - s) := by
  let a : ℂ := s - 1 / 4
  let b : ℂ := s + 1 / 4
  let w := complexPoint u y
  let z := (starRingEnd ℂ) w
  let k : ℝ := 2 * Real.pi
  have ha : 0 < a.re := by unfold a; rw [(plus_minus_quarter_re s).2]; linarith
  have hb : 0 < b.re := by unfold b; rw [(plus_minus_quarter_re s).1]; linarith
  have hk : 0 < k := by unfold k; positivity
  have hr : 0 < 2 * Real.pi * y := by positivity
  have hWim : 0 < w.im := by simpa only [w, complexPoint_im] using hy
  have hW : w ≠ 0 := fun h => (ne_of_gt hWim) (by simpa only [Complex.zero_im] using congrArg Complex.im h)
  have hZ : z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hW
  have hZim : z.im < 0 := by unfold z; rw [Complex.conj_im]; exact neg_neg_of_pos hWim
  have hNegArg : (-Complex.I).arg + w.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_neg_I]
    have h₀ := Complex.arg_pos_iff.mpr hWim
    have h₁ := Complex.arg_le_pi w
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hPosArg : Complex.I.arg + z.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_I]
    have h₀ := Complex.arg_neg_iff.mpr hZim
    have h₁ := Complex.neg_pi_lt_arg z
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hPlus : ((2 * Real.pi * y : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) =
      (k : ℂ) * (Complex.I * z) := by
    unfold k z w complexPoint
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    calc
      _ = (2 * (Real.pi : ℂ)) * ((u : ℂ) * Complex.I - (y : ℂ) * (Complex.I * Complex.I)) := by
        rw [Complex.I_mul_I]
        ring
      _ = _ := by ring
  have hMinus : ((2 * Real.pi * y : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) =
      (k : ℂ) * (-Complex.I * w) := by
    unfold k w complexPoint
    push_cast
    calc
      _ = (2 * (Real.pi : ℂ)) * (-((u : ℂ) * Complex.I) - (y : ℂ) * (Complex.I * Complex.I)) := by
        rw [Complex.I_mul_I]
        ring
      _ = _ := by ring
  unfold crossLeadingGammaConvolution
  rw [Real.fourier_mul_convolution_eq (integrable_gammaLaplaceProfile hb hr)
    (gammaLaplaceProfile_reflected_integrable ha hr),
    fourier_gammaLaplaceProfile hb hr, fourier_reflected_gammaLaplaceProfile ha hr,
    hPlus, hMinus, cpow_real_mul hk (mul_ne_zero Complex.I_ne_zero hZ),
    cpow_real_mul hk (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hW),
    cpow_mul_of_arg Complex.I_ne_zero hZ hPosArg,
    cpow_mul_of_arg (neg_ne_zero.mpr Complex.I_ne_zero) hW hNegArg]
  change ((k : ℂ) ^ (-b) * (Complex.I ^ (-b) * z ^ (-b)) * Complex.Gamma b) *
      ((k : ℂ) ^ (-a) * ((-Complex.I) ^ (-a) * w ^ (-a)) * Complex.Gamma a) = _
  unfold crossLeadingGammaFourierFactor
  have hA : (1 / 4 - s : ℂ) = -a := by unfold a; ring
  have hB : (-(1 / 4 : ℂ) - s) = -b := by unfold b; ring
  rw [hA, hB]
  change _ = ((k : ℂ) ^ (-b) * Complex.I ^ (-b) * Complex.Gamma b *
    ((k : ℂ) ^ (-a) * (-Complex.I) ^ (-a) * Complex.Gamma a)) * w ^ (-a) * z ^ (-b)
  ring

/-- The Gamma factor multiplying the genuine leading kernel never vanishes in its natural domain. -/
theorem crossLeadingGammaFourierFactor_ne_zero (s : ℂ) (hs : (1 / 4 : ℝ) < s.re) :
    crossLeadingGammaFourierFactor s ≠ 0 := by
  have ha : 0 < (s - 1 / 4 : ℂ).re := by rw [(plus_minus_quarter_re s).2]; linarith
  have hb : 0 < (s + 1 / 4 : ℂ).re := by rw [(plus_minus_quarter_re s).1]; linarith
  have hk : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hA := Complex.Gamma_ne_zero_of_re_pos ha
  have hB := Complex.Gamma_ne_zero_of_re_pos hb
  unfold crossLeadingGammaFourierFactor
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hk))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl Complex.I_ne_zero))) hB)
    (mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hk))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (neg_ne_zero.mpr Complex.I_ne_zero)))) hA)

private theorem leadingKernel_frequencyPhase_norm (u : ℝ) :
    ‖exponentialPhase (-(oddZeroFrequency : ℂ) * (u : ℂ))‖ = 1 := by
  rw [exponentialPhase, Complex.norm_exp]
  norm_num [Complex.mul_re, Complex.mul_im]

set_option maxHeartbeats 1800000 in
/-- Fourier inversion identifies the actual leading term with the negative-frequency Gamma convolution. -/
theorem integral_crossLeadingKernel_eq_gammaConvolution (s : ℂ) (hs : (5 / 4 : ℝ) < s.re)
    {y : ℝ} (hy : 0 < y) :
    crossLeadingGammaFourierFactor s * (∫ u : ℝ, crossLeadingKernel s y u) =
      (y : ℂ) ^ s * crossLeadingGammaConvolution s y (-oddZeroFrequency) := by
  let a : ℂ := s - 1 / 4
  let b : ℂ := s + 1 / 4
  let r : ℝ := 2 * Real.pi * y
  let C := crossLeadingGammaConvolution s y
  let A := crossLeadingGammaFourierFactor s
  let Y := (y : ℂ) ^ s
  let ω (u : ℝ) := exponentialPhase (-(oddZeroFrequency : ℂ) * (u : ℂ))
  have ha : 0 < a.re := by unfold a; rw [(plus_minus_quarter_re s).2]; linarith
  have hb : 1 < b.re := by unfold b; rw [(plus_minus_quarter_re s).1]; linarith
  have hb₀ := zero_lt_one.trans hb
  have hr : 0 < r := by unfold r; positivity
  have hY : Y ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  let f := gammaLaplaceProfile b r
  let g : ℝ → ℂ := fun t => gammaLaplaceProfile a r (-t)
  let B := ContinuousLinearMap.mul ℂ ℂ
  have hf : Integrable f := integrable_gammaLaplaceProfile hb₀ hr
  have hg : Integrable g := gammaLaplaceProfile_reflected_integrable ha hr
  have hC : Integrable C := hf.integrable_convolution B hg
  have hCCont : Continuous C :=
    (gammaLaplaceProfile_norm_bddAbove hb hr).continuous_convolution_left_of_integrable B
      (gammaLaplaceProfile_continuous hb r) hg
  have hL := crossLeadingKernel_integrable s (by linarith) hy
  have hLCont := crossLeadingKernel_continuous s hy
  have hω : Continuous ω := by unfold ω exponentialPhase; fun_prop
  have hωConj (u : ℝ) : (starRingEnd ℂ) (ω u) * ω u = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm]
    simpa only [one_pow] using congrArg (fun t : ℝ => t ^ 2) (leadingKernel_frequencyPhase_norm u)
  have hMain (u : ℝ) : Y * (ω u * 𝓕 C u) = A * crossLeadingKernel s y u := by
    change (y : ℂ) ^ s * (ω u * 𝓕 (crossLeadingGammaConvolution s y) u) =
      A * crossLeadingKernel s y u
    rw [fourier_crossLeadingGammaConvolution s (by linarith) hy, crossLeadingKernel_principal_powers s hy]
    unfold ω
    ring
  have hFourier : (𝓕 C) = fun u : ℝ => (starRingEnd ℂ) (ω u) * Y⁻¹ * A * crossLeadingKernel s y u := by
    funext u
    calc
      _ = ((starRingEnd ℂ) (ω u) * ω u) * 𝓕 C u := by rw [hωConj, one_mul]
      _ = (starRingEnd ℂ) (ω u) * Y⁻¹ * (Y * (ω u * 𝓕 C u)) := by
        field_simp [hY] <;> ring
      _ = _ := by rw [hMain]; ring
  have hFT : Integrable (𝓕 C) := by
    rw [hFourier]
    have hCont : Continuous (fun u : ℝ => (starRingEnd ℂ) (ω u) * Y⁻¹ * A * crossLeadingKernel s y u) :=
      (((Complex.continuous_conj.comp hω).mul continuous_const).mul continuous_const).mul hLCont
    refine (hL.norm.const_mul (‖Y⁻¹‖ * ‖A‖)).mono' hCont.aestronglyMeasurable ?_
    refine Eventually.of_forall fun u => ?_
    simp only [norm_mul, Complex.norm_conj, ω, leadingKernel_frequencyPhase_norm, one_mul, le_refl]
  have hInv : (∫ u : ℝ, ω u * 𝓕 C u) = C (-oddZeroFrequency) := by
    have hInvExact := hC.fourierInv_fourier_eq hFT (hCCont.continuousAt (x := -oddZeroFrequency))
    rw [← hInvExact, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, neg_neg]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    unfold ω exponentialPhase
    rw [smul_eq_mul]
    congr 1
    congr 1
    push_cast
    ring
  calc
    _ = ∫ u : ℝ, A * crossLeadingKernel s y u := (integral_const_mul _ _).symm
    _ = ∫ u : ℝ, Y * (ω u * 𝓕 C u) :=
      integral_congr_ae (Eventually.of_forall fun u => (hMain u).symm)
    _ = _ := by rw [integral_const_mul, hInv]

/-- At the actual negative frequency the convolution unfolds to a single integral on the positive ray. -/
theorem crossLeadingGammaConvolution_at_negative_frequency (s : ℂ) (y : ℝ) :
    crossLeadingGammaConvolution s y (-oddZeroFrequency) =
      Complex.exp (-(2 * (Real.pi : ℂ) * (y : ℂ) * (oddZeroFrequency : ℂ))) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s + 1 / 4 - 1) *
          (((oddZeroFrequency + t : ℝ)) : ℂ) ^ (s - 1 / 4 - 1) *
          Complex.exp (-(4 * (Real.pi : ℂ) * (y : ℂ) * (t : ℂ))) := by
  let ν := oddZeroFrequency
  let r : ℝ := 2 * Real.pi * y
  have hν : 0 < ν := by unfold ν oddZeroFrequency; norm_num
  unfold crossLeadingGammaConvolution convolution
  rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · have hT : -( -ν - t) = ν + t := by ring
    have hνt : ν + t ∈ Ioi (0 : ℝ) := add_pos hν ht
    simp only [ContinuousLinearMap.mul_apply', gammaLaplaceProfile, indicator_of_mem ht]
    change (t : ℂ) ^ (s + 1 / 4 - 1) * Complex.exp (-(r : ℂ) * (t : ℂ)) *
      (Ioi (0 : ℝ)).indicator _ (-(-ν - t)) = _
    rw [hT, indicator_of_mem hνt]
    let P := (t : ℂ) ^ (s + 1 / 4 - 1)
    let Q := ((ν + t : ℝ) : ℂ) ^ (s - 1 / 4 - 1)
    have hE : Complex.exp (-(r : ℂ) * (t : ℂ)) * Complex.exp (-(r : ℂ) * ((ν + t : ℝ) : ℂ)) =
        Complex.exp (-(2 * (Real.pi : ℂ) * (y : ℂ) * (ν : ℂ))) *
          Complex.exp (-(4 * (Real.pi : ℂ) * (y : ℂ) * (t : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      unfold r
      push_cast
      ring
    calc
      _ = P * Q * (Complex.exp (-(r : ℂ) * (t : ℂ)) *
          Complex.exp (-(r : ℂ) * ((ν + t : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hE]; unfold P Q ν; ring
  · simp only [ContinuousLinearMap.mul_apply', gammaLaplaceProfile, indicator_of_notMem ht, zero_mul]

end
end ManuscriptAudit.Paper8OddCrossLeadingConvolution

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.Paper8OddCrossLeadingConvolution.fourier_crossLeadingGammaConvolution,
      ``ManuscriptAudit.Paper8OddCrossLeadingConvolution.crossLeadingGammaFourierFactor_ne_zero,
      ``ManuscriptAudit.Paper8OddCrossLeadingConvolution.integral_crossLeadingKernel_eq_gammaConvolution,
      ``ManuscriptAudit.Paper8OddCrossLeadingConvolution.crossLeadingGammaConvolution_at_negative_frequency] do
    let ax ← collectAxioms name
    let bad := ax.filter fun x => !allowed.contains x
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
