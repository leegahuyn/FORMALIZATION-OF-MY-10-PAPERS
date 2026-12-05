import Lean.Util.CollectAxioms
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The complex Laplace transform of the two principal powers in the leading cross kernel. -/

namespace ManuscriptAudit.Paper8ComplexGammaLaplace

open Filter MeasureTheory Set
open scoped Topology FourierTransform

noncomputable section

def complexGammaLaplace (a z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ))

/-- Integrability of the real Gamma profile with positive shape and rate. -/
theorem integrable_real_gamma_rate {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.exp (-r * t) * t ^ (a - 1)) (Ioi 0) := by
  let G (t : ℝ) := Real.exp (-t) * t ^ (a - 1)
  have hG : IntegrableOn G (Ioi (r * 0)) := by
    simpa only [mul_zero, G] using Real.GammaIntegral_convergent ha
  have hComp := (integrableOn_Ioi_comp_mul_left_iff G 0 hr).2 hG
  refine (hComp.const_mul (r ^ (1 - a))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht₀ : 0 < t := ht
  have hPow : r ^ (1 - a) * r ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hr, show 1 - a + (a - 1) = 0 by ring, Real.rpow_zero]
  change r ^ (1 - a) * (Real.exp (-(r * t)) * (r * t) ^ (a - 1)) = _
  rw [Real.mul_rpow hr.le ht₀.le, ← neg_mul]
  calc
    _ = (r ^ (1 - a) * r ^ (a - 1)) * (Real.exp (-r * t) * t ^ (a - 1)) := by ring
    _ = _ := by rw [hPow, one_mul]

private theorem norm_gammaLaplaceKernel (a z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ))‖ =
      Real.exp (-z.re * t) * t ^ (a.re - 1) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
    Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, mul_comm]

theorem differentiableOn_complexGammaLaplace {a : ℂ} (ha : 0 < a.re) :
    DifferentiableOn ℂ (complexGammaLaplace a) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz₀ : 0 < z.re := hz
  let r := z.re / 2
  let U : Set ℂ := {v | r < v.re}
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (v : ℂ) (t : ℝ) := (t : ℂ) ^ (a - 1) * Complex.exp (-v * (t : ℂ))
  let F' (v : ℂ) (t : ℝ) := F v t * -(t : ℂ)
  let M (t : ℝ) := Real.exp (-r * t) * t ^ a.re
  have hr : 0 < r := half_pos hz₀
  have hU : U ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
    change z.re / 2 < z.re
    linarith)
  have hPow : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (a - 1)) μ := by
    have hGa : Integrable (fun t : ℝ => (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1)) μ :=
      Complex.GammaIntegral_convergent ha
    have hExp : Measurable (fun t : ℝ => (Real.exp (-t) : ℂ)⁻¹) := by fun_prop
    refine (hExp.aestronglyMeasurable.mul hGa.aestronglyMeasurable).congr (Eventually.of_forall fun t => ?_)
    change (Real.exp (-t) : ℂ)⁻¹ * ((Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1)) = _
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'), one_mul]
  have hFm (v : ℂ) : AEStronglyMeasurable (F v) μ := by
    have h : Measurable (fun t : ℝ => Complex.exp (-v * (t : ℂ))) := by fun_prop
    exact hPow.mul h.aestronglyMeasurable
  have hF'm : AEStronglyMeasurable (F' z) μ := by
    have h : Measurable (fun t : ℝ => -(t : ℂ)) := by fun_prop
    exact (hFm z).mul h.aestronglyMeasurable
  have hFi : Integrable (F z) μ := by
    refine (integrable_real_gamma_rate ha hz₀).mono' (hFm z) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (norm_gammaLaplaceKernel a z ht).le
  have hMi : Integrable M μ := by
    change IntegrableOn (fun t : ℝ => Real.exp (-r * t) * t ^ a.re) (Ioi 0)
    simpa only [add_sub_cancel_right] using
      integrable_real_gamma_rate (add_pos ha zero_lt_one) hr
  have hBnd : ∀ᵐ t ∂μ, ∀ v ∈ U, ‖F' v t‖ ≤ M t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro v hv
    have ht₀ : 0 < t := ht
    have hv₀ : r < v.re := hv
    have hExp : Real.exp (-v.re * t) ≤ Real.exp (-r * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hv₀.le) ht₀.le)
    unfold F' F M
    rw [norm_mul, norm_gammaLaplaceKernel a v ht₀, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht₀]
    calc
      _ = Real.exp (-v.re * t) * t ^ a.re := by
        conv_rhs => rw [show a.re = (a.re - 1) + 1 by ring, Real.rpow_add ht₀, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hExp (Real.rpow_nonneg ht₀.le _)
  have hD : ∀ᵐ t ∂μ, ∀ v ∈ U, HasDerivAt (F · t) (F' v t) v := by
    refine Eventually.of_forall fun t v _ => ?_
    have hL := (hasDerivAt_id' v).neg.mul_const (t : ℂ)
    have hExp := (Complex.hasDerivAt_exp (-v * (t : ℂ))).comp v hL
    simpa only [F, F', Function.comp_apply, id_eq, Pi.neg_apply, neg_one_mul, mul_assoc] using
      hExp.const_mul ((t : ℂ) ^ (a - 1))
  have hDerivative := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hU (Eventually.of_forall hFm) hFi hF'm hBnd hMi hD).2
  exact hDerivative.differentiableAt.differentiableWithinAt

/-- Gamma scaling holds for the genuine complex Laplace rate on the right half-plane. -/
theorem complexGammaLaplace_eq {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    complexGammaLaplace a z = z ^ (-a) * Complex.Gamma a := by
  let U : Set ℂ := {w | 0 < w.re}
  let G (w : ℂ) := w ^ (-a) * Complex.Gamma a
  have hOpen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ (complexGammaLaplace a) U :=
    (differentiableOn_complexGammaLaplace ha).analyticOnNhd hOpen
  have hG : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ hOpen
    intro w hw
    have hwP : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    have hD : DifferentiableAt ℂ (fun v : ℂ => v ^ (-a)) w :=
      differentiableAt_id.cpow_const hwP
    exact (hD.mul_const (Complex.Gamma a)).differentiableWithinAt
  have hConnected : IsPreconnected U :=
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hReal (r : ℝ) (hr : 0 < r) : complexGammaLaplace a (r : ℂ) = G (r : ℂ) := by
    have hrArg : (r : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hr.le]
      exact Real.pi_ne_zero.symm
    have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr
    rw [one_div, Complex.inv_cpow (r : ℂ) a hrArg, ← Complex.cpow_neg] at h
    simpa only [complexGammaLaplace, G, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul] using h
  have hApproach : Tendsto (fun ε : ℝ => (ε : ℂ) + 1) (𝓝[>] 0) (𝓝[≠] (1 : ℂ)) := by
    have hC : Continuous (fun ε : ℝ => (ε : ℂ) + 1) := Complex.continuous_ofReal.add continuous_const
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_zero, zero_add] using
        hC.continuousAt.tendsto.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [(self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε)] with ε hε
      change (ε : ℂ) + 1 ≠ 1
      exact fun hEq => (Complex.ofReal_ne_zero.mpr hε.ne') (add_right_cancel (hEq.trans (zero_add 1).symm))
  have hAgree : ∀ᶠ ε : ℝ in 𝓝[>] 0, complexGammaLaplace a ((ε : ℂ) + 1) = G ((ε : ℂ) + 1) := by
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε)] with ε hε
    have hε₀ : 0 < ε := hε
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using hReal (ε + 1) (add_pos hε₀ zero_lt_one)
  have hFreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), complexGammaLaplace a w = G w :=
    hApproach.frequently hAgree.frequently
  exact hA.eqOn_of_preconnected_of_frequently_eq hG hConnected (by norm_num [U]) hFreq hz

/-- The positive half-line gamma profile whose Fourier transform is a principal complex power. -/
def gammaLaplaceProfile (a : ℂ) (y : ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (a - 1) * Complex.exp (-(y : ℂ) * (t : ℂ)))

theorem integrable_gammaLaplaceProfile {a : ℂ} {y : ℝ} (ha : 0 < a.re) (hy : 0 < y) :
    Integrable (gammaLaplaceProfile a y) := by
  rw [gammaLaplaceProfile, integrable_indicator_iff measurableSet_Ioi]
  have hGa : IntegrableOn (fun t : ℝ => (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1)) (Ioi 0) :=
    Complex.GammaIntegral_convergent ha
  have hExp : Measurable (fun t : ℝ => (Real.exp (-t) : ℂ)⁻¹) := by fun_prop
  have hPow : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (a - 1)) (volume.restrict (Ioi 0)) := by
    refine (hExp.aestronglyMeasurable.mul hGa.aestronglyMeasurable).congr (Eventually.of_forall fun t => ?_)
    change (Real.exp (-t) : ℂ)⁻¹ * ((Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1)) = _
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'), one_mul]
  have hM : Measurable (fun t : ℝ => Complex.exp (-(y : ℂ) * (t : ℂ))) := by fun_prop
  refine (integrable_real_gamma_rate ha hy).mono' (hPow.mul hM.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [Complex.ofReal_re] using (norm_gammaLaplaceKernel a (y : ℂ) ht).le

theorem fourier_gammaLaplaceProfile {a : ℂ} {y : ℝ} (ha : 0 < a.re) (hy : 0 < y) (u : ℝ) :
    𝓕 (gammaLaplaceProfile a y) u =
      ((y : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ (-a) * Complex.Gamma a := by
  let z : ℂ := (y : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)
  have hz : 0 < z.re := by
    simpa [z, Complex.add_re, Complex.mul_re, Complex.mul_im] using hy
  rw [show ((y : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) = z from rfl,
    ← complexGammaLaplace_eq ha hz]
  rw [Real.fourier_real_eq_integral_exp_smul, complexGammaLaplace, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · simp only [gammaLaplaceProfile, indicator_of_mem ht, smul_eq_mul]
    calc
      _ = (t : ℂ) ^ (a - 1) *
          (Complex.exp (-(y : ℂ) * (t : ℂ)) *
            Complex.exp (((-2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I)) := by ring
      _ = _ := by
        rw [← Complex.exp_add]
        congr 2
        unfold z
        push_cast
        ring
  · simp only [gammaLaplaceProfile, indicator_of_notMem ht, smul_zero]

theorem fourier_reflected_gammaLaplaceProfile {a : ℂ} {y : ℝ} (ha : 0 < a.re) (hy : 0 < y) (u : ℝ) :
    𝓕 (fun t : ℝ => gammaLaplaceProfile a y (-t)) u =
      ((y : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ (-a) * Complex.Gamma a := by
  rw [← Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_neg,
    fourier_gammaLaplaceProfile ha hy]
  have hBase : (y : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * ((-u : ℝ) : ℂ) =
      (y : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) := by
    push_cast
    ring
  rw [hBase]

end
end ManuscriptAudit.Paper8ComplexGammaLaplace

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.Paper8ComplexGammaLaplace.complexGammaLaplace_eq,
      ``ManuscriptAudit.Paper8ComplexGammaLaplace.integrable_gammaLaplaceProfile,
      ``ManuscriptAudit.Paper8ComplexGammaLaplace.fourier_gammaLaplaceProfile,
      ``ManuscriptAudit.Paper8ComplexGammaLaplace.fourier_reflected_gammaLaplaceProfile] do
    let ax ← collectAxioms name
    let bad := ax.filter fun x => !allowed.contains x
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
