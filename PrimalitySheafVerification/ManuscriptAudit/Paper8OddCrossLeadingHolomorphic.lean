import Lean.Util.CollectAxioms
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCrossLeadingNonzero

/-! Holomorphy of the explicit leading Fourier coefficient on the natural right half-plane. -/

namespace ManuscriptAudit.Paper8OddCrossLeadingHolomorphic

open Filter Set MeasureTheory
open Paper8ComplexGammaLaplace Paper8OddCrossLeadingNonzero Paper8OddCrossLeadingConvolution
open Paper8OddCrossScaledRows Paper8OddCrossZetaFactorization
open scoped Topology

noncomputable section

private def rayKernel (ν R : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (s + 1 / 4 - 1) * (((ν + t : ℝ)) : ℂ) ^ (s - 1 / 4 - 1) *
    Complex.exp (-(R : ℂ) * (t : ℂ))

private theorem rayKernel_continuousOn {ν : ℝ} (hν : 0 < ν) (R : ℝ) (s : ℂ) :
    ContinuousOn (rayKernel ν R s) (Ioi 0) := by
  have h₁ : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s + 1 / 4 - 1)) (Ioi 0) :=
    Complex.continuous_ofReal.continuousOn.cpow_const (fun t ht => Complex.ofReal_mem_slitPlane.2 ht)
  have hC : Continuous (fun t : ℝ => ((ν + t : ℝ) : ℂ)) := by fun_prop
  have h₂ : ContinuousOn (fun t : ℝ => ((ν + t : ℝ) : ℂ) ^ (s - 1 / 4 - 1)) (Ioi 0) :=
    hC.continuousOn.cpow_const (fun t ht => Complex.ofReal_mem_slitPlane.2 (add_pos hν ht))
  have hE : Continuous (fun t : ℝ => Complex.exp (-(R : ℂ) * (t : ℂ))) := by fun_prop
  exact (h₁.mul h₂).mul hE.continuousOn

private theorem norm_rayKernel {ν : ℝ} (hν : 0 < ν) (R : ℝ) (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖rayKernel ν R s t‖ =
      t ^ (s.re - 3 / 4) * (ν + t) ^ (s.re - 5 / 4) * Real.exp (-R * t) := by
  have h₁ : (s + 1 / 4 - 1 : ℂ).re = s.re - 3 / 4 := by
    norm_num [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re] <;> ring
  have h₂ : (s - 1 / 4 - 1 : ℂ).re = s.re - 5 / 4 := by
    norm_num [Complex.sub_re, Complex.div_ofNat_re] <;> ring
  unfold rayKernel
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
    Complex.norm_cpow_eq_rpow_re_of_pos (add_pos hν ht), Complex.norm_exp, h₁, h₂,
    Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem norm_rayKernel_factored {ν : ℝ} (hν : 0 < ν) (R : ℝ) (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖rayKernel ν R s t‖ =
      (t ^ (-3 / 4 : ℝ) * (ν + t) ^ (-5 / 4 : ℝ) * Real.exp (-R * t)) *
        (t * (ν + t)) ^ s.re := by
  rw [norm_rayKernel hν R s ht, sub_eq_add_neg, sub_eq_add_neg, Real.rpow_add ht,
    Real.rpow_add (add_pos hν ht), Real.mul_rpow ht.le (add_pos hν ht).le]
  ring

private theorem shiftedPower_le_poly {ν : ℝ} (hν : 0 < ν) (α : ℝ) {t : ℝ} (ht : 0 < t) :
    (ν + t) ^ α ≤ max ((ν + 1) ^ max 0 α) (ν ^ α) * (1 + t ^ max 0 α) := by
  let p := max 0 α
  let C : ℝ := max ((ν + 1) ^ p) (ν ^ α)
  have hC : 0 ≤ C := (Real.rpow_nonneg (by positivity : 0 ≤ ν + 1) _).trans (le_max_left _ _)
  have htP := Real.rpow_nonneg ht.le p
  change (ν + t) ^ α ≤ C * (1 + t ^ p)
  by_cases hα : 0 ≤ α
  · have hp : p = α := max_eq_right hα
    by_cases ht₁ : t ≤ 1
    · have hSmall : (ν + t) ^ α ≤ (ν + 1) ^ p := by
        rw [hp]
        exact Real.rpow_le_rpow (add_pos hν ht).le (add_le_add le_rfl ht₁) hα
      exact (hSmall.trans (le_max_left _ _)).trans (by nlinarith [mul_nonneg hC htP])
    · have ht₁' : 1 ≤ t := le_of_not_ge ht₁
      have hLarge : ν + t ≤ (ν + 1) * t := by
        nlinarith [mul_nonneg hν.le (sub_nonneg.mpr ht₁')]
      have hScale : (ν + t) ^ α ≤ C * t ^ p := by
        refine (Real.rpow_le_rpow (add_pos hν ht).le hLarge hα).trans ?_
        rw [Real.mul_rpow (by positivity : 0 ≤ ν + 1) ht.le, ← hp]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) htP
      exact hScale.trans (by nlinarith)
  · have hSmall := Real.rpow_le_rpow_of_nonpos hν (le_add_of_nonneg_right ht.le) (le_of_not_ge hα)
    exact (hSmall.trans (le_max_right _ _)).trans (by nlinarith [mul_nonneg hC htP])

private theorem integrableOn_rayKernel {ν R : ℝ} (hν : 0 < ν) (hR : 0 < R)
    {s : ℂ} (hs : (-1 / 4 : ℝ) < s.re) :
    IntegrableOn (rayKernel ν R s) (Ioi (0 : ℝ)) := by
  let α := s.re - 5 / 4
  let β := s.re - 3 / 4
  let p := max 0 α
  let C : ℝ := max ((ν + 1) ^ p) (ν ^ α)
  have hp : 0 ≤ p := le_max_left _ _
  have hβ : 0 < β + 1 := by unfold β; linarith
  have h₁ : IntegrableOn (fun t : ℝ => Real.exp (-R * t) * t ^ β) (Ioi (0 : ℝ)) := by
    simpa only [add_sub_cancel_right] using integrable_real_gamma_rate hβ hR
  have h₂ : IntegrableOn (fun t : ℝ => Real.exp (-R * t) * t ^ (β + p)) (Ioi (0 : ℝ)) := by
    simpa only [add_sub_cancel_right] using integrable_real_gamma_rate
      (show 0 < β + p + 1 by linarith) hR
  refine ((h₁.add h₂).const_mul C).mono' (rayKernel_continuousOn hν R s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht₀ : 0 < t := ht
  rw [norm_rayKernel hν R s ht₀]
  change t ^ β * (ν + t) ^ α * Real.exp (-R * t) ≤
    C * (Real.exp (-R * t) * t ^ β + Real.exp (-R * t) * t ^ (β + p))
  calc
    _ ≤ t ^ β * (C * (1 + t ^ p)) * Real.exp (-R * t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (shiftedPower_le_poly hν α ht₀) (Real.rpow_nonneg ht₀.le _))
        (Real.exp_pos _).le
    _ = _ := by rw [Real.rpow_add ht₀]; ring

private theorem abs_log_le_rpow_pair {q δ : ℝ} (hq : 0 < q) (hδ : 0 < δ) :
    |Real.log q| ≤ (q ^ δ + q ^ (-δ)) / δ := by
  have h₁ := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq δ)
  have h₂ := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq (-δ))
  rw [Real.log_rpow hq] at h₁ h₂
  have hP : 0 ≤ q ^ δ := Real.rpow_nonneg hq.le _
  have hN : 0 ≤ q ^ (-δ) := Real.rpow_nonneg hq.le _
  apply (le_div_iff₀ hδ).2
  by_cases hLog : 0 ≤ Real.log q
  · rw [abs_of_nonneg hLog]
    nlinarith [h₁, hN]
  · rw [abs_of_neg (lt_of_not_ge hLog)]
    nlinarith [h₂, hP]

private theorem norm_rayKernel_subsumption {ν : ℝ} (hν : 0 < ν) (R : ℝ) (s : ℂ)
    {σ τ t : ℝ} (hs : σ ≤ s.re) (htau : s.re ≤ τ) (ht : 0 < t) :
    ‖rayKernel ν R s t‖ ≤ ‖rayKernel ν R (σ : ℂ) t‖ + ‖rayKernel ν R (τ : ℂ) t‖ := by
  let q := t * (ν + t)
  have hq : 0 < q := mul_pos ht (add_pos hν ht)
  have hExp : q ^ s.re ≤ q ^ σ + q ^ τ := by
    by_cases h : q ≤ 1
    · exact (Real.rpow_le_rpow_of_exponent_ge hq h hs).trans (le_add_of_nonneg_right (Real.rpow_nonneg hq.le _))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) htau).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hq.le _))
  rw [norm_rayKernel_factored hν R s ht, norm_rayKernel_factored hν R (σ : ℂ) ht,
    norm_rayKernel_factored hν R (τ : ℂ) ht, Complex.ofReal_re, Complex.ofReal_re, ← mul_add]
  exact mul_le_mul_of_nonneg_left hExp (by positivity)

private theorem hasDerivAt_cpow_shift {c : ℂ} (hc : c ≠ 0) (d z : ℂ) :
    HasDerivAt (fun v : ℂ => c ^ (v + d)) (Complex.log c * c ^ (z + d)) z := by
  simp_rw [Complex.cpow_def_of_ne_zero hc]
  have hLin : HasDerivAt (fun v : ℂ => Complex.log c * (v + d)) (Complex.log c) z := by
    simpa only [mul_one] using HasDerivAt.const_mul (Complex.log c) ((hasDerivAt_id z).add_const d)
  have h := (Complex.hasDerivAt_exp (Complex.log c * (z + d))).comp z hLin
  simpa only [Function.comp_apply, mul_comm] using h

set_option maxHeartbeats 2600000 in
theorem differentiableOn_crossLeadingRay_parameter {ν R : ℝ} (hν : 0 < ν) (hR : 0 < R) :
    DifferentiableOn ℂ (fun s => crossLeadingRay (s - 1 / 4) (s + 1 / 4) ν R)
      {s : ℂ | (1 / 4 : ℝ) < s.re} := by
  intro z hz
  have hz₀ : (1 / 4 : ℝ) < z.re := hz
  let δ := (z.re - 1 / 4) / 4
  let σ := z.re - δ
  let τ := z.re + δ
  let U : Set ℂ := {s | σ < s.re ∧ s.re < τ}
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F := rayKernel ν R
  let L (t : ℝ) : ℂ := Complex.log (t : ℂ) + Complex.log ((ν + t : ℝ) : ℂ)
  let F' (s : ℂ) (t : ℝ) := L t * F s t
  let M (t : ℝ) : ℝ := (‖F ((σ - δ : ℝ) : ℂ) t‖ + ‖F ((σ + δ : ℝ) : ℂ) t‖ +
    ‖F ((τ - δ : ℝ) : ℂ) t‖ + ‖F ((τ + δ : ℝ) : ℂ) t‖) / δ
  have hδ : 0 < δ := by unfold δ; linarith
  have hU : U ∈ 𝓝 z := by
    have hOpen : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    apply hOpen.mem_nhds
    change σ < z.re ∧ z.re < τ
    dsimp [σ, τ]
    exact ⟨by linarith, by linarith⟩
  have hFm (s : ℂ) : AEStronglyMeasurable (F s) μ :=
    (rayKernel_continuousOn hν R s).aestronglyMeasurable measurableSet_Ioi
  have hF'z : AEStronglyMeasurable (F' z) μ := by
    have hC₁ : ContinuousOn (fun t : ℝ => Complex.log (t : ℂ)) (Ioi 0) := by
      intro t ht
      exact ((Complex.differentiableAt_log (Complex.ofReal_mem_slitPlane.2 ht)).continuousAt.comp t
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    have hY : Continuous (fun t : ℝ => ((ν + t : ℝ) : ℂ)) := by fun_prop
    have hC₂ : ContinuousOn (fun t : ℝ => Complex.log ((ν + t : ℝ) : ℂ)) (Ioi 0) := by
      intro t ht
      exact ((Complex.differentiableAt_log (Complex.ofReal_mem_slitPlane.2 (add_pos hν ht))).continuousAt.comp
        t hY.continuousAt).continuousWithinAt
    exact ((hC₁.add hC₂).aestronglyMeasurable measurableSet_Ioi).mul (hFm z)
  have hFz : Integrable (F z) μ := integrableOn_rayKernel hν hR (by linarith)
  have hI (t : ℝ) (ht : -1 / 4 < t) : Integrable (fun u => ‖F (t : ℂ) u‖) μ :=
    (integrableOn_rayKernel hν hR (show -1 / 4 < (t : ℂ).re by simpa only [Complex.ofReal_re] using ht)).norm
  have hMi : Integrable M μ := by
    have h₁ := hI (σ - δ) (by dsimp [σ, δ]; linarith)
    have h₂ := hI (σ + δ) (by dsimp [σ, δ]; linarith)
    have h₃ := hI (τ - δ) (by dsimp [τ, δ]; linarith)
    have h₄ := hI (τ + δ) (by dsimp [τ, δ]; linarith)
    simpa only [M, div_eq_mul_inv, mul_comm] using (((h₁.add h₂).add h₃).add h₄).const_mul δ⁻¹
  have hDom : ∀ᵐ t ∂μ, ∀ s ∈ U, ‖F' s t‖ ≤ M t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro s hs
    have ht₀ : 0 < t := ht
    have ha : 0 < ν + t := add_pos hν ht₀
    let q := t * (ν + t)
    have hq : 0 < q := mul_pos ht₀ ha
    have hsBand : σ < s.re ∧ s.re < τ := hs
    have hLog : ‖L t‖ = |Real.log q| := by
      unfold L q
      rw [← Complex.ofReal_log ht₀.le, ← Complex.ofReal_log ha.le, ← Complex.ofReal_add,
        ← Real.log_mul ht₀.ne' ha.ne', Complex.norm_real, Real.norm_eq_abs]
    unfold F'
    rw [norm_mul, hLog]
    calc
      _ ≤ ((q ^ δ + q ^ (-δ)) / δ) * (‖F (σ : ℂ) t‖ + ‖F (τ : ℂ) t‖) :=
        mul_le_mul (abs_log_le_rpow_pair hq hδ)
          (norm_rayKernel_subsumption hν R s hsBand.1.le hsBand.2.le ht₀)
          (norm_nonneg _) (div_nonneg (add_nonneg (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg hq.le _)) hδ.le)
      _ = M t := by
        unfold M F
        simp only [norm_rayKernel_factored hν R (σ : ℂ) ht₀,
          norm_rayKernel_factored hν R (τ : ℂ) ht₀,
          norm_rayKernel_factored hν R ((σ - δ : ℝ) : ℂ) ht₀,
          norm_rayKernel_factored hν R ((σ + δ : ℝ) : ℂ) ht₀,
          norm_rayKernel_factored hν R ((τ - δ : ℝ) : ℂ) ht₀,
          norm_rayKernel_factored hν R ((τ + δ : ℝ) : ℂ) ht₀, Complex.ofReal_re, ← q,
          sub_eq_add_neg, Real.rpow_add hq, div_eq_mul_inv]
        ring
  have hDeriv : ∀ᵐ t ∂μ, ∀ s ∈ U, HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro s _
    have ht₀ : 0 < t := ht
    have ha : 0 < ν + t := add_pos hν ht₀
    have h₁ := hasDerivAt_cpow_shift (Complex.ofReal_ne_zero.mpr ht₀.ne') ((1 / 4 : ℂ) - 1) s
    have h₂ := hasDerivAt_cpow_shift (Complex.ofReal_ne_zero.mpr ha.ne') (-(1 / 4 : ℂ) - 1) s
    have h := (h₁.mul h₂).mul_const (Complex.exp (-(R : ℂ) * (t : ℂ)))
    have hEq₁ (v : ℂ) : v + ((1 / 4 : ℂ) - 1) = v + 1 / 4 - 1 := by ring
    have hEq₂ (v : ℂ) : v + (-(1 / 4 : ℂ) - 1) = v - 1 / 4 - 1 := by ring
    simp only [Pi.mul_apply, hEq₁, hEq₂] at h
    unfold F' L F rayKernel
    convert h using 1 <;> ring
  have hDiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hU (Eventually.of_forall hFm) hFz hF'z hDom hMi hDeriv).2
  exact hDiff.differentiableAt.differentiableWithinAt

private theorem differentiableAt_Gamma_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gamma s := by
  refine Complex.differentiableAt_Gamma s (fun n h => ?_)
  have hRe := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.natCast_re] at hRe
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem analyticOnNhd_crossLeadingGammaFourierFactor :
    AnalyticOnNhd ℂ crossLeadingGammaFourierFactor {s : ℂ | (1 / 4 : ℝ) < s.re} := by
  apply DifferentiableOn.analyticOnNhd
  · intro s hs
    have hs₀ : (1 / 4 : ℝ) < s.re := hs
    have hp : 0 < (s + 1 / 4 : ℂ).re := by
      norm_num [Complex.add_re, Complex.div_ofNat_re]
      linarith
    have hm : 0 < (s - 1 / 4 : ℂ).re := by
      norm_num [Complex.sub_re, Complex.div_ofNat_re]
      linarith
    have hPlus : DifferentiableAt ℂ (fun z : ℂ => z + 1 / 4) s := by fun_prop
    have hMinus : DifferentiableAt ℂ (fun z : ℂ => z - 1 / 4) s := by fun_prop
    have hΓp := (differentiableAt_Gamma_of_re_pos hp).comp s hPlus
    have hΓm := (differentiableAt_Gamma_of_re_pos hm).comp s hMinus
    have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    have hP := hPlus.neg
    have hM := hMinus.neg
    have h₁ := hP.const_cpow (c := 2 * (Real.pi : ℂ)) (.inl hπ)
    have h₂ := hP.const_cpow (c := Complex.I) (.inl Complex.I_ne_zero)
    have h₃ := hM.const_cpow (c := 2 * (Real.pi : ℂ)) (.inl hπ)
    have h₄ := hM.const_cpow (c := -Complex.I) (.inl (neg_ne_zero.mpr Complex.I_ne_zero))
    exact (((h₁.mul h₂).mul hΓp).mul ((h₃.mul h₄).mul hΓm)).differentiableWithinAt
  · exact isOpen_lt continuous_const Complex.continuous_re

/-- On the right half-plane where both Gamma exponents have positive real part, the explicit
continuation of the initial leading Fourier transform is holomorphic. -/
theorem analyticOnNhd_crossLeadingFourierGammaValue {y : ℝ} (hy : 0 < y) :
    AnalyticOnNhd ℂ (fun s => crossLeadingFourierGammaValue s y) {s : ℂ | (1 / 4 : ℝ) < s.re} := by
  let D : Set ℂ := {s | (1 / 4 : ℝ) < s.re}
  have hOpen : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hν : 0 < oddZeroFrequency := by norm_num [oddZeroFrequency]
  have hR : 0 < 4 * Real.pi * y := by positivity
  have hRay := (differentiableOn_crossLeadingRay_parameter hν hR).analyticOnNhd hOpen
  let d : ℂ := Complex.exp (-(2 * (Real.pi : ℂ) * (y : ℂ) * (oddZeroFrequency : ℂ)))
  have hConst : AnalyticOnNhd ℂ (fun _ : ℂ => d) D := analyticOnNhd_const
  have hConv : AnalyticOnNhd ℂ (fun s => crossLeadingGammaConvolution s y (-oddZeroFrequency)) D := by
    have hEq : (fun s => crossLeadingGammaConvolution s y (-oddZeroFrequency)) =
        (fun s => d * crossLeadingRay (s - 1 / 4) (s + 1 / 4) oddZeroFrequency (4 * Real.pi * y)) := by
      funext s
      rw [crossLeadingGammaConvolution_at_negative_frequency]
      simp only [d, crossLeadingRay, Complex.ofReal_mul, Complex.ofReal_ofNat, neg_mul, mul_assoc]
    rw [hEq]
    exact hConst.mul hRay
  have hPow : AnalyticOnNhd ℂ (fun s : ℂ => (y : ℂ) ^ s) D := by
    apply DifferentiableOn.analyticOnNhd _ hOpen
    intro s _
    exact (differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).differentiableWithinAt
  have hFactor := analyticOnNhd_crossLeadingGammaFourierFactor
  have hFactorNe : ∀ s ∈ D, crossLeadingGammaFourierFactor s ≠ 0 :=
    fun s hs => crossLeadingGammaFourierFactor_ne_zero s hs
  exact (hPow.div hFactor hFactorNe).mul hConv


end
end ManuscriptAudit.Paper8OddCrossLeadingHolomorphic

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.Paper8OddCrossLeadingHolomorphic.differentiableOn_crossLeadingRay_parameter,
      ``ManuscriptAudit.Paper8OddCrossLeadingHolomorphic.analyticOnNhd_crossLeadingGammaFourierFactor,
      ``ManuscriptAudit.Paper8OddCrossLeadingHolomorphic.analyticOnNhd_crossLeadingFourierGammaValue] do
    let ax ← collectAxioms name
    let bad := ax.filter fun x => !allowed.contains x
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
