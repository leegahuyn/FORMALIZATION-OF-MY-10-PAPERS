import Lean.Util.CollectAxioms
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Sqrt

/-! Pull a spectral pole back through the manuscript's exact relation λ=(1-w²)/4. -/

namespace ManuscriptAudit.Paper8SpectralPoleTransfer

open Filter Set
open scoped Topology

noncomputable section

def shiftedMaassEnergy (w : ℂ) : ℂ := (1 - w ^ 2) / 4

theorem shiftedMaassEnergy_analyticAt (w : ℂ) : AnalyticAt ℂ shiftedMaassEnergy w := by
  unfold shiftedMaassEnergy
  fun_prop

theorem shiftedMaassEnergy_deriv (w : ℂ) : deriv shiftedMaassEnergy w = -w / 2 := by
  have h : HasDerivAt shiftedMaassEnergy (-w / 2) w := by
    have h' : HasDerivAt (fun t : ℂ => (1 - t ^ 2) / 4)
        ((0 - (2 : ℂ) * w ^ (2 - 1)) / 4) w :=
      ((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_pow 2 w)).div_const (4 : ℂ)
    have hD : (0 - (2 : ℂ) * w ^ (2 - 1)) / 4 = -w / 2 := by norm_num <;> ring
    rw [hD] at h'
    exact h'
  exact h.deriv

private theorem shiftedMaassEnergy_order_at_zero :
    analyticOrderAt (fun w => shiftedMaassEnergy w - shiftedMaassEnergy 0) 0 = 2 := by
  have h : AnalyticAt ℂ (fun w => shiftedMaassEnergy w - shiftedMaassEnergy 0) 0 :=
    (shiftedMaassEnergy_analyticAt 0).sub analyticAt_const
  have hO : analyticOrderAt (fun w => shiftedMaassEnergy w - shiftedMaassEnergy 0) 0 = (2 : ℕ) := by
    refine (h.analyticOrderAt_eq_natCast).2
      ⟨fun _ => (-1 / 4 : ℂ), analyticAt_const, by norm_num, Eventually.of_forall (fun w => ?_)⟩
    unfold shiftedMaassEnergy
    rw [smul_eq_mul]
    ring
  exact_mod_cast hO

theorem shiftedMaassEnergy_comp_simple_spectral_pole {F : ℂ → ℂ} {w : ℂ}
    (hM : MeromorphicAt F (shiftedMaassEnergy w))
    (hO : meromorphicOrderAt F (shiftedMaassEnergy w) = (-1 : ℤ)) :
    MeromorphicAt (F ∘ shiftedMaassEnergy) w ∧
      meromorphicOrderAt (F ∘ shiftedMaassEnergy) w = (if w = 0 then (-2 : ℤ) else -1) := by
  classical
  have hA := shiftedMaassEnergy_analyticAt w
  refine ⟨hM.comp_analyticAt hA, ?_⟩
  by_cases hw : w = 0
  · subst w
    have hNC : ¬ EventuallyConst shiftedMaassEnergy (𝓝 (0 : ℂ)) := by
      rw [eventuallyConst_iff_analyticOrderAt_sub_eq_top, shiftedMaassEnergy_order_at_zero]
      simp
    rw [if_pos rfl, hM.meromorphicOrderAt_comp (shiftedMaassEnergy_analyticAt 0) hNC, hO,
      shiftedMaassEnergy_order_at_zero]
    norm_num [ENat.map_coe] <;> first | rfl | decide
  · have hD : deriv shiftedMaassEnergy w ≠ 0 := by
      rw [shiftedMaassEnergy_deriv]
      exact div_ne_zero (neg_ne_zero.mpr hw) (by norm_num)
    rwa [if_neg hw, meromorphicOrderAt_comp_of_deriv_ne_zero hA hD]

theorem spectral_pole_preserved_by_analytic_factor_and_remainder {F A B : ℂ → ℂ} {w : ℂ}
    (hF : MeromorphicAt F w) (hPole : meromorphicOrderAt F w < 0)
    (hA : AnalyticAt ℂ A w) (hA₀ : A w ≠ 0) (hB : AnalyticAt ℂ B w) :
    MeromorphicAt (A * F + B) w ∧ meromorphicOrderAt (A * F + B) w = meromorphicOrderAt F w := by
  refine ⟨(hA.meromorphicAt.mul hF).add hB.meromorphicAt, ?_⟩
  have hEq : meromorphicOrderAt (A * F) w = meromorphicOrderAt F w :=
    meromorphicOrderAt_mul_of_ne_zero hA hA₀
  rw [meromorphicOrderAt_add_eq_left_of_lt hB.meromorphicAt, hEq]
  rw [hEq]
  exact hPole.trans_le hB.meromorphicOrderAt_nonneg

/-- The eigenvalue of the bounded graph resolvent at a given Maass Laplacian energy. -/
def variationalMaassParameter (energy : ℂ) : ℂ := (energy + 17 / 16)⁻¹

/-- The graph energy adds the covariant shift and the Hilbert-space norm term. -/
def variationalMaassEnergy (μ : ℂ) : ℂ := μ⁻¹ - 17 / 16

theorem variationalMaassParameter_energy (μ : ℂ) :
    variationalMaassParameter (variationalMaassEnergy μ) = μ := by
  have h : variationalMaassEnergy μ + 17 / 16 = μ⁻¹ := by
    unfold variationalMaassEnergy
    ring
  unfold variationalMaassParameter
  rw [h, inv_inv]

/-- The scalar weak resolvent expressed in the Cauchy spectral parameter. -/
def variationalCrossScalar (F : ℂ → ℂ) (pairing : ℂ) (μ : ℂ) : ℂ :=
  μ ^ 2 * F μ + -(μ * pairing)

theorem variationalCrossScalar_eigenvalue_term {μ ν : ℂ} (hμ : μ ≠ 0) (hν : μ - ν ≠ 0) :
    ν / (1 - μ⁻¹ * ν) = μ ^ 2 / (μ - ν) - μ := by
  have hDen : 1 - μ⁻¹ * ν = (μ - ν) / μ := by
    field_simp [hμ] <;> ring
  rw [hDen, div_div_eq_mul_div]
  field_simp [hν] <;> ring

theorem variationalCrossScalar_simple_pole {F : ℂ → ℂ} (pairing : ℂ) {μ : ℂ} (hμ : μ ≠ 0)
    (hF : MeromorphicAt F μ) (hPole : meromorphicOrderAt F μ = (-1 : ℤ)) :
    MeromorphicAt (variationalCrossScalar F pairing) μ ∧
      meromorphicOrderAt (variationalCrossScalar F pairing) μ = (-1 : ℤ) := by
  have hA : AnalyticAt ℂ (fun z : ℂ => z ^ 2) μ := by fun_prop
  have hB : AnalyticAt ℂ (fun z : ℂ => -(z * pairing)) μ := by fun_prop
  have hNeg : meromorphicOrderAt F μ < 0 := by
    rw [hPole]
    change ((-1 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ)
    exact WithTop.coe_lt_coe.mpr (by decide)
  obtain ⟨hM, hO⟩ := spectral_pole_preserved_by_analytic_factor_and_remainder
    hF hNeg hA (pow_ne_zero 2 hμ) hB
  exact ⟨hM, hO.trans hPole⟩

/-- Transfer the graph resolvent pole to the actual Maass energy variable. -/
theorem variationalCrossScalar_energy_simple_pole {F : ℂ → ℂ} (pairing : ℂ)
    {μ : ℂ} (hμ : μ ≠ 0) (hF : MeromorphicAt F μ)
    (hPole : meromorphicOrderAt F μ = (-1 : ℤ)) :
    MeromorphicAt (variationalCrossScalar F pairing ∘ variationalMaassParameter)
        (variationalMaassEnergy μ) ∧
      meromorphicOrderAt (variationalCrossScalar F pairing ∘ variationalMaassParameter)
        (variationalMaassEnergy μ) = (-1 : ℤ) := by
  obtain ⟨hM, hO⟩ := variationalCrossScalar_simple_pole pairing hμ hF hPole
  let energy := variationalMaassEnergy μ
  have hDen : energy + 17 / 16 ≠ 0 := by
    have hEq : energy + 17 / 16 = μ⁻¹ := by
      unfold energy variationalMaassEnergy
      ring
    rw [hEq]
    exact inv_ne_zero hμ
  have hA : AnalyticAt ℂ variationalMaassParameter energy := by
    unfold variationalMaassParameter
    have hShift : AnalyticAt ℂ (fun t : ℂ => t + 17 / 16) energy := by fun_prop
    exact hShift.inv hDen
  have hD : deriv variationalMaassParameter energy ≠ 0 := by
    have hShift : HasDerivAt (fun t : ℂ => t + 17 / 16) 1 energy :=
      (hasDerivAt_id energy).add_const (17 / 16)
    have hInv : HasDerivAt (fun z : ℂ => z⁻¹) (-((energy + 17 / 16) ^ 2)⁻¹)
        (energy + 17 / 16) := hasDerivAt_inv hDen
    have hDeriv := (hInv.comp energy hShift).deriv
    simp only [mul_one] at hDeriv
    change deriv (fun t : ℂ => (t + 17 / 16)⁻¹) energy = -((energy + 17 / 16) ^ 2)⁻¹ at hDeriv
    rw [show deriv variationalMaassParameter energy = -((energy + 17 / 16) ^ 2)⁻¹ from hDeriv]
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hDen))
  change MeromorphicAt (variationalCrossScalar F pairing ∘ variationalMaassParameter) energy ∧
    meromorphicOrderAt (variationalCrossScalar F pairing ∘ variationalMaassParameter) energy = _
  have hParam : variationalMaassParameter energy = μ := variationalMaassParameter_energy μ
  have hMP : MeromorphicAt (variationalCrossScalar F pairing) (variationalMaassParameter energy) := by
    rwa [hParam]
  refine ⟨hMP.comp_analyticAt hA, ?_⟩
  rwa [meromorphicOrderAt_comp_of_deriv_ne_zero hA hD, hParam]

theorem variationalCrossScalar_maass_pole {F : ℂ → ℂ} (pairing : ℂ) {μ w : ℂ}
    (hμ : μ ≠ 0) (hF : MeromorphicAt F μ) (hPole : meromorphicOrderAt F μ = (-1 : ℤ))
    (hEnergy : shiftedMaassEnergy w = variationalMaassEnergy μ) :
    MeromorphicAt
        ((variationalCrossScalar F pairing ∘ variationalMaassParameter) ∘ shiftedMaassEnergy) w ∧
      meromorphicOrderAt
        ((variationalCrossScalar F pairing ∘ variationalMaassParameter) ∘ shiftedMaassEnergy) w =
        (if w = 0 then (-2 : ℤ) else -1) := by
  obtain ⟨hM, hO⟩ := variationalCrossScalar_energy_simple_pole pairing hμ hF hPole
  exact shiftedMaassEnergy_comp_simple_spectral_pole (by rwa [hEnergy]) (by rwa [hEnergy])

theorem exists_shiftedMaassEnergy_of_real_above_eta_threshold {energy : ℝ} (hEnergy : (3 / 16 : ℝ) < energy) :
    ∃ w : ℂ, shiftedMaassEnergy w = (energy : ℂ) ∧ 0 ≤ w.re ∧ w.re < 1 / 2 := by
  by_cases h : energy ≤ 1 / 4
  · have hArg : 0 ≤ 1 - 4 * energy := by linarith
    let r := Real.sqrt (1 - 4 * energy)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hSq : r ^ 2 = 1 - 4 * energy := Real.sq_sqrt hArg
    refine ⟨(r : ℂ), ?_, ?_, ?_⟩
    · unfold shiftedMaassEnergy
      rw [← Complex.ofReal_pow, hSq]
      push_cast <;> ring
    · rwa [Complex.ofReal_re]
    · rw [Complex.ofReal_re]
      have hS : r ^ 2 < (1 / 2 : ℝ) ^ 2 := by rw [hSq]; linarith
      simpa only [abs_of_nonneg hr, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using sq_lt_sq.mp hS
  · have hArg : 0 ≤ 4 * energy - 1 := by linarith [lt_of_not_ge h]
    let r := Real.sqrt (4 * energy - 1)
    have hSq : r ^ 2 = 4 * energy - 1 := Real.sq_sqrt hArg
    refine ⟨(r : ℂ) * Complex.I, ?_, ?_, ?_⟩
    · unfold shiftedMaassEnergy
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hSq]
      push_cast
      ring
    · norm_num [Complex.mul_re]
    · norm_num [Complex.mul_re]

end
end ManuscriptAudit.Paper8SpectralPoleTransfer

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.Paper8SpectralPoleTransfer.shiftedMaassEnergy_comp_simple_spectral_pole,
      ``ManuscriptAudit.Paper8SpectralPoleTransfer.spectral_pole_preserved_by_analytic_factor_and_remainder,
      ``ManuscriptAudit.Paper8SpectralPoleTransfer.exists_shiftedMaassEnergy_of_real_above_eta_threshold,
      ``ManuscriptAudit.Paper8SpectralPoleTransfer.variationalMaassParameter_energy,
      ``ManuscriptAudit.Paper8SpectralPoleTransfer.variationalCrossScalar_eigenvalue_term,
      ``ManuscriptAudit.Paper8SpectralPoleTransfer.variationalCrossScalar_simple_pole,
      ``ManuscriptAudit.Paper8SpectralPoleTransfer.variationalCrossScalar_energy_simple_pole,
      ``ManuscriptAudit.Paper8SpectralPoleTransfer.variationalCrossScalar_maass_pole] do
    let ax ← collectAxioms name
    let bad := ax.filter fun x => !allowed.contains x
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
