import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.PadicCoefficientDeformation

/-! Sharp boundary witnesses for the p-adic coefficient threshold in the printed
hypothesis. The coefficient family has one term and keeps the actual factorial gcd. -/

namespace ManuscriptAudit.PadicCoefficientSharpThreshold

open PadicCoefficientDeformation PadicCoefficientTransfer

noncomputable section

variable {p : ℕ} [Fact p.Prime]

private theorem singleton_threshold (M : ℚ_[p]) (k : ℕ) :
    coefficientThreshold 1 M 1 (fun _ ↦ 1) 1 k ↔ ‖M‖ ≤ ‖(p : ℚ_[p]) ^ k‖ := by
  constructor
  · intro h
    simpa [coefficient] using h 0 (by decide)
  · intro h j hj
    have hj0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    simpa [coefficient] using h

private theorem prime_norm_lt_one : ‖(p : ℚ_[p])‖ < 1 := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hNorm : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
    simpa only [zpow_one, zpow_neg] using Padic.norm_p_zpow (p := p) (1 : ℤ)
  rw [hNorm]
  exact inv_lt_one_of_one_lt₀ hp

private theorem prime_pow_norm_pos (k : ℕ) : 0 < ‖(p : ℚ_[p]) ^ k‖ := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact norm_pos_iff.mpr (pow_ne_zero _ hp)

/-- Every precision threshold has a one-term witness that fails at the next threshold. -/
theorem coefficientThreshold_power_sharp (k : ℕ) :
    coefficientThreshold 1 ((p : ℚ_[p]) ^ k) 1 (fun _ ↦ 1) 1 k ∧
      ¬ coefficientThreshold 1 ((p : ℚ_[p]) ^ k) 1 (fun _ ↦ 1) 1 (k + 1) := by
  refine ⟨(singleton_threshold _ _).mpr le_rfl, ?_⟩
  intro h
  have hlt := mul_lt_mul_of_pos_left (prime_norm_lt_one (p := p))
    (prime_pow_norm_pos (p := p) k)
  have hStrict : ‖(p : ℚ_[p]) ^ (k + 1)‖ < ‖(p : ℚ_[p]) ^ k‖ := by
    simpa only [pow_succ, norm_mul, mul_one] using hlt
  exact (not_lt_of_ge ((singleton_threshold _ _).mp h)) hStrict

/-- A scalar of norm greater than one destroys the same boundary witness
at each precision level. -/
theorem coefficientThreshold_scale_above_one_fails (c : ℚ_[p]) (hc : 1 < ‖c‖) (k : ℕ) :
    ¬ coefficientThreshold 1 (c * (p : ℚ_[p]) ^ k) 1 (fun _ ↦ 1) 1 k := by
  intro h
  have hLe := (singleton_threshold _ _).mp h
  rw [norm_mul] at hLe
  have hlt := mul_lt_mul_of_pos_right hc (prime_pow_norm_pos (p := p) k)
  rw [one_mul] at hlt
  exact (not_lt_of_ge hLe) hlt

/-- A scalar preserves the printed threshold for every literal coefficient family
exactly when its p-adic norm is at most one. -/
theorem coefficientThreshold_scale_preserves_all_iff (c : ℚ_[p]) :
    (∀ (m n k : ℕ) (M Y : ℚ_[p]) (S : ℕ → ℚ_[p]),
      coefficientThreshold m M Y S n k → coefficientThreshold m (c * M) Y S n k) ↔
      ‖c‖ ≤ 1 := by
  constructor
  · intro h
    by_contra hc
    exact coefficientThreshold_scale_above_one_fails c (lt_of_not_ge hc) 0
      (h 1 1 0 ((p : ℚ_[p]) ^ 0) 1 (fun _ ↦ 1) (coefficientThreshold_power_sharp (p := p) 0).1)
  · intro hc m n k M Y S h
    exact coefficientThreshold_scale_of_norm_le_one hc h

/-- Universal invariance in both directions holds exactly for p-adic units. -/
theorem coefficientThreshold_scale_invariant_all_iff (c : ℚ_[p]) :
    (∀ (m n k : ℕ) (M Y : ℚ_[p]) (S : ℕ → ℚ_[p]),
      coefficientThreshold m (c * M) Y S n k ↔ coefficientThreshold m M Y S n k) ↔
      ‖c‖ = 1 := by
  constructor
  · intro h
    have hUpper : ‖c‖ ≤ 1 := (coefficientThreshold_scale_preserves_all_iff c).mp
      (fun m n k M Y S hM ↦ (h m n k M Y S).mpr hM)
    have hLower : 1 ≤ ‖c‖ := by
      by_contra hNot
      have hSmall : ‖c‖ < 1 := lt_of_not_ge hNot
      by_cases hZero : c = 0
      · have hScaled : coefficientThreshold 1 (c * 1) 1 (fun _ ↦ 1) 1 1 :=
          (singleton_threshold _ _).mpr (by simp [hZero])
        have hBound := (singleton_threshold _ _).mp ((h 1 1 1 1 1 (fun _ ↦ 1)).mp hScaled)
        simp only [norm_one, pow_one] at hBound
        exact (not_le_of_gt (prime_norm_lt_one (p := p))) hBound
      · have hScaled : coefficientThreshold 1 (c * c⁻¹) 1 (fun _ ↦ 1) 1 0 := by
          rw [mul_inv_cancel₀ hZero]
          exact (singleton_threshold _ _).mpr (by simp)
        have hBound := (singleton_threshold _ _).mp
          ((h 1 1 0 c⁻¹ 1 (fun _ ↦ 1)).mp hScaled)
        simp only [pow_zero, norm_one] at hBound
        have hLarge : 1 < ‖c⁻¹‖ := by
          rw [norm_inv]
          exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hZero, hSmall⟩
        exact (not_le_of_gt hLarge) hBound
    exact le_antisymm hUpper hLower
  · intro hc m n k M Y S
    exact coefficientThreshold_scale_unit_iff hc

end

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``coefficientThreshold_power_sharp, ``coefficientThreshold_scale_above_one_fails,
      ``coefficientThreshold_scale_preserves_all_iff,
      ``coefficientThreshold_scale_invariant_all_iff] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"

end ManuscriptAudit.PadicCoefficientSharpThreshold
