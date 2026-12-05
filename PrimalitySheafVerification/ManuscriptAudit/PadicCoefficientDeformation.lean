import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.PadicCoefficientTransfer

/-!
# Changes of the scaling parameter in the printed p-adic hypothesis

This isolates the effect of changing the common factor M while retaining the
factorial gcd, the coefficient sequence, and the normalization Y. The norm
form of the hypothesis accommodates vanishing coefficients.
-/

namespace ManuscriptAudit.PadicCoefficientDeformation

open PadicCoefficientTransfer PadicLogNonzero Spt1.PadicLog
open scoped BigOperators

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- The manuscript's threshold on all the normalized coefficients. -/
def coefficientThreshold (m : ℕ) (M Y : ℚ_[p]) (S : ℕ → ℚ_[p]) (n k : ℕ) : Prop :=
  ∀ j < n, ‖coefficient m M S j / Y‖ ≤ ‖(p : ℚ_[p]) ^ k‖

theorem coefficientThreshold_iff_printed_norm (m : ℕ) (M Y : ℚ_[p])
    (S : ℕ → ℚ_[p]) (n k : ℕ) :
    coefficientThreshold m M Y S n k ↔
      ∀ j < n, ‖M * S j / ((Nat.gcd j.factorial m : ℚ_[p]) * Y)‖ ≤
        (p : ℝ) ^ (-(k : ℤ)) := by
  have hNorm : ‖(p : ℚ_[p]) ^ k‖ = (p : ℝ) ^ (-(k : ℤ)) := by
    simpa only [zpow_natCast] using Padic.norm_p_zpow (p := p) (k : ℤ)
  simp only [coefficientThreshold, coefficient_div_eq_printed, hNorm]

private theorem coefficient_scale (m : ℕ) (c M Y : ℚ_[p]) (S : ℕ → ℚ_[p]) (j : ℕ) :
    coefficient m (c * M) S j / Y = c * (coefficient m M S j / Y) := by
  simp only [coefficient, div_eq_mul_inv, mul_assoc]

private theorem coefficient_add (m : ℕ) (M N Y : ℚ_[p]) (S : ℕ → ℚ_[p]) (j : ℕ) :
    coefficient m (M + N) S j / Y =
      coefficient m M S j / Y + coefficient m N S j / Y := by
  simp only [coefficient, div_eq_mul_inv, add_mul]

/-- Integral p-adic scaling preserves any precision already attained. -/
theorem coefficientThreshold_scale_of_norm_le_one {m n k : ℕ} {c M Y : ℚ_[p]}
    {S : ℕ → ℚ_[p]} (hc : ‖c‖ ≤ 1) (hM : coefficientThreshold m M Y S n k) :
    coefficientThreshold m (c * M) Y S n k := by
  intro j hj
  rw [coefficient_scale, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hM j hj)

/-- Scaling M by a p-adic unit preserves the threshold in both directions. -/
theorem coefficientThreshold_scale_unit_iff {m n k : ℕ} {c M Y : ℚ_[p]}
    {S : ℕ → ℚ_[p]} (hc : ‖c‖ = 1) :
    coefficientThreshold m (c * M) Y S n k ↔ coefficientThreshold m M Y S n k := by
  simp only [coefficientThreshold, coefficient_scale, norm_mul, hc, one_mul]

/-- Multiplying M by p^r shifts the exact admissible precision by r. -/
theorem coefficientThreshold_scale_prime_pow_iff (m n k r : ℕ) (M Y : ℚ_[p])
    (S : ℕ → ℚ_[p]) :
    coefficientThreshold m ((p : ℚ_[p]) ^ r * M) Y S n (r + k) ↔
      coefficientThreshold m M Y S n k := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hPos : 0 < ‖(p : ℚ_[p]) ^ r‖ := norm_pos_iff.mpr (pow_ne_zero _ hp)
  constructor
  · intro h j hj
    have hTerm := h j hj
    rw [coefficient_scale, norm_mul, pow_add, norm_mul] at hTerm
    exact (mul_le_mul_iff_right₀ hPos).mp hTerm
  · intro h j hj
    rw [coefficient_scale, norm_mul, pow_add, norm_mul]
    exact mul_le_mul_of_nonneg_left (h j hj) hPos.le

/-- A perturbation of M inside the same coefficient ball preserves the gate. -/
theorem coefficientThreshold_add_iff {m n k : ℕ} {M N Y : ℚ_[p]} {S : ℕ → ℚ_[p]}
    (hN : coefficientThreshold m N Y S n k) :
    coefficientThreshold m (M + N) Y S n k ↔ coefficientThreshold m M Y S n k := by
  have hAdd : ∀ {A B : ℚ_[p]}, coefficientThreshold m A Y S n k →
      coefficientThreshold m B Y S n k → coefficientThreshold m (A + B) Y S n k := by
    intro A B hA hB j hj
    rw [coefficient_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA j hj) (hB j hj))
  have hNeg := coefficientThreshold_scale_unit_iff (m := m) (n := n) (k := k)
    (M := N) (Y := Y) (S := S) (c := (-1 : ℚ_[p])) (by simp)
  have hNneg : coefficientThreshold m (-N) Y S n k := by
    simpa only [neg_one_mul] using hNeg.mpr hN
  exact ⟨fun h ↦ by simpa only [add_neg_cancel_right] using hAdd h hNneg, fun h ↦ hAdd h hN⟩

/-- After scaling M by p^r, the same expansion hypothesis for the new
coefficient sequence gives the improved linear and odd-prime quadratic
bounds at precision r + k. -/
theorem scaled_coefficient_log_bounds (n q m k r : ℕ) (hk : 1 ≤ k)
    {A X M : ℚ_[p]} (hA : A ≠ 0) (a : ℕ → ℤ) (S : ℕ → ℚ_[p])
    (hExp : A ^ q = X + ∑ j ∈ Finset.range n,
      (a j : ℚ_[p]) * coefficient m ((p : ℚ_[p]) ^ r * M) S j)
    (hThreshold : coefficientThreshold m M (A ^ q) S n k) :
    let W := ∑ j ∈ Finset.range n, (a j : ℚ_[p]) *
      (coefficient m ((p : ℚ_[p]) ^ r * M) S j / A ^ q)
    let D := padicLog p X - (q : ℚ_[p]) * padicLog p A
    ‖D‖ ≤ (p : ℝ) ^ (-((r + k : ℕ) : ℤ)) ∧
      (3 ≤ p → ‖D + W‖ ≤ (p : ℝ) ^ (-(2 * ((r + k : ℕ) : ℤ)))) := by
  have hK : 1 ≤ r + k := hk.trans (Nat.le_add_left _ _)
  have hScaled := (coefficientThreshold_scale_prime_pow_iff m n k r M (A ^ q) S).mpr hThreshold
  have hNorm : ‖(p : ℚ_[p]) ^ (r + k)‖ = (p : ℝ) ^ (-((r + k : ℕ) : ℤ)) := by
    simpa only [zpow_natCast] using Padic.norm_p_zpow (p := p) ((r + k : ℕ) : ℤ)
  have hCoefficients : ∀ j < n, ‖coefficient m ((p : ℚ_[p]) ^ r * M) S j / A ^ q‖ ≤
      (p : ℝ) ^ (-((r + k : ℕ) : ℤ)) := by
    simpa only [coefficientThreshold, hNorm] using hScaled
  have hLog := paper1_coefficient_transfer n q m (r + k) hK hA a S hExp hCoefficients
  dsimp only at hLog ⊢
  exact ⟨hLog.2.2.1, hLog.2.2.2.2⟩

end

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``coefficientThreshold_iff_printed_norm, ``coefficientThreshold_scale_of_norm_le_one,
      ``coefficientThreshold_scale_unit_iff, ``coefficientThreshold_scale_prime_pow_iff,
      ``coefficientThreshold_add_iff, ``scaled_coefficient_log_bounds] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"

end ManuscriptAudit.PadicCoefficientDeformation
