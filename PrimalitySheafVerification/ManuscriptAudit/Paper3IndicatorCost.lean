import Lean.Util.CollectAxioms
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorization.Basic

/-! Paper 3, physical pp. 80–81. The unweighted number of local
unit steps has the stated logarithmic upper bound. Its exact excess
in that bound is a sum of nonnegative prime-dependent terms. -/

namespace ManuscriptAudit.Paper3IndicatorCost

open scoped BigOperators

noncomputable section

/-- The indicator complexity is the primewise weighted sum printed in the
manuscript and used by the original arithmetic core. -/
def indicator (M N : ℕ) : ℝ :=
  ∑ q ∈ N.primeFactors, (min (M.factorization q) (N.factorization q) : ℝ) * Real.log q

private theorem gcd_eq_prod (M N : ℕ) (hM : M ≠ 0) (hN : N ≠ 0) :
    Nat.gcd M N = ∏ q ∈ N.primeFactors, q ^ min (M.factorization q) (N.factorization q) := by
  classical
  have hg : Nat.gcd M N ≠ 0 := Nat.gcd_ne_zero_left hM
  have hs : (Nat.gcd M N).primeFactors ⊆ N.primeFactors := by
    change (Nat.gcd M N).factorization.support ⊆ N.factorization.support
    rw [Nat.factorization_gcd hM hN]
    exact Finsupp.support_mono inf_le_right
  have hp : Nat.gcd M N = ∏ q ∈ N.primeFactors, q ^ (Nat.gcd M N).factorization q := by
    calc
      _ = ∏ q ∈ (Nat.gcd M N).primeFactors, q ^ (Nat.gcd M N).factorization q :=
        Nat.prod_primeFactors_pow_factorization hg
      _ = _ := by
        apply Finset.prod_subset hs
        intro q _ h
        have hz : (Nat.gcd M N).factorization q = 0 := Finsupp.notMem_support_iff.mp h
        rw [hz, pow_zero]
  simpa only [Nat.factorization_gcd hM hN, Finsupp.inf_apply] using hp

/-- Exponentiating the weighted sum gives the actual common modulus. -/
theorem exp_indicator_eq_gcd {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0) :
    Real.exp (indicator M N) = (Nat.gcd M N : ℝ) := by
  symm
  rw [indicator, Real.exp_sum, gcd_eq_prod M N hM hN, Nat.cast_prod]
  refine Finset.prod_congr rfl (fun q hq => ?_)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hq).1.pos
  rw [Nat.cast_pow, ← Nat.cast_min, ← Real.log_pow, Real.exp_log (by positivity)]

/-- Divisor refinement can only increase the indicator complexity. -/
theorem indicator_mono {M N' N : ℕ} (hN : N ≠ 0) (hdvd : N' ∣ N) :
    indicator M N' ≤ indicator M N := by
  have hN' : N' ≠ 0 := fun h => hN (by simpa [h] using hdvd)
  have hle : N'.factorization ≤ N.factorization := (Nat.factorization_le_iff_dvd hN' hN).mpr hdvd
  calc
    indicator M N' ≤ ∑ q ∈ N'.primeFactors,
        (min (M.factorization q) (N.factorization q) : ℝ) * Real.log q := by
      apply Finset.sum_le_sum
      intro q hq
      have hlog : (0 : ℝ) ≤ Real.log q :=
        Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hq).1.one_lt.le)
      apply mul_le_mul_of_nonneg_right _ hlog
      exact min_le_min le_rfl (by exact_mod_cast hle q)
    _ ≤ indicator M N := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Nat.primeFactors_mono hdvd hN)
      intro q hq _
      have hlog : (0 : ℝ) ≤ Real.log q :=
        Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hq).1.one_lt.le)
      exact mul_nonneg (by positivity) hlog

/-- Coprime CRT factors contribute additively to the indicator. -/
theorem indicator_coprime_add {M N1 N2 : ℕ} (hN1 : N1 ≠ 0) (hN2 : N2 ≠ 0)
    (h : Nat.Coprime N1 N2) :
    indicator M (N1 * N2) = indicator M N1 + indicator M N2 := by
  have hco : Nat.gcd N1 N2 = 1 := h
  unfold indicator
  rw [Nat.primeFactors_mul hN1 hN2, Finset.sum_union h.disjoint_primeFactors]
  congr 1
  · refine Finset.sum_congr rfl (fun q hq => ?_)
    have hq2 : N2.factorization q = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      exact Or.inr (Or.inl (fun hd => (Nat.mem_primeFactors.mp hq).1.ne_one
        (Nat.dvd_one.mp (hco ▸ Nat.dvd_gcd (Nat.mem_primeFactors.mp hq).2.1 hd))))
    rw [Nat.factorization_mul hN1 hN2]
    simp [hq2]
  · refine Finset.sum_congr rfl (fun q hq => ?_)
    have hq1 : N1.factorization q = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      exact Or.inr (Or.inl (fun hd => (Nat.mem_primeFactors.mp hq).1.ne_one
        (Nat.dvd_one.mp (hco ▸ Nat.dvd_gcd hd (Nat.mem_primeFactors.mp hq).2.1))))
    rw [Nat.factorization_mul hN1 hN2]
    simp [hq1]

/-- Unit steps obtained by adding the local thicknesses. -/
def steps (M N : ℕ) : ℝ :=
  ∑ q ∈ N.primeFactors, (min (M.factorization q) (N.factorization q) : ℝ)

/-- The indicator complexity is the logarithm of the true overlap size. -/
theorem indicator_eq_log_gcd {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0) :
    indicator M N = Real.log (Nat.gcd M N) := by
  rw [← exp_indicator_eq_gcd hM hN, Real.log_exp]

/-- The stated affine-cost estimate uses this upper bound on the exact
unweighted unit count. -/
theorem steps_le_log_bound (M N : ℕ) : steps M N ≤ indicator M N / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num)), mul_comm, steps, indicator, Finset.mul_sum]
  refine Finset.sum_le_sum (fun q hq => ?_)
  have hp := (Nat.mem_primeFactors.mp hq).1
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
  have hLog : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
  rw [mul_comm (Real.log 2)]
  exact mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg _)

/-- An affine cost model bounded by the unit count inherits the logarithmic bound. -/
theorem cost_affine_bound {M N : ℕ} (cost C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁)
    (hcost : cost ≤ C₁ * steps M N + C₂) :
    cost ≤ C₁ * (indicator M N / Real.log 2) + C₂ :=
  hcost.trans (add_le_add_right (mul_le_mul_of_nonneg_left (steps_le_log_bound M N) hC₁) C₂)

theorem indicator_excess_eq_sum (M N : ℕ) :
    indicator M N - Real.log 2 * steps M N =
      ∑ q ∈ N.primeFactors,
        (min (M.factorization q) (N.factorization q) : ℝ) * (Real.log q - Real.log 2) := by
  rw [indicator, steps, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- Equality in the unit-count estimate holds exactly when the positive
thicknesses are concentrated at prime two. -/
theorem steps_eq_log_bound_iff (M N : ℕ) :
    steps M N = indicator M N / Real.log 2 ↔
      ∀ q ∈ N.primeFactors, q ≠ 2 → min (M.factorization q) (N.factorization q) = 0 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hZero : steps M N = indicator M N / Real.log 2 ↔
      indicator M N - Real.log 2 * steps M N = 0 := by
    constructor
    · intro h
      apply sub_eq_zero.mpr
      exact ((eq_div_iff h2.ne').mp h).symm.trans (mul_comm _ _)
    · intro h
      exact (eq_div_iff h2.ne').mpr ((mul_comm _ _).trans (sub_eq_zero.mp h).symm)
  rw [hZero, indicator_excess_eq_sum]
  let excess (q : ℕ) : ℝ :=
    (min (M.factorization q) (N.factorization q) : ℝ) * (Real.log q - Real.log 2)
  have hNonneg (q : ℕ) (hq : q ∈ N.primeFactors) : 0 ≤ excess q := by
    have hp := (Nat.mem_primeFactors.mp hq).1
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Real.log_le_log (by norm_num) hq2))
  change (∑ q ∈ N.primeFactors, excess q) = 0 ↔ _
  constructor
  · intro hSum q hq hNe
    have hLe : excess q ≤ ∑ j ∈ N.primeFactors, excess j :=
      Finset.single_le_sum (fun j hj => hNonneg j hj) hq
    rw [hSum] at hLe
    have hZeroTerm : excess q = 0 := le_antisymm hLe (hNonneg q hq)
    have hp := (Nat.mem_primeFactors.mp hq).1
    have hq2 : (2 : ℝ) < q := by
      exact_mod_cast lt_of_le_of_ne hp.two_le hNe.symm
    have hPos : 0 < Real.log q - Real.log 2 :=
      sub_pos.mpr (Real.log_lt_log (by norm_num) hq2)
    rcases mul_eq_zero.mp hZeroTerm with hz | hz
    · exact_mod_cast hz
    · exact (hPos.ne' hz).elim
  · intro h
    apply Finset.sum_eq_zero
    intro q hq
    by_cases hq2 : q = 2
    · subst q
      simp [excess]
    · simp [excess, h q hq hq2]

end
end ManuscriptAudit.Paper3IndicatorCost

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ManuscriptAudit.Paper3IndicatorCost.exp_indicator_eq_gcd,
      ``ManuscriptAudit.Paper3IndicatorCost.indicator_mono,
      ``ManuscriptAudit.Paper3IndicatorCost.indicator_coprime_add,
      ``ManuscriptAudit.Paper3IndicatorCost.cost_affine_bound,
      ``ManuscriptAudit.Paper3IndicatorCost.indicator_eq_log_gcd,
      ``ManuscriptAudit.Paper3IndicatorCost.steps_le_log_bound,
      ``ManuscriptAudit.Paper3IndicatorCost.indicator_excess_eq_sum,
      ``ManuscriptAudit.Paper3IndicatorCost.steps_eq_log_bound_iff] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun a ↦ !allowed.contains a
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"