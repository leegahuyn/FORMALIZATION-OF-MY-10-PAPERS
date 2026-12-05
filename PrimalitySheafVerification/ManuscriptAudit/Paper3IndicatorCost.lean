import Lean.Util.CollectAxioms
import PrimalitySheafVerification.Spt3

/-! Paper 3, physical pp. 80–81. The unweighted number of local
unit steps has the stated logarithmic upper bound. Its exact excess
in that bound is a sum of nonnegative prime-dependent terms. -/

namespace ManuscriptAudit.Paper3IndicatorCost

open scoped BigOperators

noncomputable section

/-- Unit steps obtained by adding the local thicknesses. -/
def steps (M N : ℕ) : ℝ :=
  ∑ q ∈ N.primeFactors, (min (M.factorization q) (N.factorization q) : ℝ)

/-- The indicator complexity is the logarithm of the true overlap size. -/
theorem indicator_eq_log_gcd {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0) :
    Spt3.IC M N = Real.log (Nat.gcd M N) := by
  rw [Spt3.card_Tor_eq_exp_IC hM hN, Real.log_exp]

/-- The stated affine-cost estimate uses this upper bound on the exact
unweighted unit count. -/
theorem steps_le_log_bound (M N : ℕ) : steps M N ≤ Spt3.IC M N / Real.log 2 :=
  Spt3.sum_min_le_IC_div_log2 M N

theorem indicator_excess_eq_sum (M N : ℕ) :
    Spt3.IC M N - Real.log 2 * steps M N =
      ∑ q ∈ N.primeFactors,
        (min (M.factorization q) (N.factorization q) : ℝ) * (Real.log q - Real.log 2) := by
  rw [Spt3.IC, steps, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- Equality in the unit-count estimate holds exactly when the positive
thicknesses are concentrated at prime two. -/
theorem steps_eq_log_bound_iff (M N : ℕ) :
    steps M N = Spt3.IC M N / Real.log 2 ↔
      ∀ q ∈ N.primeFactors, q ≠ 2 → min (M.factorization q) (N.factorization q) = 0 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hZero : steps M N = Spt3.IC M N / Real.log 2 ↔
      Spt3.IC M N - Real.log 2 * steps M N = 0 := by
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
  for name in [``Spt3.IC_mono, ``Spt3.IC_coprime_add, ``Spt3.cost_affine_bound,
      ``ManuscriptAudit.Paper3IndicatorCost.indicator_eq_log_gcd,
      ``ManuscriptAudit.Paper3IndicatorCost.steps_le_log_bound,
      ``ManuscriptAudit.Paper3IndicatorCost.indicator_excess_eq_sum,
      ``ManuscriptAudit.Paper3IndicatorCost.steps_eq_log_bound_iff] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun a ↦ !allowed.contains a
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"
