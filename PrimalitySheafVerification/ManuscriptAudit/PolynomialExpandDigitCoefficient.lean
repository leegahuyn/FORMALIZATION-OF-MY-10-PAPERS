import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms
import Mathlib.Algebra.Polynomial.Expand

/-! If the first factor is small enough, only its top base-`p` digit
can contribute to the coefficient with remainder `p - 1`. -/

namespace ManuscriptAudit.PolynomialExpandDigitCoefficient

open Polynomial

variable {R : Type*} [CommSemiring R] {p : ℕ}

/-- At degree `p - 1 + p * k`, exactly one pair of degrees contributes
to the ordinary convolution with the expanded second factor. -/
theorem coeff_mul_expand_lastDigit (hp : 0 < p) (f g : R[X])
    (hf : f.natDegree < 2 * p - 1) (k : ℕ) :
    (f * expand R p g).coeff (p - 1 + p * k) = f.coeff (p - 1) * g.coeff k := by
  rw [coeff_mul, Finset.sum_eq_single (p - 1, p * k), coeff_expand_mul' hp]
  · rintro ⟨i, j⟩ hij hne
    change f.coeff i * (expand R p g).coeff j = 0
    by_cases hj : p ∣ j
    · by_cases hi : i ≤ f.natDegree
      · have hsum : i + j = p - 1 + p * k := Finset.mem_antidiagonal.mp hij
        have hjmod : j % p = 0 := Nat.mod_eq_zero_of_dvd hj
        have hkmod : (p * k) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right p k)
        have hrem : i % p = p - 1 := by
          have h := congrArg (fun x : ℕ ↦ x % p) hsum
          change (i + j) % p = (p - 1 + p * k) % p at h
          rw [Nat.add_mod i j p, Nat.add_mod (p - 1) (p * k) p] at h
          simpa only [hjmod, hkmod, add_zero, Nat.mod_mod,
            Nat.mod_eq_of_lt (show p - 1 < p by omega)] using h
        have hdiv := Nat.mod_add_div i p
        rw [hrem] at hdiv
        have hquot : i / p = 0 := by
          by_contra h
          have hle := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero h)
          rw [Nat.mul_one] at hle
          omega
        rw [hquot, mul_zero, add_zero] at hdiv
        have his : i = p - 1 := hdiv.symm
        rw [his] at hsum
        have hj' : j = p * k := Nat.add_left_cancel hsum
        exact (hne (Prod.ext hdiv.symm hj')).elim
      · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi), zero_mul]
    · rw [coeff_expand hp, if_neg hj, mul_zero]
  · intro h
    exact (h (Finset.mem_antidiagonal.mpr rfl)).elim

end ManuscriptAudit.PolynomialExpandDigitCoefficient

open Lean Elab Command in
run_cmd do
  let name := ``ManuscriptAudit.PolynomialExpandDigitCoefficient.coeff_mul_expand_lastDigit
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let dependencies ← collectAxioms name
  let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
  unless unexpected.isEmpty do
    throwError m!"{name} depends on unexpected axioms {unexpected}"
  logInfo m!"{name} uses {dependencies}"
