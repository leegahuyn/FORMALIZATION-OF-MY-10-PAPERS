import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import PrimalitySheafVerification.ManuscriptAudit.PolynomialExpandDigitCoefficient

/-! The actual Hasse coefficient of any polynomial of degree at most
three over an odd prime field raises to the extension degree. -/

namespace ManuscriptAudit.PrimeFieldCubicHassePower

open Polynomial
open PolynomialExpandDigitCoefficient (coeff_mul_expand_lastDigit)

private theorem pow_sub_one_succ {p : ℕ} (hp : 0 < p) (r : ℕ) :
    p ^ (r + 1) - 1 = p - 1 + p * (p ^ r - 1) := by
  have hle : p ≤ p * p ^ r := by
    simpa only [mul_one] using Nat.mul_le_mul_left p (show 1 ≤ p ^ r from pow_pos hp r)
  rw [pow_succ', Nat.mul_sub, Nat.mul_one]
  omega

private theorem half_pow_sub_one_succ {p : ℕ} (hp : Odd p) (hpos : 0 < p) (r : ℕ) :
    (p ^ (r + 1) - 1) / 2 = (p - 1) / 2 + p * ((p ^ r - 1) / 2) := by
  have hp₂ : p % 2 = 1 := Nat.odd_iff.mp hp
  have hq₂ : p ^ r % 2 = 1 := Nat.odd_iff.mp (hp.pow (n := r))
  have hpHalf : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hqHalf : p ^ r - 1 = 2 * ((p ^ r - 1) / 2) := by omega
  have h : p ^ (r + 1) - 1 = 2 * ((p - 1) / 2 + p * ((p ^ r - 1) / 2)) := by
    calc
      _ = p - 1 + p * (p ^ r - 1) := pow_sub_one_succ hpos r
      _ = 2 * ((p - 1) / 2) + p * (2 * ((p ^ r - 1) / 2)) :=
        congrArg₂ (fun a b : ℕ ↦ a + p * b) hpHalf hqHalf
      _ = _ := by ring
  omega

variable {p : ℕ} [Fact p.Prime]

private theorem prime_field_pow_eq_expand (f : (ZMod p)[X]) :
    f ^ p = expand (ZMod p) p f := by
  calc
    f ^ p = (expand (ZMod p) p f).map (frobenius (ZMod p) p) :=
      (map_frobenius_expand p f).symm
    _ = expand (ZMod p) p f := by
      ext n
      rw [coeff_map, frobenius_def, ZMod.pow_card]

/-- The coefficient at `p^r - 1` of the ordinary polynomial power
is the `r)-th power of the prime-field Hasse coefficient. -/
theorem coefficient_primePower_eq_pow (hpTwo : p ≠ 2) (f : (ZMod p)[X])
    (hf : f.natDegree ≤ 3) (r : ℕ) :
    (f ^ ((p ^ r - 1) / 2)).coeff (p ^ r - 1) =
      ((f ^ ((p - 1) / 2)).coeff (p - 1)) ^ r := by
  have hp : p.Prime := Fact.out
  have ho := hp.odd_of_ne_two hpTwo
  let m := (p - 1) / 2
  have hdeg : (f ^ m).natDegree < 2 * p - 1 := by
    calc
      _ = m * f.natDegree := natDegree_pow _ _
      _ ≤ m * 3 := Nat.mul_le_mul_left _ hf
      _ < _ := by dsimp only [m]; have hp' := hp.two_le; omega
  induction r with
  | zero => simp
  | succ r ih =>
    let n := (p ^ r - 1) / 2
    have hpow : f ^ ((p ^ (r + 1) - 1) / 2) = f ^ m * expand (ZMod p) p (f ^ n) := by
      rw [half_pow_sub_one_succ ho hp.pos r]
      change f ^ (m + p * n) = f ^ m * expand (ZMod p) p (f ^ n)
      rw [pow_add, Nat.mul_comm p n, pow_mul, prime_field_pow_eq_expand]
    calc
      _ = (f ^ m * expand (ZMod p) p (f ^ n)).coeff (p - 1 + p * (p ^ r - 1)) := by
        rw [hpow, pow_sub_one_succ hp.pos r]
      _ = (f ^ m).coeff (p - 1) * (f ^ n).coeff (p ^ r - 1) :=
        coeff_mul_expand_lastDigit hp.pos (f ^ m) (f ^ n) hdeg (p ^ r - 1)
      _ = (f ^ m).coeff (p - 1) * ((f ^ m).coeff (p - 1)) ^ r := by
        rw [show (f ^ n).coeff (p ^ r - 1) = ((f ^ m).coeff (p - 1)) ^ r from ih]
      _ = _ := (pow_succ' _ _).symm

end ManuscriptAudit.PrimeFieldCubicHassePower

open Lean Elab Command in
run_cmd do
  let name := ``ManuscriptAudit.PrimeFieldCubicHassePower.coefficient_primePower_eq_pow
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let dependencies ← collectAxioms name
  let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
  unless unexpected.isEmpty do
    throwError m!"{name} depends on unexpected axioms {unexpected}"
  logInfo m!"{name} uses {dependencies}"
