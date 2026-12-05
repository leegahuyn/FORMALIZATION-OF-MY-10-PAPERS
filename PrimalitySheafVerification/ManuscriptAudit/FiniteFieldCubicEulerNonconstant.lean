import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms
import Mathlib.Tactic.Ring
import PrimalitySheafVerification.ManuscriptAudit.FiniteFieldVanishingPolynomial

/-! For a monic cubic over a finite field with at least five elements,
its Euler-power values cannot be a constant function. -/

namespace ManuscriptAudit.FiniteFieldCubicEulerNonconstant

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- Differentiating a hypothetical constant-value identity would make a
nonzero polynomial of degree smaller than the field size divisible by `X^q-X`. -/
theorem not_forall_eval_pow_eq (hCard : 5 ≤ Fintype.card F) (f : F[X])
    (hMonic : f.Monic) (hDegree : f.natDegree = 3) (ε : F) :
    ¬ ∀ x : F, f.eval x ^ ((Fintype.card F - 1) / 2) = ε := by
  intro hConst
  let q := Fintype.card F
  let n := (q - 1) / 2
  let G := FiniteFieldVanishingPolynomial.polynomial F
  have hq : 5 ≤ q := hCard
  have hn : 0 < n := by dsimp only [n]; omega
  have hGdeg : G.natDegree = q := FiniteFieldVanishingPolynomial.natDegree_polynomial F
  have hGne : G ≠ 0 := FiniteFieldVanishingPolynomial.polynomial_ne_zero F
  have hDiv : G ∣ f ^ n - C ε := by
    apply FiniteFieldVanishingPolynomial.polynomial_dvd_of_eval_zero
    intro x
    rw [eval_sub, eval_pow, eval_C, hConst, sub_self]
  obtain ⟨Q, hQ⟩ := hDiv
  have hPowerDegree : (f ^ n - C ε).natDegree = 3 * n := by
    rw [natDegree_sub_C, natDegree_pow, hDegree, Nat.mul_comm n 3]
  have hQne : Q ≠ 0 := by
    intro h
    have hzero : f ^ n - C ε = 0 := by rw [hQ, h, mul_zero]
    rw [hzero, natDegree_zero] at hPowerDegree
    omega
  have hQdeg : Q.natDegree = 3 * n - q := by
    have h := congrArg (fun g : F[X] ↦ g.natDegree) hQ
    change (f ^ n - C ε).natDegree = (G * Q).natDegree at h
    rw [hPowerDegree, natDegree_mul hGne hQne, hGdeg] at h
    omega
  have hEq : f ^ n = C ε + G * Q := by rw [← hQ]; ring
  have hDeriv : (f ^ n).derivative = -Q + G * Q.derivative := by
    have h := congrArg (derivative : F[X] → F[X]) hEq
    change (f ^ n).derivative = (C ε + G * Q).derivative at h
    simpa only [G, derivative_add, derivative_C, zero_add, derivative_mul,
      FiniteFieldVanishingPolynomial.derivative_polynomial F, neg_mul, one_mul] using h
  have hPow : f ^ (n - 1) * f = f ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n from hn)]
  have hDerivPow : f * (f ^ n).derivative = C (n : F) * f ^ n * f.derivative := by
    calc
      _ = C (n : F) * (f ^ (n - 1) * f) * f.derivative := by rw [derivative_pow]; ring
      _ = _ := by rw [hPow]
  have hBalance :
      f * (-Q + G * Q.derivative) = C (n : F) * (C ε + G * Q) * f.derivative := by
    rw [← hDeriv, hDerivPow, hEq]
  let T := C ((n : F) * ε) * f.derivative
  let P := f * Q + T
  have hT : T.natDegree ≤ 2 := by
    calc
      _ ≤ (C ((n : F) * ε)).natDegree + f.derivative.natDegree := natDegree_mul_le
      _ = f.derivative.natDegree := by rw [natDegree_C, zero_add]
      _ ≤ f.natDegree - 1 := natDegree_derivative_le f
      _ = 2 := by rw [hDegree]
  have hMul : (f * Q).natDegree = 3 + Q.natDegree := by
    rw [natDegree_mul hMonic.ne_zero hQne, hDegree]
  have hP : P.natDegree = 3 + Q.natDegree := by
    have h : T.natDegree < (f * Q).natDegree := by rw [hMul]; omega
    exact (natDegree_add_eq_left_of_natDegree_lt h).trans hMul
  have hPlt : P.natDegree < G.natDegree := by
    rw [hP, hQdeg, hGdeg]
    dsimp only [n]
    omega
  have hPne : P ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hP
    omega
  have hDvd : G ∣ P := by
    refine ⟨f * Q.derivative - C (n : F) * Q * f.derivative, ?_⟩
    calc
      P = f * Q + C (n : F) * (C ε + G * Q) * f.derivative -
          C (n : F) * G * Q * f.derivative := by
        simp only [P, T, map_mul]
        ring
      _ = _ := by rw [← hBalance]; ring
  exact hPne (eq_zero_of_dvd_of_natDegree_lt hDvd hPlt)

end
end ManuscriptAudit.FiniteFieldCubicEulerNonconstant

open Lean Elab Command in
run_cmd do
  let name := ``ManuscriptAudit.FiniteFieldCubicEulerNonconstant.not_forall_eval_pow_eq
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let dependencies ← collectAxioms name
  let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
  unless unexpected.isEmpty do
    throwError m!"{name} depends on unexpected axioms {unexpected}"
  logInfo m!"{name} uses {dependencies}"
