import Lean.Util.CollectAxioms
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Finite.Basic

/-! The native polynomial `X^q - X` divides every polynomial vanishing
on the finite field, and its derivative is minus one. -/

namespace ManuscriptAudit.FiniteFieldVanishingPolynomial

open Polynomial

noncomputable section

variable (F : Type*) [Field F] [Fintype F]

def polynomial : F[X] := X ^ Fintype.card F - X

theorem natDegree_polynomial : (polynomial F).natDegree = Fintype.card F :=
  FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card

theorem polynomial_ne_zero : polynomial F ≠ 0 :=
  FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card

theorem monic_polynomial : (polynomial F).Monic := by
  have h : (X : F[X]).degree < (X ^ Fintype.card F : F[X]).degree := by
    rw [degree_X, degree_X_pow]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  change (X ^ Fintype.card F - X : F[X]).leadingCoeff = 1
  rw [leadingCoeff_sub_of_degree_lt h]
  exact monic_X_pow _

theorem eval_polynomial (x : F) : (polynomial F).eval x = 0 := by
  rw [polynomial, eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self]

theorem derivative_polynomial : (polynomial F).derivative = -1 := by
  rw [polynomial, derivative_sub, derivative_X_pow, derivative_X,
    FiniteField.cast_card_eq_zero F, C_0, zero_mul, zero_sub]

/-- The native monic remainder has degree below the field size and
vanishes at every field element, so it is the zero polynomial. -/
theorem polynomial_dvd_of_eval_zero (f : F[X]) (hf : ∀ x : F, f.eval x = 0) :
    polynomial F ∣ f := by
  have hn : polynomial F ≠ 1 := by
    intro h
    have hd := natDegree_polynomial F
    rw [h, natDegree_one] at hd
    exact (Fintype.card_pos : 0 < Fintype.card F).ne' hd.symm
  apply (modByMonic_eq_zero_iff_dvd (monic_polynomial F)).mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.injective_id : Function.Injective (@id F))
  · intro x
    change (f %ₘ polynomial F).eval x = 0
    rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, eval_polynomial F, zero_mul, sub_zero, hf]
  · rw [← natDegree_polynomial F]
    exact natDegree_modByMonic_lt f (monic_polynomial F) hn

end
end ManuscriptAudit.FiniteFieldVanishingPolynomial

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ManuscriptAudit.FiniteFieldVanishingPolynomial.polynomial_dvd_of_eval_zero,
      ``ManuscriptAudit.FiniteFieldVanishingPolynomial.derivative_polynomial] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"
