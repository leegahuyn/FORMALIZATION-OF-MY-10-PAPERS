import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring
import PrimalitySheafVerification.ManuscriptAudit.FiniteFieldPointCount
import PrimalitySheafVerification.ManuscriptAudit.PrimeFieldCubicHassePower

/-! Completing the square on a good odd-characteristic Weierstrass curve
computes its actual projective point count from a monic cubic. The same
coefficient calculation applies to the actual finite-extension fibers. -/

namespace ManuscriptAudit.WeierstrassHassePointCount

open Polynomial WeierstrassCurve
open FiniteFieldPointCount (QuadraticAffinePoints affinePoints_count_cast affinePoints_count_int)
open FiniteFieldPowerSums (finite_field_sum_eval_eq_neg_coeff)
open PrimeFieldCubicHassePower (coefficient_primePower_eq_pow)

noncomputable section

variable {F : Type*} [Field F]

/-- The actual change of affine ordinate is addition by this function. -/
def ordinateShift (W : WeierstrassCurve F) (x : F) : F :=
  (2 : F)⁻¹ * (W.a₁ * x + W.a₃)

private def lowerTerms (W : WeierstrassCurve F) : F[X] :=
  C (W.a₂ + W.a₁ ^ 2 * ((2 : F)⁻¹) ^ 2) * X ^ 2 +
    (C (W.a₄ + 2 * (W.a₁ * W.a₃) * ((2 : F)⁻¹) ^ 2) * X +
      C (W.a₆ + W.a₃ ^ 2 * ((2 : F)⁻¹) ^ 2))

/-- The polynomial on the right after completing the square. -/
def completedCubic (W : WeierstrassCurve F) : F[X] := X ^ 3 + lowerTerms W

private theorem lowerTerms_natDegree_le (W : WeierstrassCurve F) : (lowerTerms W).natDegree ≤ 2 := by
  unfold lowerTerms
  refine (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ 2) ?_)
  refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
  have h := natDegree_C_mul_X_pow_le (W.a₄ + 2 * (W.a₁ * W.a₃) * ((2 : F)⁻¹) ^ 2) 1
  simpa only [pow_one] using h.trans (by decide : 1 ≤ 2)

private theorem lowerTerms_natDegree_lt (W : WeierstrassCurve F) :
    (lowerTerms W).natDegree < (X ^ 3 : F[X]).natDegree := by
  rw [natDegree_X_pow]
  exact (lowerTerms_natDegree_le W).trans_lt (by decide)

theorem completedCubic_natDegree (W : WeierstrassCurve F) : (completedCubic W).natDegree = 3 :=
  (natDegree_add_eq_left_of_natDegree_lt (lowerTerms_natDegree_lt W)).trans natDegree_X_pow

theorem completedCubic_monic (W : WeierstrassCurve F) : (completedCubic W).Monic := by
  change (X ^ 3 + lowerTerms W).leadingCoeff = 1
  rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree (lowerTerms_natDegree_lt W))]
  exact monic_X_pow 3

theorem completedCubic_eval (W : WeierstrassCurve F) (x : F) :
    (completedCubic W).eval x =
      x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ + (ordinateShift W x) ^ 2 := by
  simp only [completedCubic, lowerTerms, ordinateShift, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

theorem completedCubic_map {E : Type*} [Field E] (a : F →+* E) (W : WeierstrassCurve F) :
    (completedCubic W).map a = completedCubic (W.map a) := by
  simp [completedCubic, lowerTerms, WeierstrassCurve.map]

/-- The displayed translation of the ordinate respects the literal
nonsingular affine points for each good curve. -/
theorem nonsingular_iff_completedSquare (W : WeierstrassCurve F)
    (h₂ : (2 : F) ≠ 0) (hΔ : W.Δ ≠ 0) (x y : F) :
    W.toProjective.toAffine.Nonsingular x y ↔
      (y + ordinateShift W x) ^ 2 = (completedCubic W).eval x := by
  rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, Affine.equation_iff, completedCubic_eval]
  have hTwice : (2 : F) * ordinateShift W x = W.a₁ * x + W.a₃ := by
    rw [ordinateShift, ← mul_assoc, mul_inv_cancel₀ h₂, one_mul]
  have hSquare : (y + ordinateShift W x) ^ 2 =
      (y ^ 2 + W.a₁ * x * y + W.a₃ * y) + (ordinateShift W x) ^ 2 := by
    calc
      _ = y ^ 2 + (2 * ordinateShift W x) * y + (ordinateShift W x) ^ 2 := by ring
      _ = _ := by rw [hTwice]; ring
  rw [hSquare]
  exact ⟨fun h ↦ congrArg (fun z : F ↦ z + (ordinateShift W x) ^ 2) h, add_right_cancel⟩

/-- The affine bijection uses the displayed ordinate shift and its inverse. -/
def completedSquareAffineEquiv (W : WeierstrassCurve F) (h₂ : (2 : F) ≠ 0) (hΔ : W.Δ ≠ 0) :
    {xy : F × F // W.toProjective.toAffine.Nonsingular xy.1 xy.2} ≃
      QuadraticAffinePoints (completedCubic W).eval where
  toFun xy := ⟨(xy.val.1, xy.val.2 + ordinateShift W xy.val.1),
    (nonsingular_iff_completedSquare W h₂ hΔ _ _).mp xy.property⟩
  invFun xy := ⟨(xy.val.1, xy.val.2 - ordinateShift W xy.val.1),
    (nonsingular_iff_completedSquare W h₂ hΔ _ _).mpr (by
      simpa only [sub_add_cancel] using xy.property)⟩
  left_inv := by
    rintro ⟨⟨x, y⟩, h⟩
    apply Subtype.ext
    change (x, y + ordinateShift W x - ordinateShift W x) = (x, y)
    rw [add_sub_cancel_right]
  right_inv := by
    rintro ⟨⟨x, y⟩, h⟩
    apply Subtype.ext
    change (x, y - ordinateShift W x + ordinateShift W x) = (x, y)
    rw [sub_add_cancel]

/-- Native projective points are the point at infinity and the completed-square affine solutions. -/
def projectivePointEquiv (W : WeierstrassCurve F) (h₂ : (2 : F) ≠ 0) (hΔ : W.Δ ≠ 0) :
    W.toProjective.Point ≃ Option (QuadraticAffinePoints (completedCubic W).eval) := by
  classical
  let e₁ := (Projective.Point.toAffineAddEquiv (W := W.toProjective)).toEquiv
  let e₂ := W.toProjective.toAffine.nonsingularPointEquiv
  exact e₁.trans (e₂.trans (completedSquareAffineEquiv W h₂ hΔ).optionCongr)

section FiniteField

variable [Fintype F] [DecidableEq F]

theorem projective_card_eq (W : WeierstrassCurve F) (hChar : ringChar F ≠ 2) (hΔ : W.Δ ≠ 0) :
    Nat.card W.toProjective.Point = Fintype.card (QuadraticAffinePoints (completedCubic W).eval) + 1 := by
  calc
    _ = Nat.card (Option (QuadraticAffinePoints (completedCubic W).eval)) :=
      Nat.card_congr (projectivePointEquiv W (Ring.two_ne_zero hChar) hΔ)
    _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_option]

/-- The integer cardinal is given by the quadratic character of the completed cubic. -/
theorem projective_count_int (W : WeierstrassCurve F) (hChar : ringChar F ≠ 2) (hΔ : W.Δ ≠ 0) :
    (Nat.card W.toProjective.Point : ℤ) =
      (Fintype.card F : ℤ) + 1 + ∑ x : F, quadraticChar F ((completedCubic W).eval x) := by
  rw [projective_card_eq W hChar hΔ, Nat.cast_add, Nat.cast_one, affinePoints_count_int hChar]
  ac_rfl

/-- The actual projective cardinal, reduced into the finite field, reads the displayed coefficient. -/
theorem projective_count_cast_eq_one_sub_coeff (W : WeierstrassCurve F)
    (hChar : ringChar F ≠ 2) (hΔ : W.Δ ≠ 0) :
    (Nat.card W.toProjective.Point : F) =
      1 - ((completedCubic W) ^ ((Fintype.card F - 1) / 2)).coeff (Fintype.card F - 1) := by
  let q := Fintype.card F
  let n := (q - 1) / 2
  let f := (completedCubic W) ^ n
  have hq : 1 < q := Fintype.one_lt_card
  have hf : f.natDegree < (q - 1) * 2 := by
    calc
      _ = n * (completedCubic W).natDegree := natDegree_pow _ _
      _ = n * 3 := by rw [completedCubic_natDegree]
      _ < _ := by dsimp only [n]; omega
  have hEval (x : F) : f.eval x = ((completedCubic W).eval x) ^ n := by simp [f]
  rw [projective_card_eq W hChar hΔ, Nat.cast_add, Nat.cast_one, affinePoints_count_cast hChar]
  change (∑ x : F, ((completedCubic W).eval x) ^ n) + 1 = 1 - f.coeff (q - 1)
  simp_rw [← hEval]
  rw [finite_field_sum_eval_eq_neg_coeff F hq f hf, sub_eq_add_neg, add_comm]

end FiniteField

variable {p : ℕ} [Fact p.Prime]

/-- The eligible coefficient on the completed cubic of the actual prime-field model. -/
def hasseCoefficient (W : WeierstrassCurve (ZMod p)) : ZMod p :=
  ((completedCubic W) ^ ((p - 1) / 2)).coeff (p - 1)

theorem trace_cast_eq_hasseCoefficient (W : WeierstrassCurve (ZMod p))
    (hpTwo : p ≠ 2) (hΔ : W.Δ ≠ 0) :
    (((p : ℤ) + 1 - (Nat.card W.toProjective.Point : ℤ)) : ZMod p) = hasseCoefficient W := by
  have hChar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hpTwo
  have h := projective_count_cast_eq_one_sub_coeff W hChar hΔ
  rw [ZMod.card] at h
  change (Nat.card W.toProjective.Point : ZMod p) = 1 - hasseCoefficient W at h
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one,
    ZMod.natCast_self, zero_add, h, sub_sub_cancel]

/-- The actual extension-field projective count is controlled by the
power of the eligible coefficient from the actual prime-field curve. -/
theorem projective_extension_count_cast (W : WeierstrassCurve (ZMod p))
    (hpTwo : p ≠ 2) (hΔ : W.Δ ≠ 0)
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
    (r : ℕ) (hCard : Fintype.card E = p ^ r) :
    (Nat.card (W.baseChange E).toProjective.Point : E) =
      1 - (algebraMap (ZMod p) E (hasseCoefficient W)) ^ r := by
  let a := algebraMap (ZMod p) E
  letI : CharP E p := charP_of_injective_algebraMap a.injective p
  have hChar : ringChar E ≠ 2 := by rw [ringChar.eq E p]; exact hpTwo
  have hΔE : (W.baseChange E).Δ ≠ 0 := by
    change (W.map a).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    intro h
    exact hΔ (a.injective (h.trans a.map_zero.symm))
  let n := (p ^ r - 1) / 2
  have hMap : ((completedCubic W) ^ n).map a = (completedCubic (W.baseChange E)) ^ n := by
    rw [Polynomial.map_pow]
    exact congrArg (fun f : E[X] ↦ f ^ n) (completedCubic_map a W)
  have hCoeff : ((completedCubic (W.baseChange E)) ^ n).coeff (p ^ r - 1) =
      (a (hasseCoefficient W)) ^ r := by
    rw [← hMap, coeff_map,
      show ((completedCubic W) ^ n).coeff (p ^ r - 1) = (hasseCoefficient W) ^ r from
        coefficient_primePower_eq_pow hpTwo _ (completedCubic_natDegree W).le r,
      map_pow]
  rw [projective_count_cast_eq_one_sub_coeff (W.baseChange E) hChar hΔE, hCard]
  exact congrArg (fun x : E ↦ 1 - x) hCoeff

end
end ManuscriptAudit.WeierstrassHassePointCount

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ManuscriptAudit.WeierstrassHassePointCount.completedCubic_monic,
      ``ManuscriptAudit.WeierstrassHassePointCount.completedCubic_natDegree,
      ``ManuscriptAudit.WeierstrassHassePointCount.projectivePointEquiv,
      ``ManuscriptAudit.WeierstrassHassePointCount.projective_count_int,
      ``ManuscriptAudit.WeierstrassHassePointCount.projective_count_cast_eq_one_sub_coeff,
      ``ManuscriptAudit.WeierstrassHassePointCount.trace_cast_eq_hasseCoefficient,
      ``ManuscriptAudit.WeierstrassHassePointCount.projective_extension_count_cast] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"
