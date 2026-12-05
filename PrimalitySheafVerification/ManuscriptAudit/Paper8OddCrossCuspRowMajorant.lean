import Lean.Util.CollectAxioms
import Mathlib.Algebra.Ring.Int.Units
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCrossRowCosets

/-! The native infinity-seeded Poincaré rows have a lattice-height bound in every modular cusp chart. -/

namespace ManuscriptAudit.Paper8OddCrossCuspRowMajorant

open Matrix UpperHalfPlane
open Paper8OddCrossPoincareConvergence Paper8OddCrossPoincareTranslate Paper8OddCrossRowCosets
open Paper8ActualEtaSquaredModularity Paper8MaassWirtinger
open scoped MatrixGroups

noncomputable section

/-- The bottom row of a genuine Poincaré representative after applying a modular cusp chart. -/
def chartBottomPair (g : SL(2, ℤ)) (i : CrossIndex) : ℤ × ℤ :=
  let q : SL(2, ℤ) := (crossRowElement i : SL(2, ℤ)) * g
  (q 1 0, q 1 1)

theorem chartBottomPair_injective (g : SL(2, ℤ)) : Function.Injective (chartBottomPair g) := by
  intro i j h
  let p : SL(2, ℤ) := (crossRowElement i : SL(2, ℤ)) * g
  let q : SL(2, ℤ) := (crossRowElement j : SL(2, ℤ)) * g
  have hC : p 1 0 = q 1 0 := congrArg Prod.fst h
  have hD : p 1 1 = q 1 1 := congrArg Prod.snd h
  have hBot : (q * p⁻¹) 1 0 = 0 := by
    change (q.1 * (p⁻¹).1) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    change q 1 0 * p 1 1 + q 1 1 * (-(p 1 0)) = 0
    rw [hC, hD]
    ring
  have hMul : q * p⁻¹ = (crossRowElement j : SL(2, ℤ)) * (crossRowElement i : SL(2, ℤ))⁻¹ := by
    simp [p, q, mul_inv_rev, mul_assoc]
  rw [hMul] at hBot
  have hMem : crossRowElement j * (crossRowElement i)⁻¹ ∈ crossInfinityStabilizer := hBot
  exact crossRowCoset_injective (Quotient.sound (QuotientGroup.rightRel_apply.mpr hMem))

private theorem determinant_entries (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using Matrix.SpecialLinearGroup.det_coe g

/-- Only finitely many rows can have zero bottom-left entry in any fixed modular chart. -/
theorem finite_chartBottomPair_vertical (g : SL(2, ℤ)) :
    {i : CrossIndex | (chartBottomPair g i).1 = 0}.Finite := by
  let U : Set CrossIndex := {i : CrossIndex | (chartBottomPair g i).1 = 0}
  have hImage : chartBottomPair g '' U ⊆ ({(0, 1), (0, -1)} : Set (ℤ × ℤ)) := by
    rintro _ ⟨i, hi, rfl⟩
    let q : SL(2, ℤ) := (crossRowElement i : SL(2, ℤ)) * g
    have hc : q 1 0 = 0 := hi
    have hDet := determinant_entries q
    rw [hc, mul_zero, sub_zero] at hDet
    have hd := Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm (q 1 1) (q 0 0)).trans hDet)
    change (q 1 0, q 1 1) ∈ ({(0, 1), (0, -1)} : Set (ℤ × ℤ))
    rcases hd with hd | hd <;> simp [hc, hd]
  have hFinite : (({(0, 1), (0, -1)} : Set (ℤ × ℤ))).Finite :=
    (Set.finite_singleton (0, -1)).insert (0, 1)
  exact (hFinite.subset hImage).of_finite_image (chartBottomPair_injective g).injOn

theorem integer_chart_height_eq (g : SL(2, ℤ)) (z : ℍ) :
    (g • z).im = z.im / (((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ)) ^ 2 + ((g 1 0 : ℝ) * z.im) ^ 2) := by
  have hDet : (g 0 0 : ℝ) * (g 1 1 : ℝ) - (g 0 1 : ℝ) * (g 1 0 : ℝ) = 1 := by
    exact_mod_cast determinant_entries g
  change (((g • z : ℍ) : ℂ)).im = _
  rw [← fractionalLinear_eq, fractionalLinear, Complex.div_im, denominator]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, zero_add, mul_zero, sub_zero,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, ← pow_two]
  congr 1
  linear_combination z.im * hDet

/-- Every nonvertical row admits a majorant summable over the two integer entries when the
height exponent has real part greater than one. -/
theorem integer_chart_height_le (g : SL(2, ℤ)) (z : ℍ)
    (hc : g 1 0 ≠ 0) (hY : (1 / 2 : ℝ) ≤ z.im) (hX : |z.re| ≤ 1) :
    (g • z).im ≤ 5 / (|(g 1 0 : ℝ)| * (|(g 1 1 : ℝ)| + 1)) := by
  let c : ℝ := g 1 0
  let d : ℝ := g 1 1
  let a : ℝ := |c|
  let p : ℝ := c * z.re + d
  let V : ℝ := p ^ 2 + (c * z.im) ^ 2
  have ha : 1 ≤ a := by
    have hn : (1 : ℤ) ≤ |g 1 0| := by
      have h := abs_pos.mpr hc
      omega
    change 1 ≤ |(g 1 0 : ℝ)|
    exact_mod_cast hn
  have hA : 0 < a := zero_lt_one.trans_le ha
  have hC : c ≠ 0 := by exact_mod_cast hc
  have hV : 0 < V := add_pos_of_nonneg_of_pos (sq_nonneg p) (sq_pos_of_ne_zero (mul_ne_zero hC z.im_pos.ne'))
  have hD : |d| ≤ |p| + a := by
    have hTriangle := abs_add_le p (-(c * z.re))
    rw [← sub_eq_add_neg, abs_neg] at hTriangle
    have hEq : p - c * z.re = d := by dsimp [p]; ring
    rw [hEq, abs_mul] at hTriangle
    exact hTriangle.trans (add_le_add_left (mul_le_of_le_one_right hA.le hX) _)
  have hSqA : (a * z.im) ^ 2 = (c * z.im) ^ 2 := by simp only [a, mul_pow, sq_abs]
  have hMix : z.im * a * |p| ≤ V := by
    unfold V
    rw [← hSqA, ← sq_abs p]
    nlinarith only [sq_nonneg (a * z.im - |p|), sq_nonneg (a * z.im), sq_nonneg |p|]
  have hHeight : z.im * a * a / 2 ≤ V := by
    have hY' : z.im * a * (1 / 2) ≤ z.im * a * z.im :=
      mul_le_mul_of_nonneg_left hY (mul_nonneg z.im_pos.le hA.le)
    have hBound : z.im * a * a / 2 ≤ (a * z.im) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hY' hA.le]
    exact hBound.trans (hSqA.trans_le (le_add_of_nonneg_left (sq_nonneg p)))
  rw [integer_chart_height_eq]
  change z.im / V ≤ 5 / (a * (|d| + 1))
  apply (div_le_div_iff₀ hV (mul_pos hA (by positivity))).2
  have hD' : |d| + 1 ≤ |p| + 2 * a := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hD' (mul_nonneg z.im_pos.le hA.le), hMix, hHeight]

theorem integer_chart_height_eq_of_vertical (g : SL(2, ℤ)) (z : ℍ) (hc : g 1 0 = 0) :
    (g • z).im = z.im := by
  have hDet := determinant_entries g
  rw [hc, mul_zero, sub_zero] at hDet
  have hd := Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm (g 1 1) (g 0 0)).trans hDet)
  rw [integer_chart_height_eq, hc]
  rcases hd with hd | hd <;> norm_num [hd]

private theorem integer_shift_rpow_summable {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℤ => (|(n : ℝ)| + 1) ^ (-σ)) := by
  have h := (Real.summable_one_div_nat_add_rpow 1 σ).2 hσ
  have hNat : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-σ)) := h.congr fun n => by
    rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), one_div,
      ← Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1)]
  apply summable_int_iff_summable_nat_and_neg.2
  exact ⟨by simpa [abs_of_nonneg] using hNat, by simpa [abs_of_nonneg] using hNat⟩

/-- The same summable lattice estimate bounds all the nonvertical rows for arbitrarily large
heights at each cusp, using the actual chart representatives. -/
theorem exists_summable_chart_nonvertical_height_majorant (g : SL(2, ℤ)) {σ : ℝ} (hσ : 1 < σ) :
    ∃ M : CrossIndex → ℝ, Summable M ∧ (∀ i, 0 ≤ M i) ∧
      ∀ (z : ℍ), (1 / 2 : ℝ) ≤ z.im → |z.re| ≤ 1 → ∀ i : CrossIndex, (chartBottomPair g i).1 ≠ 0 →
        (((crossRowElement i : SL(2, ℤ)) * g) • z).im ^ σ ≤ M i := by
  let B (n : ℤ) : ℝ := (|(n : ℝ)| + 1) ^ (-σ)
  have hB : Summable B := integer_shift_rpow_summable hσ
  have hBn (n : ℤ) : 0 ≤ B n := Real.rpow_nonneg (by positivity) _
  let M' (p : ℤ × ℤ) : ℝ := B p.1 * B p.2
  have hM' : Summable M' := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (hBn p.1) (hBn p.2))).2 ?_
    refine ⟨fun n => hB.mul_left (B n), ?_⟩
    exact (hB.mul_right (∑' n, B n)).congr fun n => by rw [tsum_mul_left]
  let M := fun i : CrossIndex => (10 : ℝ) ^ σ * M' (chartBottomPair g i)
  have hM : Summable M :=
    (hM'.comp_injective (chartBottomPair_injective g)).mul_left ((10 : ℝ) ^ σ)
  refine ⟨M, hM, fun i => mul_nonneg (by positivity) (mul_nonneg (hBn _) (hBn _)), ?_⟩
  intro z hY hX i hi
  let q : SL(2, ℤ) := (crossRowElement i : SL(2, ℤ)) * g
  have hC : q 1 0 ≠ 0 := hi
  let c : ℝ := |(q 1 0 : ℝ)|
  let d : ℝ := |(q 1 1 : ℝ)|
  have hc : 1 ≤ c := by
    have h : (1 : ℤ) ≤ |q 1 0| := by
      have := abs_pos.mpr hC
      omega
    change 1 ≤ |(q 1 0 : ℝ)|
    exact_mod_cast h
  have hd : 0 ≤ d := abs_nonneg _
  have hBound : (q • z).im ≤ 10 / ((c + 1) * (d + 1)) := by
    refine (integer_chart_height_le q z hC hY hX).trans ?_
    change 5 / (c * (d + 1)) ≤ _
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_right (show c + 1 ≤ 2 * c by linarith)
      (show 0 ≤ d + 1 by positivity)]
  refine (Real.rpow_le_rpow (q • z : ℍ).im_pos.le hBound (by linarith)).trans_eq ?_
  change (10 / ((c + 1) * (d + 1))) ^ σ = (10 : ℝ) ^ σ * ((c + 1) ^ (-σ) * (d + 1) ^ (-σ))
  rw [Real.div_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring


end
end ManuscriptAudit.Paper8OddCrossCuspRowMajorant

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.Paper8OddCrossCuspRowMajorant.chartBottomPair_injective,
      ``ManuscriptAudit.Paper8OddCrossCuspRowMajorant.finite_chartBottomPair_vertical,
      ``ManuscriptAudit.Paper8OddCrossCuspRowMajorant.integer_chart_height_le,
      ``ManuscriptAudit.Paper8OddCrossCuspRowMajorant.integer_chart_height_eq_of_vertical,
      ``ManuscriptAudit.Paper8OddCrossCuspRowMajorant.exists_summable_chart_nonvertical_height_majorant] do
    let ax ← collectAxioms name
    let bad := ax.filter fun x => !allowed.contains x
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
