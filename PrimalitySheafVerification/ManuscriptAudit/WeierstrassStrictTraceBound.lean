import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms
import Mathlib.Tactic.NormNum
import PrimalitySheafVerification.ManuscriptAudit.FiniteFieldCubicEulerNonconstant
import PrimalitySheafVerification.ManuscriptAudit.WeierstrassHassePointCount
import PrimalitySheafVerification.ManuscriptAudit.WeierstrassGeometricTraceCriterion

/-! The actual trace of a good Weierstrass curve over an odd finite
field of size at least five has absolute value strictly below the field
size. The proof excludes the two extreme character sums directly. -/

namespace ManuscriptAudit.WeierstrassStrictTraceBound

open Polynomial WeierstrassCurve
open WeierstrassGeometricTraceCriterion (frobeniusTrace GeometricPoints
  trace_dvd_iff_geometric_torsion_trivial)
open FiniteFieldCubicEulerNonconstant (not_forall_eval_pow_eq)
open WeierstrassHassePointCount (completedCubic completedCubic_monic completedCubic_natDegree
  projective_count_int)

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem character_bounds (x : F) : (-1 : ℤ) ≤ quadraticChar F x ∧ quadraticChar F x ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · norm_num [MulChar.map_zero]
  · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> decide

private theorem character_not_constant (hChar : ringChar F ≠ 2) (hCard : 5 ≤ Fintype.card F)
    (f : F[X]) (hMonic : f.Monic) (hDegree : f.natDegree = 3) (a : ℤ) :
    ¬ ∀ x : F, quadraticChar F (f.eval x) = a := by
  intro h
  apply not_forall_eval_pow_eq hCard f hMonic hDegree (a : F)
  intro x
  have ho := FiniteField.odd_card_of_char_ne_two hChar
  have hn : (Fintype.card F - 1) / 2 = Fintype.card F / 2 := by omega
  rw [hn, ← quadraticChar_eq_pow_of_char_ne_two' hChar, h x]

private theorem character_sum_strict (hChar : ringChar F ≠ 2) (hCard : 5 ≤ Fintype.card F)
    (f : F[X]) (hMonic : f.Monic) (hDegree : f.natDegree = 3) :
    -(Fintype.card F : ℤ) < (∑ x : F, quadraticChar F (f.eval x)) ∧
      (∑ x : F, quadraticChar F (f.eval x)) < (Fintype.card F : ℤ) := by
  classical
  obtain ⟨x, hx⟩ := not_forall.mp (character_not_constant hChar hCard f hMonic hDegree (-1))
  obtain ⟨y, hy⟩ := not_forall.mp (character_not_constant hChar hCard f hMonic hDegree 1)
  have hLo : (∑ _x : F, (-1 : ℤ)) < (∑ x : F, quadraticChar F (f.eval x)) :=
    Finset.sum_lt_sum (fun t _ ↦ (character_bounds (f.eval t)).1)
      ⟨x, Finset.mem_univ _, lt_of_le_of_ne (character_bounds (f.eval x)).1 hx.symm⟩
  have hHi : (∑ x : F, quadraticChar F (f.eval x)) < (∑ _y : F, (1 : ℤ)) :=
    Finset.sum_lt_sum (fun t _ ↦ (character_bounds (f.eval t)).2)
      ⟨y, Finset.mem_univ _, lt_of_le_of_ne (character_bounds (f.eval y)).2 hy⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_neg, nsmul_one] at hLo
  rw [Finset.sum_const, Finset.card_univ, nsmul_one] at hHi
  exact ⟨hLo, hHi⟩

/-- This elementary strict bound uses the actual nonsingular projective point count. -/
theorem trace_abs_lt_card (W : WeierstrassCurve F) (hChar : ringChar F ≠ 2)
    (hCard : 5 ≤ Fintype.card F) (hΔ : W.Δ ≠ 0) :
    |(Fintype.card F : ℤ) + 1 - (Nat.card W.toProjective.Point : ℤ)| < (Fintype.card F : ℤ) := by
  rw [projective_count_int W hChar hΔ, abs_lt]
  obtain ⟨hLo, hHi⟩ := character_sum_strict hChar hCard (completedCubic W)
    (completedCubic_monic W) (completedCubic_natDegree W)
  constructor <;> omega

variable {p : ℕ} [Fact p.Prime]

/-- The actual integer trace is zero exactly when divisible by the prime,
for every good Weierstrass model over the prime field with `p ≥ 5`. -/
theorem trace_eq_zero_iff_dvd (W : WeierstrassCurve (ZMod p)) (hp5 : 5 ≤ p) (hΔ : W.Δ ≠ 0) :
    (p : ℤ) + 1 - (Nat.card W.toProjective.Point : ℤ) = 0 ↔
      (p : ℤ) ∣ (p : ℤ) + 1 - (Nat.card W.toProjective.Point : ℤ) := by
  have hChar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hCard : 5 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp5
  have hBound := trace_abs_lt_card W hChar hCard hΔ
  rw [ZMod.card] at hBound
  let a := (p : ℤ) + 1 - (Nat.card W.toProjective.Point : ℤ)
  change a = 0 ↔ (p : ℤ) ∣ a
  change |a| < (p : ℤ) at hBound
  constructor
  · intro h
    rw [h]
    exact dvd_zero _
  · rintro ⟨k, hk⟩
    by_contra h
    have hne : k ≠ 0 := by
      intro hz
      exact h (by rw [hk, hz, mul_zero])
    have hOne : 1 ≤ |k| := by
      have hPos := abs_pos.mpr hne
      omega
    have hp : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
    have hge : (p : ℤ) ≤ |a| := by
      calc
        _ = (p : ℤ) * 1 := (mul_one _).symm
        _ ≤ (p : ℤ) * |k| := mul_le_mul_of_nonneg_left hOne hp.le
        _ = _ := by rw [hk, abs_mul, abs_of_pos hp]
    exact (not_le_of_gt hBound) hge


/-- The trace-zero criterion on the full good prime-field range p ≥ 5. -/
theorem trace_eq_zero_iff_geometric_torsion_trivial
    (W : WeierstrassCurve (ZMod p)) (hp5 : 5 ≤ p) (hΔ : W.Δ ≠ 0) :
    frobeniusTrace W = 0 ↔ ∀ P : GeometricPoints W, p • P = 0 → P = 0 :=
  (trace_eq_zero_iff_dvd W hp5 hΔ).trans (trace_dvd_iff_geometric_torsion_trivial W hΔ)

/-- The corresponding nonzero-trace criterion gives a nonidentity point
in the actual geometric p-torsion group. -/
theorem trace_ne_zero_iff_exists_geometric_torsion
    (W : WeierstrassCurve (ZMod p)) (hp5 : 5 ≤ p) (hΔ : W.Δ ≠ 0) :
    frobeniusTrace W ≠ 0 ↔ ∃ P : GeometricPoints W, P ≠ 0 ∧ p • P = 0 := by
  classical
  constructor
  · intro h
    by_contra hNone
    apply h
    apply (trace_eq_zero_iff_geometric_torsion_trivial W hp5 hΔ).2
    intro P hP
    by_contra hNonzero
    exact hNone ⟨P, hNonzero, hP⟩
  · rintro ⟨P, hNonzero, hP⟩ hTrace
    exact hNonzero ((trace_eq_zero_iff_geometric_torsion_trivial W hp5 hΔ).1 hTrace P hP)

end
end ManuscriptAudit.WeierstrassStrictTraceBound

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ManuscriptAudit.WeierstrassStrictTraceBound.trace_abs_lt_card,
      ``ManuscriptAudit.WeierstrassStrictTraceBound.trace_eq_zero_iff_dvd,
      ``ManuscriptAudit.WeierstrassStrictTraceBound.trace_eq_zero_iff_geometric_torsion_trivial,
      ``ManuscriptAudit.WeierstrassStrictTraceBound.trace_ne_zero_iff_exists_geometric_torsion] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"
