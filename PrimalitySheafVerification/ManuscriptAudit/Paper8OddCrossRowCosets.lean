import Lean.Util.CollectAxioms
import Mathlib.Algebra.Group.Int.Units
import Mathlib.GroupTheory.Coset.Defs
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCrossOrbitRows
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCrossPoincareTranslate

/-! The arithmetic cross rows are representatives for left-infinity cosets in the genuine group. -/

namespace ManuscriptAudit.Paper8OddCrossRowCosets

open Matrix Paper8OddCrossCuspActualMultiplier Paper8OddCrossDoubleCosets
open Paper8OddCrossOrbitRows Paper8OddCrossPoincareConvergence Paper8OddCrossPoincareTranslate
open Paper8OddCrossCuspNormalization
open scoped MatrixGroups

noncomputable section

local notation "Γ" => CongruenceSubgroup.Gamma0 4

/-- The stabilizer of infinity inside the actual level-four group. -/
def crossInfinityStabilizer : Subgroup Γ where
  carrier := {g | (g : SL(2, ℤ)) 1 0 = 0}
  one_mem' := by
    change (1 : SL(2, ℤ)) 1 0 = 0
    simp
  mul_mem' := by
    intro a b ha hb
    change (a : SL(2, ℤ)) 1 0 = 0 at ha
    change (b : SL(2, ℤ)) 1 0 = 0 at hb
    change ((a : SL(2, ℤ)).1 * (b : SL(2, ℤ)).1) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [ha, hb]
  inv_mem' := by
    intro a ha
    change (a : SL(2, ℤ)) 1 0 = 0 at ha
    change (((a : SL(2, ℤ))⁻¹).1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    change -((a : SL(2, ℤ)) 1 0) = 0
    rw [ha, neg_zero]

abbrev CrossInfinityCosets := Quotient (QuotientGroup.rightRel crossInfinityStabilizer)

def crossRowCoset (i : CrossIndex) : CrossInfinityCosets :=
  Quotient.mk _ (crossRowElement i)

private theorem central_lowerLeft (g : SL(2, ℤ)) : ((-1 : SL(2, ℤ)) * g) 1 0 = -(g 1 0) := by
  change ((-(1 : Matrix (Fin 2) (Fin 2) ℤ)) * g.1) 1 0 = _
  simp [Matrix.neg_apply]

private theorem T_zpow_lowerLeft (m : ℤ) : (ModularGroup.T ^ m : SL(2, ℤ)) 1 0 = 0 := by
  change ((ModularGroup.T ^ m : SL(2, ℤ)).1) 1 0 = _
  rw [ModularGroup.coe_T_zpow] <;> rfl

private theorem crossRow_lowerRight (i : CrossIndex) :
    (crossRowElement i : SL(2, ℤ)) 1 1 = ((i.1 + 1 : ℕ) : ℤ) := by
  rcases i with ⟨D, A, n⟩
  let g : SL(2, ℤ) := crossRowElement ⟨D, A, n⟩
  have hM : g * ModularGroup.S = crossShift A.matrix 0 n := by
    change ((crossGroupElement A : SL(2, ℤ)) * (rightCuspStabilizer n : SL(2, ℤ))) *
        ModularGroup.S = _
    change (A.matrix * ModularGroup.S⁻¹) *
        (ModularGroup.S * ModularGroup.T ^ (4 * n) * ModularGroup.S⁻¹) * ModularGroup.S =
      ModularGroup.T ^ (0 : ℤ) * A.matrix * ModularGroup.T ^ (4 * n)
    simp [mul_assoc]
  have hS : (g * ModularGroup.S) 1 0 = g 1 1 := by
    change (g.1 * ModularGroup.S.1) 1 0 = _
    simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]
  change g 1 1 = ((D + 1 : ℕ) : ℤ)
  rw [← hS, hM, (crossShift_entries A.matrix 0 n).2.1, A.lowerLeft]

private theorem crossRow_lowerRight_pos (i : CrossIndex) : 0 < (crossRowElement i : SL(2, ℤ)) 1 1 := by
  rw [crossRow_lowerRight]
  exact_mod_cast Nat.succ_pos i.1

private theorem upperTriangular_eq_T_zpow {g : SL(2, ℤ)} (hg : g 1 0 = 0) (hp : 0 < g 1 1) :
    g = ModularGroup.T ^ (g 0 1) := by
  have hDet : g 0 0 * g 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hg, mul_zero, sub_zero] using Matrix.SpecialLinearGroup.det_coe g
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hDet with ⟨ha, hd⟩ | ⟨_, hd⟩
  · apply Subtype.ext
    rw [ModularGroup.coe_T_zpow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hg, hd]
  · linarith

theorem crossRowCoset_injective : Function.Injective crossRowCoset := by
  intro i j hEq
  have hRel : crossRowElement j * (crossRowElement i)⁻¹ ∈ crossInfinityStabilizer :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact hEq)
  let g : SL(2, ℤ) := crossRowElement j * (crossRowElement i)⁻¹
  have hg : g 1 0 = 0 := hRel
  have hProd : g * (crossRowElement i : SL(2, ℤ)) = (crossRowElement j : SL(2, ℤ)) := by
    change ((crossRowElement j : SL(2, ℤ)) * ((crossRowElement i : SL(2, ℤ))⁻¹)) *
      (crossRowElement i : SL(2, ℤ)) = _
    simp [mul_assoc]
  have hBot : (crossRowElement j : SL(2, ℤ)) 1 1 =
      g 1 1 * (crossRowElement i : SL(2, ℤ)) 1 1 := by
    rw [← hProd]
    change (g.1 * (crossRowElement i : SL(2, ℤ)).1) 1 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [hg]
  have hPos : 0 < g 1 1 := (mul_pos_iff_of_pos_right (crossRow_lowerRight_pos i)).mp (by
    rw [← hBot]
    exact crossRow_lowerRight_pos j)
  rw [upperTriangular_eq_T_zpow hg hPos] at hProd
  rcases i with ⟨D, A, n⟩
  rcases j with ⟨E, B, q⟩
  have hNative : ModularGroup.T ^ (g 0 1) * (crossGroupElement A : SL(2, ℤ)) *
      (rightCuspStabilizer n : SL(2, ℤ)) =
      (crossGroupElement B : SL(2, ℤ)) * (rightCuspStabilizer q : SL(2, ℤ)) := by
    simpa only [crossRowElement, Subgroup.coe_mul, mul_assoc] using hProd
  obtain ⟨_, hn, hDE, hA⟩ := actual_cross_rows_left_translate_unique A B (g 0 1) n q hNative
  subst E
  subst B
  subst q
  rfl

theorem crossRowCoset_surjective : Function.Surjective crossRowCoset := by
  intro q
  refine Quotient.inductionOn q (fun g : Γ => ?_)
  obtain ⟨e, D, A, m, n, hRep⟩ := actual_cross_rows_exhaust g
  let i : CrossIndex := ⟨D, A, n⟩
  refine ⟨i, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
  have hN : (g : SL(2, ℤ)) =
      (if e then -1 else 1) * ModularGroup.T ^ m * (crossRowElement i : SL(2, ℤ)) := by
    simpa only [i, crossRowElement, Subgroup.coe_mul, mul_assoc] using hRep
  change ((g : SL(2, ℤ)) * ((crossRowElement i : SL(2, ℤ))⁻¹)) 1 0 = 0
  rw [hN, mul_assoc, mul_inv_cancel, mul_one]
  cases e <;> simp [central_lowerLeft, T_zpow_lowerLeft]

/-- Actual arithmetic rows index all left-infinity cosets without duplication. -/
def crossRowCosetEquiv : CrossIndex ≃ CrossInfinityCosets :=
  Equiv.ofBijective crossRowCoset ⟨crossRowCoset_injective, crossRowCoset_surjective⟩

private def crossCosetRightMul (h : Γ) : CrossInfinityCosets ≃ CrossInfinityCosets where
  toFun := Quotient.map' (fun a => a * h) (fun a b hEq => by
    apply QuotientGroup.rightRel_apply.mpr
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using QuotientGroup.rightRel_apply.mp hEq)
  invFun := Quotient.map' (fun a => a * h⁻¹) (fun a b hEq => by
    apply QuotientGroup.rightRel_apply.mpr
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using QuotientGroup.rightRel_apply.mp hEq)
  left_inv := fun q => Quotient.inductionOn q (fun a => by
    change Quotient.mk _ (a * h * h⁻¹) = Quotient.mk _ a
    rw [mul_assoc, mul_inv_cancel, mul_one])
  right_inv := fun q => Quotient.inductionOn q (fun a => by
    change Quotient.mk _ (a * h⁻¹ * h) = Quotient.mk _ a
    rw [mul_assoc, inv_mul_cancel, mul_one])

/-- Right multiplication induces an exact permutation of the cross-cusp row indices. -/
def crossRowRightReindex (h : Γ) : CrossIndex ≃ CrossIndex :=
  crossRowCosetEquiv.trans ((crossCosetRightMul h).trans crossRowCosetEquiv.symm)

theorem crossRowRightReindex_coset (h : Γ) (i : CrossIndex) :
    crossRowCoset (crossRowRightReindex h i) = Quotient.mk _ (crossRowElement i * h) := by
  change crossRowCosetEquiv
    (crossRowCosetEquiv.symm (Quotient.mk _ (crossRowElement i * h))) = _
  rw [Equiv.apply_symm_apply]

end
end ManuscriptAudit.Paper8OddCrossRowCosets

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.Paper8OddCrossRowCosets.crossRowCoset_injective,
      ``ManuscriptAudit.Paper8OddCrossRowCosets.crossRowCoset_surjective,
      ``ManuscriptAudit.Paper8OddCrossRowCosets.crossRowRightReindex_coset] do
    let ax ← collectAxioms name
    let bad := ax.filter fun x => !allowed.contains x
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
