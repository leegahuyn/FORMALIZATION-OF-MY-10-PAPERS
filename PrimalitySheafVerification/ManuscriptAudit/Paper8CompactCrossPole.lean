import Lean.Util.CollectAxioms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import PrimalitySheafVerification.ManuscriptAudit.Paper8CompactCrossDecomposition
import PrimalitySheafVerification.ManuscriptAudit.Paper8CompactEigenvalueIsolation
import PrimalitySheafVerification.ManuscriptAudit.Paper8IsolatedCauchyPole

/-! A nonzero cross pairing for a compact injective self-adjoint resolvent forces a simple pole. -/

namespace ManuscriptAudit.Paper8CompactCrossPole

open Module.End Paper8CompactCrossDecomposition Paper8CompactEigenvalueIsolation Paper8IsolatedCauchyPole
open scoped InnerProductSpace

noncomputable section

theorem compact_injective_cross_resolvent_has_pole {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : IsCompactOperator T) (hSymm : T.IsSymmetric)
    (hInjective : Function.Injective T) {x y : H} (hCross : ⟪x, y⟫_ℂ ≠ 0) :
    ∃ μ : Eigenvalues T.toLinearMap,
      MeromorphicAt (cauchySpectralSeries (fun ν : Eigenvalues T.toLinearMap => (ν : ℂ)) (compactCrossCoefficient T hT hSymm x y)) (μ : ℂ) ∧
      meromorphicOrderAt
        (cauchySpectralSeries (fun ν : Eigenvalues T.toLinearMap => (ν : ℂ)) (compactCrossCoefficient T hT hSymm x y)) (μ : ℂ) = (-1 : ℤ) := by
  obtain ⟨μ, hCrossμ⟩ := exists_nonzero_compactCrossCoefficient T hT hSymm hCross
  have hμ : (μ : ℂ) ≠ 0 := by
    intro hZero
    have hE : HasEigenvalue T.toLinearMap (μ : ℂ) := μ.2
    obtain ⟨v, hv, hv₀⟩ := hE.exists_hasEigenvector
    apply hv₀
    apply hInjective
    have hEq := mem_eigenspace_iff.mp hv
    change T v = (μ : ℂ) • v at hEq
    rw [map_zero, hEq, hZero, zero_smul]
  obtain ⟨r, hr, hIso⟩ := compact_eigenvalue_isolated T hT hSymm μ hμ
  exact ⟨μ, cauchySpectralSeries_simple_pole (fun ν : Eigenvalues T.toLinearMap => (ν : ℂ)) _
    (summable_norm_compactCrossCoefficient T hT hSymm x y) μ hCrossμ hr hIso⟩

/-- Off the eigenvalues, the Cauchy series computes the pairing of an actual shifted solution. -/
theorem compact_cross_pairing_of_shifted_resolvent_solution {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : IsCompactOperator T) (hSymm : T.IsSymmetric)
    (x y w : H) {μ : ℂ} (hμ : μ ≠ 0)
    (hOff : ∀ ν : Eigenvalues T.toLinearMap, μ ≠ (ν : ℂ))
    (hSolution : w = T y + μ⁻¹ • T w) :
    ⟪x, w⟫_ℂ =
      μ ^ 2 * cauchySpectralSeries (fun ν : Eigenvalues T.toLinearMap => (ν : ℂ))
        (compactCrossCoefficient T hT hSymm x y) μ - μ * ⟪x, y⟫_ℂ := by
  let e := compactCrossDecomposition T hT hSymm
  let a := compactCrossCoefficient T hT hSymm x y
  let b := compactCrossCoefficient T hT hSymm x w
  have hTerm (ν : Eigenvalues T.toLinearMap) :
      a ν / (μ - (ν : ℂ)) = (b ν + μ * a ν) / μ ^ 2 := by
    have hShift : e w ν = (ν : ℂ) • e y ν + (μ⁻¹ * (ν : ℂ)) • e w ν := by
      have h := congrArg (fun v : H => e v ν) hSolution
      simpa only [e, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
        Pi.smul_apply, compactCrossDecomposition_map_operator, smul_smul] using h
    have hCoeff : b ν = (ν : ℂ) * a ν + (μ⁻¹ * (ν : ℂ)) * b ν := by
      have h := congrArg (fun v => ⟪e x ν, v⟫_ℂ) hShift
      simpa only [a, b, e, compactCrossCoefficient, inner_add_right, inner_smul_right] using h
    have hMult := congrArg (fun z : ℂ => μ * z) hCoeff
    have hExp : μ * ((ν : ℂ) * a ν + (μ⁻¹ * (ν : ℂ)) * b ν) =
        μ * (ν : ℂ) * a ν + (ν : ℂ) * b ν := by
      field_simp [hμ] <;> ring
    change μ * b ν = μ * ((ν : ℂ) * a ν + (μ⁻¹ * (ν : ℂ)) * b ν) at hMult
    rw [hExp] at hMult
    have hB : (μ - (ν : ℂ)) * b ν = μ * (ν : ℂ) * a ν := by
      linear_combination hMult
    symm
    apply (div_eq_iff (pow_ne_zero 2 hμ)).2
    rw [div_mul_eq_mul_div₀]
    symm
    apply (div_eq_iff (sub_ne_zero.mpr (hOff ν))).2
    linear_combination -hB
  have hSum : HasSum (fun ν => a ν / (μ - (ν : ℂ)))
      ((⟪x, w⟫_ℂ + μ * ⟪x, y⟫_ℂ) / μ ^ 2) := by
    have h := ((hasSum_compactCrossCoefficient T hT hSymm x w).add
      ((hasSum_compactCrossCoefficient T hT hSymm x y).mul_left μ)).div_const (μ ^ 2)
    simpa only [hTerm] using
      (show HasSum (fun ν => (b ν + μ * a ν) / μ ^ 2)
        ((⟪x, w⟫_ℂ + μ * ⟪x, y⟫_ℂ) / μ ^ 2) from h)
  change ⟪x, w⟫_ℂ = μ ^ 2 * (∑' ν, a ν / (μ - (ν : ℂ))) - μ * ⟪x, y⟫_ℂ
  rw [hSum.tsum_eq]
  field_simp [hμ] <;> ring

end
end ManuscriptAudit.Paper8CompactCrossPole

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.Paper8CompactCrossPole.compact_injective_cross_resolvent_has_pole,
      ``ManuscriptAudit.Paper8CompactCrossPole.compact_cross_pairing_of_shifted_resolvent_solution] do
    let ax ← collectAxioms name
    let bad := ax.filter fun x => !allowed.contains x
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
