import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.RankTwoInverseTrace

/-! Integral rank-two cyclotomic inversion over a domain. -/

namespace ManuscriptAudit.RankTwoUnitCyclotomic

open Module Polynomial

noncomputable section

variable {R V : Type*} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V]
variable [Module.Free R V] [Module.Finite R V]

theorem charpoly_formula (b : Basis (Fin 2) R V) (F : Module.End R V) :
    F.charpoly = X ^ 2 - C (LinearMap.trace R V F) * X + C (LinearMap.det F) := by
  rw [← LinearMap.charpoly_toMatrix F b, Matrix.charpoly_fin_two,
    ← LinearMap.trace_eq_matrix_trace R b, LinearMap.det_toMatrix b]

/-- The two coefficients recover the true trace and determinant in rank two. -/
theorem trace_det_of_charpoly (b : Basis (Fin 2) R V) (F : Module.End R V) (t q : R)
    (h : F.charpoly = X ^ 2 - C t * X + C q) :
    LinearMap.trace R V F = t ∧ LinearMap.det F = q := by
  rw [charpoly_formula b F] at h
  constructor
  · have h₁ := congrArg (fun g : R[X] => g.coeff 1) h
    have hneg : -LinearMap.trace R V F = -t := by
      simpa [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] using h₁
    exact neg_injective hneg
  · have h₀ := congrArg (fun g : R[X] => g.coeff 0) h
    simpa [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] using h₀

/-- If the twisted action is a unit scalar multiple of an untwisted
rank-two action, and its determinant is that scalar, the geometric
inverse of the untwisted action has the twisted arithmetic polynomial. -/
theorem inverse_charpoly (b : Basis (Fin 2) R V) (F A : Module.End R V) {q : R}
    (hq : IsUnit q) (hF : F = q • A) (hd : LinearMap.det F = q) :
    ∃ e : V ≃ₗ[R] V, e.toLinearMap = A ∧ e.symm.toLinearMap.charpoly = F.charpoly := by
  have hrank : Module.finrank R V = 2 :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)
  have hdA : q * LinearMap.det A = 1 := by
    have h := hd
    rw [hF, LinearMap.det_smul, hrank, pow_two, mul_assoc] at h
    exact mul_left_cancel₀ hq.ne_zero (h.trans (mul_one q).symm)
  have huA : IsUnit (LinearMap.det A) := IsUnit.of_mul_eq_one q ((mul_comm _ _).trans hdA)
  have huF : IsUnit (LinearMap.det F) := hd.symm ▸ hq
  let f := LinearMap.equivOfIsUnitDet huF
  let e := LinearMap.equivOfIsUnitDet huA
  have hf : f.toLinearMap = F := LinearMap.coe_equivOfIsUnitDet huF
  have he : e.toLinearMap = A := LinearMap.coe_equivOfIsUnitDet huA
  refine ⟨e, he, ?_⟩
  have hInverse : e.symm.toLinearMap = q • f.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply e.injective
    change e (e.symm x) = e (q • f.symm x)
    rw [e.apply_symm_apply, map_smul]
    have hx : F (f.symm x) = q • A (f.symm x) := DFunLike.congr_fun hF (f.symm x)
    rw [← hf, ← he] at hx
    change f (f.symm x) = q • e (f.symm x) at hx
    exact (f.apply_symm_apply x).symm.trans hx
  have ht : LinearMap.trace R V (q • f.symm.toLinearMap) = LinearMap.trace R V F := by
    rw [map_smul, smul_eq_mul, ← hd, ← hf]
    exact RankTwoInverseTrace.determinant_mul_trace_inverse b f
  have hdet : LinearMap.det (q • f.symm.toLinearMap) = q := by
    have h := f.det_mul_det_symm
    change LinearMap.det f.toLinearMap * LinearMap.det f.symm.toLinearMap = 1 at h
    rw [hf, hd] at h
    rw [LinearMap.det_smul, hrank, pow_two, mul_assoc, h, mul_one]
  rw [hInverse, charpoly_formula b (q • f.symm.toLinearMap), charpoly_formula b F, ht, hdet, hd]

end

end ManuscriptAudit.RankTwoUnitCyclotomic

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ManuscriptAudit.RankTwoUnitCyclotomic.trace_det_of_charpoly,
      ``ManuscriptAudit.RankTwoUnitCyclotomic.inverse_charpoly] do
    let ax ← collectAxioms name
    let bad := ax.filter fun n => !allowed.contains n
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
