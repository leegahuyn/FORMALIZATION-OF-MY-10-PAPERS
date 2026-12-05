import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.EllAdicHZeroComparison
import PrimalitySheafVerification.ManuscriptAudit.IntegralNodalNativeAdicCharacteristicTwo
import PrimalitySheafVerification.ManuscriptAudit.IntegralNodalNativeAdicHOne
import PrimalitySheafVerification.ManuscriptAudit.NodalNativeAdicHigherAllCharacteristics
import PrimalitySheafVerification.ManuscriptAudit.NodalNativeAdicHTwoAllCharacteristics

/-! All degrees of native continuous adic cohomology of the actual proper
geometric fibres of the integral nodal model. -/

namespace ManuscriptAudit.IntegralNodalNativeAdicAllDegrees

open AlgebraicGeometry
open IntegralNodalGeometricFiber (geometricFiber)

noncomputable section

/-- The ranks of the proper geometric fibres in each degree, including the
characteristic-two disappearance of the degree-one nodal class. -/
def geometricRank (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => if p = 2 then 0 else 1
  | 2 => 1
  | _ + 3 => 0

variable (ℓ : ℕ) [Fact ℓ.Prime]

private def oneCoordinate : ℤ_[ℓ] ≃+ (Fin 1 → ℤ_[ℓ]) where
  toFun r := fun _ ↦ r
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun i ↦ congrArg f (Subsingleton.elim 0 i)
  map_add' _ _ := rfl

private def zeroCoordinate (M : Type*) [AddCommGroup M] [Subsingleton M] :
    M ≃+ (Fin 0 → ℤ_[ℓ]) where
  toFun _ := fun _ ↦ 0
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := funext fun i ↦ Fin.elim0 i
  map_add' _ _ := funext fun i ↦ Fin.elim0 i

/-- The genuine proper geometric fibre has the indicated native adic
cohomology group in every degree, including at residue characteristic two. -/
def geometricCohomologyEquiv (p : ℕ) [Fact p.Prime] (hℓp : ℓ ≠ p) (n : ℕ) :
    (geometricFiber p).EllAdicCohomology ℓ n ≃+ (Fin (geometricRank p n) → ℤ_[ℓ]) := by
  cases n with
  | zero => exact (EllAdicHZeroComparison.properFiberEquiv ℓ p).trans (oneCoordinate ℓ)
  | succ n =>
    cases n with
    | zero =>
      by_cases hp : p = 2
      · subst p
        letI := IntegralNodalNativeAdicCharacteristicTwo.properAtTwo_subsingleton ℓ hℓp
        change (geometricFiber 2).EllAdicCohomology ℓ 1 ≃+ (Fin 0 → ℤ_[ℓ])
        exact zeroCoordinate ℓ _
      · have hn : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le hp.symm
        simpa only [geometricRank, if_neg hp] using
          (IntegralNodalNativeAdicHOne.properAtOdd p ℓ hn hℓp).trans (oneCoordinate ℓ)
    | succ n =>
      cases n with
      | zero =>
        exact (NodalNativeAdicHTwoAllCharacteristics.geometricFiberLinearEquiv p ℓ hℓp).toAddEquiv.trans
          (oneCoordinate ℓ)
      | succ n =>
        letI := NodalNativeAdicHigherAllCharacteristics.geometric_adic_subsingleton p ℓ hℓp n
        exact zeroCoordinate ℓ _

end
end ManuscriptAudit.IntegralNodalNativeAdicAllDegrees

open Lean Elab Command in
run_cmd do
  let name := ``ManuscriptAudit.IntegralNodalNativeAdicAllDegrees.geometricCohomologyEquiv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ax ← collectAxioms name
  let unexpected := ax.filter fun n ↦ !allowed.contains n
  unless unexpected.isEmpty do
    throwError m!"{name} depends on unexpected axioms {unexpected}"
  logInfo m!"{name} uses {ax}"
