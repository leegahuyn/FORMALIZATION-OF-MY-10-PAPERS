import Lean.Util.CollectAxioms
import Mathlib.Algebra.CharP.Basic
import PrimalitySheafVerification.ManuscriptAudit.CuspNativeAdicHTwoPositiveCharacteristic
import PrimalitySheafVerification.ManuscriptAudit.IntegralNodalGeometricFiber
import PrimalitySheafVerification.ManuscriptAudit.NodalCharacteristicTwoProjective
import PrimalitySheafVerification.ManuscriptAudit.NodalNativeAdicHTwoRankOne
import PrimalitySheafVerification.ManuscriptAudit.SchemeIsoProetaleCohomologyNaturality

/-! The proper nodal model has rank-one native degree-two adic cohomology
in every characteristic where the coefficient prime is invertible. -/

namespace ManuscriptAudit.NodalNativeAdicHTwoAllCharacteristics

open AlgebraicGeometry CategoryTheory
open NodalProjectiveClosure (projectiveNode)
open NativeAdicScalarAction (adicModule multiply multiply_continuous scalarMap)
open SchemeIsoProetaleCohomology (adicCohomologyEquiv)

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

section Transport

variable {X Y : Scheme.{0}} (e : X ≅ Y) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)

local instance : Module ℤ_[ℓ] (X.EllAdicCohomology ℓ n) := adicModule X ℓ n
local instance : Module ℤ_[ℓ] (Y.EllAdicCohomology ℓ n) := adicModule Y ℓ n

private def transport : X.EllAdicCohomology ℓ n ≃ₗ[ℤ_[ℓ]] Y.EllAdicCohomology ℓ n where
  __ := adicCohomologyEquiv e ℓ n
  map_smul' a x := by
    change adicCohomologyEquiv e ℓ n (Sheaf.H.map (scalarMap X ℓ a) n x) =
      Sheaf.H.map (scalarMap Y ℓ a) n (adicCohomologyEquiv e ℓ n x)
    exact SchemeIsoProetaleCohomologyNaturality.continuousCohomologyEquiv_map e
      (multiply ℓ a) (multiply_continuous ℓ a) n x

end Transport

section ProperModel

variable (K : Type) [Field K] [IsAlgClosed K] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : K)]

local instance : Module ℤ_[ℓ] ((projectiveNode K).EllAdicCohomology ℓ 2) :=
  adicModule (projectiveNode K) ℓ 2

/-- The actual proper model in characteristic two has free degree-two cohomology
over the adic integers, via the characteristic-two isomorphism to the cusp. -/
def properLinearEquivCharTwo [CharP K 2] :
    (projectiveNode K).EllAdicCohomology ℓ 2 ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ] := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (transport (NodalCharacteristicTwoProjective.projectiveIso K) ℓ 2).trans
    (CuspNativeAdicHTwoPositiveCharacteristic.properLinearEquiv K 2 ℓ).symm

/-- The actual proper model has free degree-two native adic cohomology
over the adic integers in every characteristic with invertible coefficients. -/
def properLinearEquiv : (projectiveNode K).EllAdicCohomology ℓ 2 ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ] := by
  by_cases h₂ : (2 : K) = 0
  · letI : CharP K 2 :=
      (CharP.charP_iff_prime_eq_zero (R := K) Nat.prime_two).2 (by simpa using h₂)
    exact properLinearEquivCharTwo K ℓ
  · exact NodalNativeAdicHTwoRankOne.properLinearEquiv K h₂ ℓ

end ProperModel

section IntegralFiber

open IntegralNodalGeometricFiber (geometricFiber closureField)

variable (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]

local instance : Module ℤ_[ℓ] ((geometricFiber p).EllAdicCohomology ℓ 2) :=
  adicModule (geometricFiber p) ℓ 2

/-- The actual proper geometric fibre of the integral model at any prime has
rank-one native degree-two adic cohomology with coefficients at a distinct prime. -/
def geometricFiberLinearEquiv (hℓp : ℓ ≠ p) :
    (geometricFiber p).EllAdicCohomology ℓ 2 ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ] := by
  letI : NeZero (ℓ : closureField p) :=
    ⟨CharP.cast_ne_zero_of_ne_of_prime (closureField p) (p := p)
      (Fact.out : ℓ.Prime) hℓp.symm⟩
  exact (transport (IntegralNodalGeometricFiber.projectiveIso p) ℓ 2).trans
    (properLinearEquiv (closureField p) ℓ)

end IntegralFiber

end
end ManuscriptAudit.NodalNativeAdicHTwoAllCharacteristics

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ManuscriptAudit.NodalNativeAdicHTwoAllCharacteristics.properLinearEquivCharTwo,
      ``ManuscriptAudit.NodalNativeAdicHTwoAllCharacteristics.properLinearEquiv,
      ``ManuscriptAudit.NodalNativeAdicHTwoAllCharacteristics.geometricFiberLinearEquiv] do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName ↦ !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {axioms}"
