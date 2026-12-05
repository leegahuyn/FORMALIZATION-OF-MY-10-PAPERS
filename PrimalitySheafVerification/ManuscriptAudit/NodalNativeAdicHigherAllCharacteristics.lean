import Lean.Util.CollectAxioms
import Mathlib.Algebra.CharP.Basic
import PrimalitySheafVerification.ManuscriptAudit.CuspNativeProperHigher
import PrimalitySheafVerification.ManuscriptAudit.IntegralNodalGeometricFiber
import PrimalitySheafVerification.ManuscriptAudit.NodalCharacteristicTwoProjective
import PrimalitySheafVerification.ManuscriptAudit.NodalNativeHigherVanishing
import PrimalitySheafVerification.ManuscriptAudit.SchemeIsoProetaleCohomology

/-! Above degree two, the actual proper nodal model and its literal geometric
fibres have vanishing native cohomology in every characteristic with invertible
coefficients, both at the finite levels and for continuous adic coefficients. -/

namespace ManuscriptAudit.NodalNativeAdicHigherAllCharacteristics

open AlgebraicGeometry CategoryTheory
open NodalProjectiveClosure (projectiveNode)
open ProetaleAdicHOneDetection (finiteCoefficient)
open SchemeIsoProetaleCohomology (adicCohomologyEquiv continuousCohomologyEquiv)

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

local instance residueTopology (n : ℕ) : TopologicalSpace (ZMod n) := ⊥
local instance residueDiscrete (n : ℕ) : DiscreteTopology (ZMod n) := ⟨rfl⟩

private theorem finite_transport {X Y : Scheme.{0}} (e : X ≅ Y) (ℓ : ℕ) [Fact ℓ.Prime]
    (r n : ℕ) (h : Subsingleton (Sheaf.H (finiteCoefficient Y ℓ r) n)) :
    Subsingleton (Sheaf.H (finiteCoefficient X ℓ r) n) := by
  let E : Sheaf.H (finiteCoefficient X ℓ r) n ≃+ Sheaf.H (finiteCoefficient Y ℓ r) n :=
    continuousCohomologyEquiv e (ZMod (ℓ ^ r)) n
  exact ⟨fun x y ↦ E.injective (h.elim (E x) (E y))⟩

private theorem adic_transport {X Y : Scheme.{0}} (e : X ≅ Y) (ℓ : ℕ) [Fact ℓ.Prime]
    (n : ℕ) (h : Subsingleton (Y.EllAdicCohomology ℓ n)) :
    Subsingleton (X.EllAdicCohomology ℓ n) := by
  let E := adicCohomologyEquiv e ℓ n
  exact ⟨fun x y ↦ E.injective (h.elim (E x) (E y))⟩

section ProperModel

variable (K : Type) [Field K] [IsAlgClosed K] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : K)]

/-- All finite residue levels vanish above degree two on the actual proper model. -/
theorem proper_residue_subsingleton (r n : ℕ) :
    Subsingleton (Sheaf.H (finiteCoefficient (projectiveNode K) ℓ r) (n + 3)) := by
  by_cases h₂ : (2 : K) = 0
  · letI : CharP K 2 :=
      (CharP.charP_iff_prime_eq_zero (R := K) Nat.prime_two).2 (by simpa using h₂)
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact finite_transport (NodalCharacteristicTwoProjective.projectiveIso K) ℓ r (n + 3)
      (CuspNativeProperHigher.residue_add_three_subsingleton K 2 ℓ r n)
  · exact NodalNativeHigherVanishing.proper_residue_subsingleton K h₂ ℓ r n

/-- The native continuous adic cohomology also vanishes above degree two. -/
theorem proper_adic_subsingleton (n : ℕ) :
    Subsingleton ((projectiveNode K).EllAdicCohomology ℓ (n + 3)) := by
  by_cases h₂ : (2 : K) = 0
  · letI : CharP K 2 :=
      (CharP.charP_iff_prime_eq_zero (R := K) Nat.prime_two).2 (by simpa using h₂)
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact adic_transport (NodalCharacteristicTwoProjective.projectiveIso K) ℓ (n + 3)
      (CuspNativeProperHigher.adic_add_three_subsingleton K 2 ℓ n)
  · exact NodalNativeHigherVanishing.proper_adic_subsingleton K h₂ ℓ n

end ProperModel

section IntegralFiber

open IntegralNodalGeometricFiber (geometricFiber closureField projectiveIso)

variable (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]

/-- The literal geometric fibre has vanishing higher cohomology at every finite residue level. -/
theorem geometric_residue_subsingleton (hℓp : ℓ ≠ p) (r n : ℕ) :
    Subsingleton (Sheaf.H (finiteCoefficient (geometricFiber p) ℓ r) (n + 3)) := by
  letI : NeZero (ℓ : closureField p) :=
    ⟨CharP.cast_ne_zero_of_ne_of_prime (closureField p) (p := p)
      (Fact.out : ℓ.Prime) hℓp.symm⟩
  exact finite_transport (projectiveIso p) ℓ r (n + 3)
    (proper_residue_subsingleton (closureField p) ℓ r n)

/-- The literal geometric fibre has vanishing higher continuous adic cohomology at each distinct prime. -/
theorem geometric_adic_subsingleton (hℓp : ℓ ≠ p) (n : ℕ) :
    Subsingleton ((geometricFiber p).EllAdicCohomology ℓ (n + 3)) := by
  letI : NeZero (ℓ : closureField p) :=
    ⟨CharP.cast_ne_zero_of_ne_of_prime (closureField p) (p := p)
      (Fact.out : ℓ.Prime) hℓp.symm⟩
  exact adic_transport (projectiveIso p) ℓ (n + 3)
    (proper_adic_subsingleton (closureField p) ℓ n)

end IntegralFiber

end
end ManuscriptAudit.NodalNativeAdicHigherAllCharacteristics

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ManuscriptAudit.NodalNativeAdicHigherAllCharacteristics.proper_residue_subsingleton,
      ``ManuscriptAudit.NodalNativeAdicHigherAllCharacteristics.proper_adic_subsingleton,
      ``ManuscriptAudit.NodalNativeAdicHigherAllCharacteristics.geometric_residue_subsingleton,
      ``ManuscriptAudit.NodalNativeAdicHigherAllCharacteristics.geometric_adic_subsingleton] do
    let ax ← collectAxioms name
    let unexpected := ax.filter fun n ↦ !allowed.contains n
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {ax}"
