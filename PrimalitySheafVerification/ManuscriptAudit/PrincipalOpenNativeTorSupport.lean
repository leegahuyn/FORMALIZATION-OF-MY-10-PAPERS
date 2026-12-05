import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.PrincipalOpenNativeTorKernel
import PrimalitySheafVerification.ManuscriptAudit.PrincipalOpenResidueKernel
import PrimalitySheafVerification.ManuscriptAudit.Paper4ProgressionDetectionIndex

/-!
# Exact prime support of native Tor on a principal open

The integral prime-power Tor obstruction survives on D(f) exactly
when p divides the other modulus and p is not inverted by the open.
The openness criterion is quantified over the actual derived tensor
of the two actual restricted residue modules.
-/

namespace ManuscriptAudit.PrincipalOpenNativeTorSupport

open CategoryTheory CategoryTheory.Limits
open PrincipalOpenNativeTorRestriction PrincipalOpenNativeTorKernel
open Paper4NativeTorPrimeSupport (obstruction obstruction_isZero_iff)
open Paper4ProgressionDetectionIndex (primePoint primePoint_asIdeal)
open PrincipalOpenResidueKernel (restricted_prime_power_kernel_nontrivial_iff)

noncomputable section

theorem restrictedTor_nonzero_iff {f : ℤ} {m p k : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hk : 0 < k) :
    ¬ IsZero (restrictedTor f m p k) ↔ ¬ (p : ℤ) ∣ f ∧ p ∣ m := by
  classical
  by_cases hf : f = 0
  · subst f
    have hZero : IsZero (restrictedTor 0 m p k) :=
      restricted_tor_isZero_of_dvd m (dvd_zero (p : ℤ)) k
    simp [hZero]
  · have hNeg :
        (¬ ∀ x : restrictedResidue f (m : ℤ), ((p : ℤ) ^ k) • x = 0 → x = 0) ↔
          ∃ x : restrictedResidue f (m : ℤ), x ≠ 0 ∧ ((p : ℤ) ^ k) • x = 0 := by
      constructor
      · intro h
        by_contra hNone
        apply h
        intro x hx
        by_contra hxNe
        exact hNone ⟨x, hxNe, hx⟩
      · rintro ⟨x, hx, hScalar⟩ h
        exact hx (h x hScalar)
    rw [restrictedTor_isZero_iff_scalar_injective_at_zero hf hp, hNeg,
      restricted_prime_power_kernel_nontrivial_iff hp (Int.ofNat_ne_zero.mpr hm.ne') hk,
      Int.natCast_dvd_natCast]

/-- Principal restriction removes precisely the prime factors whose
closed points lie outside the indicated open. -/
theorem restrictedTor_prime_support (f : ℤ) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    {p : ℕ | p.Prime ∧ ¬ IsZero (restrictedTor f m p k)} =
      {p : ℕ | p ∈ m.primeFactors ∧ ¬ (p : ℤ) ∣ f} := by
  ext p
  change (p.Prime ∧ ¬ IsZero (restrictedTor f m p k)) ↔
    (p ∈ m.primeFactors ∧ ¬ (p : ℤ) ∣ f)
  rw [Nat.mem_primeFactors_of_ne_zero hm.ne']
  by_cases hp : p.Prime
  · rw [restrictedTor_nonzero_iff hm hp hk]
    simp only [hp, true_and, and_comm]
  · simp [hp]

/-- The actual closed point belongs to the remaining native Tor support
precisely when it belongs to the integral support and to the open. -/
theorem restrictedTor_nonzero_iff_at_closed_point (f : ℤ) {m p k : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hk : 0 < k) :
    ¬ IsZero (restrictedTor f m p k) ↔
      (¬ IsZero (obstruction m p k)) ∧ primePoint hp ∈ PrimeSpectrum.basicOpen f := by
  rw [restrictedTor_nonzero_iff hm hp hk, obstruction_isZero_iff hm hp hk,
    PrimeSpectrum.mem_basicOpen, primePoint_asIdeal, Ideal.mem_span_singleton, not_not]
  exact and_comm

end
end ManuscriptAudit.PrincipalOpenNativeTorSupport

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.PrincipalOpenNativeTorSupport.restrictedTor_nonzero_iff,
      ``ManuscriptAudit.PrincipalOpenNativeTorSupport.restrictedTor_prime_support,
      ``ManuscriptAudit.PrincipalOpenNativeTorSupport.restrictedTor_nonzero_iff_at_closed_point] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter (fun axiomName ↦ !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"
