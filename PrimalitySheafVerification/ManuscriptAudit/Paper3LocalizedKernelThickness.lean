import Lean.Util.CollectAxioms
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import PrimalitySheafVerification.ManuscriptAudit.Paper4ProgressionDetectionIndex

/-!
# The localized equalizer kernel in Paper 3

Physical p. 83 assigns the smaller of the two exponents to the
localized intersection ideal. With M = p and k = 2, the actual integer
intersection extends to the square of the prime ideal's generator in
the genuine localization at (p). This differs from the printed ideal.
-/

namespace ManuscriptAudit.Paper3LocalizedKernelThickness

open Paper4ProgressionDetectionIndex

noncomputable section

abbrev localRingAtPrime {p : ℕ} (hp : p.Prime) :=
  Localization.AtPrime (primePoint hp).asIdeal

abbrev localPrimeImage {p : ℕ} (hp : p.Prime) : localRingAtPrime hp :=
  algebraMap ℤ (localRingAtPrime hp) (p : ℤ)

theorem localPrimeImage_ne_zero {p : ℕ} (hp : p.Prime) : localPrimeImage hp ≠ 0 := by
  have hInjective :=
    IsLocalization.injective (localRingAtPrime hp) (primePoint hp).asIdeal.primeCompl_le_nonZeroDivisors
  intro hZero
  apply (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℤ) ≠ 0)
  apply hInjective
  simpa only [map_zero] using hZero

theorem localPrimeImage_not_isUnit {p : ℕ} (hp : p.Prime) : ¬ IsUnit (localPrimeImage hp) := by
  have hMem : (p : ℤ) ∈ (primePoint hp).asIdeal := by
    rw [primePoint_asIdeal]
    exact Ideal.mem_span_singleton.mpr (dvd_refl _)
  intro hUnit
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (localRingAtPrime hp)
    (primePoint hp).asIdeal (p : ℤ)).mp hUnit hMem

/-- The actual localization of the intersection, at M = p and k = 2. -/
theorem localized_intersection_at_prime_and_square {p : ℕ} (hp : p.Prime) :
    (Ideal.span ({(p : ℤ)} : Set ℤ) ⊓ Ideal.span ({(p : ℤ) ^ 2} : Set ℤ)).map
      (algebraMap ℤ (localRingAtPrime hp)) = Ideal.span {localPrimeImage hp ^ 2} := by
  have hLe : Ideal.span ({(p : ℤ) ^ 2} : Set ℤ) ≤ Ideal.span ({(p : ℤ)} : Set ℤ) :=
    Ideal.span_singleton_le_span_singleton.mpr ⟨p, pow_two _⟩
  rw [inf_eq_right.mpr hLe, Ideal.map_span, Set.image_singleton, map_pow]

theorem localized_square_span_ne_prime_span {p : ℕ} (hp : p.Prime) :
    Ideal.span {localPrimeImage hp ^ 2} ≠ Ideal.span {localPrimeImage hp} := by
  let x := localPrimeImage hp
  intro h
  have hMember : x ∈ Ideal.span ({x} : Set (localRingAtPrime hp)) :=
    Ideal.subset_span (by simp)
  change Ideal.span {x ^ 2} = Ideal.span {x} at h
  rw [← h, Ideal.mem_span_singleton] at hMember
  obtain ⟨r, hr⟩ := hMember
  have hMul : x * 1 = x * (x * r) := by
    calc
      x * 1 = x := mul_one _
      _ = x ^ 2 * r := hr
      _ = x * (x * r) := by rw [pow_two, mul_assoc]
  have hInverse : x * r = 1 := (mul_left_cancel₀ (localPrimeImage_ne_zero hp) hMul).symm
  exact localPrimeImage_not_isUnit hp (IsUnit.of_mul_eq_one r hInverse)

/-- The exponent printed on p. 83 yields a genuinely different ideal
after base change to ℤ localized at (p). -/
theorem localized_kernel_printed_minimum_refuted {p : ℕ} (hp : p.Prime) :
    (Ideal.span ({(p : ℤ)} : Set ℤ) ⊓ Ideal.span ({(p : ℤ) ^ 2} : Set ℤ)).map
      (algebraMap ℤ (localRingAtPrime hp)) ≠
      Ideal.span {localPrimeImage hp ^ min (padicValInt p (p : ℤ)) 2} := by
  rw [localized_intersection_at_prime_and_square hp, padicValInt.self hp.one_lt,
    show min (1 : ℕ) 2 = 1 by decide, pow_one]
  exact localized_square_span_ne_prime_span hp

end

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``localPrimeImage_ne_zero, ``localPrimeImage_not_isUnit,
      ``localized_intersection_at_prime_and_square, ``localized_square_span_ne_prime_span,
      ``localized_kernel_printed_minimum_refuted] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter (fun axiomName ↦ !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"

end ManuscriptAudit.Paper3LocalizedKernelThickness
