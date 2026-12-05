import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.Paper4ExceptionalDirichletDensity
import PrimalitySheafVerification.ManuscriptAudit.Paper4NativeTorPrimeSupport

/-!
# Dirichlet limits for the actual degree-one Tor detector

The density limits apply directly to the primes where the native integral
Tor object is zero or nonzero, using the manuscript's all-prime denominator.
The discriminant term records the independent divisibility condition.
-/

namespace ManuscriptAudit.Paper4NativeTorDirichletDensity

open CategoryTheory CategoryTheory.Limits Filter Topology
open Paper4ExceptionalDirichletDensity Paper4LiteralDirichletDensity Paper4NativeTorPrimeSupport

noncomputable section

def detectorSupportSeries (m d k : ℕ) (s : ℝ) : ℝ := by
  classical
  exact ∑' p : ℕ, if p.Prime ∧ (¬ IsZero (obstruction m p k) ∨ p ∣ d)
    then (p : ℝ) ^ (-s) else 0

def detectorGoodProgressionSeries (a q m d k : ℕ) (s : ℝ) : ℝ := by
  classical
  exact ∑' p : ℕ, if p.Prime ∧ (p ≡ a [MOD q]) ∧ IsZero (obstruction m p k) ∧ ¬ p ∣ d
    then (p : ℝ) ^ (-s) else 0

theorem detectorSupportSeries_eq_exceptionalWeight {m d k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (s : ℝ) :
    detectorSupportSeries m d k s = exceptionalWeight m d s := by
  classical
  unfold detectorSupportSeries exceptionalWeight
  apply tsum_congr
  intro p
  by_cases hp : p.Prime
  · simp [hp, obstruction_isZero_iff hm hp hk]
  · simp [hp]

/-- The actual nonzero Tor support, together with discriminant primes, has
zero density for the denominator used in the manuscript. -/
theorem detector_support_dirichlet_density_zero {m d k : ℕ}
    (hm : 0 < m) (hd : d ≠ 0) (hk : 0 < k) :
    Tendsto (fun s ↦ detectorSupportSeries m d k s / allPrimeSeriesOutside ∅ s)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  simpa only [detectorSupportSeries_eq_exceptionalWeight hm hk] using
    exceptional_literal_dirichlet_density hm.ne' hd ∅

/-- Every reduced progression retains its literal Dirichlet density after
requiring actual Tor vanishing and excluding discriminant primes. -/
theorem detector_good_progression_dirichlet_density {a q m d k : ℕ} [NeZero q]
    (ha : a.Coprime q) (hm : 0 < m) (hd : d ≠ 0) (hk : 0 < k) :
    Tendsto (fun s ↦ detectorGoodProgressionSeries a q m d k s / allPrimeSeriesOutside ∅ s)
      (𝓝[>] (1 : ℝ)) (𝓝 ((q.totient : ℝ)⁻¹)) := by
  have h := good_progression_literal_dirichlet_density ha hm.ne' hd
  apply h.congr
  intro s
  have hAll : allPrimeSeriesOutside ∅ s =
      ∑' p : ℕ, if p.Prime then (p : ℝ) ^ (-s) else 0 := by
    simp [allPrimeSeriesOutside]
  rw [hAll]
  unfold detectorGoodProgressionSeries
  congr 1
  apply tsum_congr
  intro p
  by_cases hp : p.Prime
  · simp [hp, obstruction_isZero_iff hm hp hk]
  · simp [hp]

/-- A genuine nonzero obstruction can occur at a prime even though the
entire detector support has Dirichlet density zero. -/
theorem nonzero_native_obstruction_with_zero_density :
    ¬ IsZero (obstruction 2 2 1) ∧
      Tendsto (fun s ↦ detectorSupportSeries 2 1 1 s / allPrimeSeriesOutside ∅ s)
        (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have hTwo : (2 : ℕ).Prime := by decide
  have hM : 0 < (2 : ℕ) := by decide
  have hK : 0 < (1 : ℕ) := by decide
  refine ⟨?_, detector_support_dirichlet_density_zero hM one_ne_zero hK⟩
  intro h
  exact (obstruction_isZero_iff hM hTwo hK).mp h (dvd_refl _)

end

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``detectorSupportSeries_eq_exceptionalWeight, ``detector_support_dirichlet_density_zero,
      ``detector_good_progression_dirichlet_density, ``nonzero_native_obstruction_with_zero_density] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"

end ManuscriptAudit.Paper4NativeTorDirichletDensity
