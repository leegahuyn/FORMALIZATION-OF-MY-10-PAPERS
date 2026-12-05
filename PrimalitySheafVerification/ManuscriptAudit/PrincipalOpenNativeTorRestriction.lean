import Lean.Util.CollectAxioms
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Int.Basic
import PrimalitySheafVerification.ManuscriptAudit.Paper4NativeTorPrimeSupport

/-!
# Native Tor under restriction to a principal open

The stability boxes in Paper 3 (physical pp. 76, 78–79) and Paper 4
(physical p. 115) describe the Tor readout as preserved under principal
restriction. In the actual ring of sections on D(f), a prime divisor of
f becomes a unit. This kills the corresponding prime-power residue
module and the associated Tor object, even when the integral Tor object
was nonzero. Functorial base change is compatible with that vanishing.
-/

namespace ManuscriptAudit.PrincipalOpenNativeTorRestriction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry
open Paper4NativeTorPrimeSupport

noncomputable section

/-- The ring of sections of the actual principal open D(f) of Spec ℤ. -/
abbrev principalOpenRing (f : ℤ) : CommRingCat :=
  Γ(Spec (CommRingCat.of ℤ), PrimeSpectrum.basicOpen f)

/-- The defining ideal of the integer residue fiber after extension
to the actual principal-open ring. -/
def restrictedModulusIdeal (f m : ℤ) : Ideal (principalOpenRing f) :=
  (Ideal.span ({m} : Set ℤ)).map (algebraMap ℤ (principalOpenRing f))

/-- The residue module on the actual principal open. -/
abbrev restrictedResidue (f m : ℤ) : ModuleCat.{0} (principalOpenRing f) :=
  ModuleCat.of (principalOpenRing f) ((principalOpenRing f) ⧸ restrictedModulusIdeal f m)

/-- The genuine left-derived tensor of the restricted residue modules. -/
abbrev restrictedTor (f : ℤ) (m p k : ℕ) : ModuleCat.{0} (principalOpenRing f) :=
  ((Tor (ModuleCat.{0} (principalOpenRing f)) 1).obj (restrictedResidue f (m : ℤ))).obj
    (restrictedResidue f ((p : ℤ) ^ k))

theorem restricted_prime_power_ideal_eq_top {f : ℤ} {p : ℕ}
    (hf : (p : ℤ) ∣ f) (k : ℕ) :
    restrictedModulusIdeal f ((p : ℤ) ^ k) = ⊤ := by
  have hP : IsUnit (algebraMap ℤ (principalOpenRing f) (p : ℤ)) :=
    IsLocalization.Away.isUnit_of_dvd (S := principalOpenRing f) f hf
  rw [restrictedModulusIdeal, Ideal.map_span, Set.image_singleton, map_pow]
  exact Ideal.span_singleton_eq_top.mpr (hP.pow k)

theorem restricted_prime_power_residue_isZero {f : ℤ} {p : ℕ}
    (hf : (p : ℤ) ∣ f) (k : ℕ) :
    IsZero (restrictedResidue f ((p : ℤ) ^ k)) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact Ideal.Quotient.subsingleton_iff.mpr (restricted_prime_power_ideal_eq_top hf k)


/-- The actual prime-power residue ring on D(f) is zero exactly when that
open inverts the prime. -/
theorem restricted_prime_power_residue_isZero_iff {f : ℤ} {p k : ℕ}
    (hp : p.Prime) (hk : 0 < k) :
    IsZero (restrictedResidue f ((p : ℤ) ^ k)) ↔ (p : ℤ) ∣ f := by
  constructor
  · intro h
    have hTop := Ideal.Quotient.subsingleton_iff.mp
      (ModuleCat.isZero_iff_subsingleton.mp h)
    change restrictedModulusIdeal f ((p : ℤ) ^ k) = ⊤ at hTop
    rw [restrictedModulusIdeal, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_eq_top] at hTop
    obtain ⟨n, hDiv⟩ := (IsLocalization.Away.algebraMap_isUnit_iff
      (S := principalOpenRing f) f).mp hTop
    exact Int.Prime.dvd_pow' hp ((dvd_pow_self (p : ℤ) hk.ne').trans hDiv)
  · intro hf
    exact restricted_prime_power_residue_isZero hf k

/-- The restricted native Tor object vanishes as soon as p is inverted. -/
theorem restricted_tor_isZero_of_dvd {f : ℤ} (m : ℕ) {p : ℕ}
    (hf : (p : ℤ) ∣ f) (k : ℕ) : IsZero (restrictedTor f m p k) := by
  let F := (tensoringLeft (ModuleCat.{0} (principalOpenRing f))).obj (restrictedResidue f (m : ℤ))
  letI : Projective (restrictedResidue f ((p : ℤ) ^ k)) :=
    (restricted_prime_power_residue_isZero hf k).projective
  exact F.isZero_leftDerived_obj_projective_succ 0 (restrictedResidue f ((p : ℤ) ^ k))

/-- At a shared prime inverted by restriction, the original native
Tor group and the restricted one have different nonvanishing behavior. -/
theorem integral_and_restricted_tor_differ {f : ℤ} {m p k : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hk : 0 < k)
    (hM : p ∣ m) (hf : (p : ℤ) ∣ f) :
    (¬ IsZero (obstruction m p k)) ∧ IsZero (restrictedTor f m p k) := by
  refine ⟨?_, restricted_tor_isZero_of_dvd m hf k⟩
  intro hZero
  exact (obstruction_isZero_iff hm hp hk).mp hZero hM

/-- For the printed moduli 6 and 9, the genuine nonempty open D(3)
has trivial restriction Tor and the integral Tor group is nontrivial. -/
theorem six_nine_native_tor_changes_on_nonempty_D_three :
    (PrimeSpectrum.basicOpen (3 : ℤ) : Set (PrimeSpectrum ℤ)).Nonempty ∧
      (¬ IsZero (obstruction 6 3 2)) ∧ IsZero (restrictedTor 3 6 3 2) := by
  have hOpen : (⊥ : PrimeSpectrum ℤ) ∈ PrimeSpectrum.basicOpen (3 : ℤ) := by
    change (3 : ℤ) ∉ (⊥ : Ideal ℤ)
    simp
  exact ⟨⟨⊥, hOpen⟩, integral_and_restricted_tor_differ (by decide) (by decide)
    (by decide) (by decide) (by decide)⟩

end

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``restricted_prime_power_ideal_eq_top, ``restricted_prime_power_residue_isZero,
      ``restricted_prime_power_residue_isZero_iff, ``restricted_tor_isZero_of_dvd, ``integral_and_restricted_tor_differ,
      ``six_nine_native_tor_changes_on_nonempty_D_three] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter (fun axiomName ↦ !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"

end ManuscriptAudit.PrincipalOpenNativeTorRestriction
