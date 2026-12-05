import Lean.Util.CollectAxioms
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.PrincipalIdealDomain
import PrimalitySheafVerification.ManuscriptAudit.PrincipalOpenNativeTorRestriction

/-!
# The prime-power multiplication kernel on a principal open

These are the actual quotient rings of the actual principal-open section
rings of Spec ℤ. At a prime that survives the restriction, the quotient
class of M/p detects the kernel when p divides M. Coprimality or inverting
p makes the multiplier a unit in the quotient.
-/

namespace ManuscriptAudit.PrincipalOpenResidueKernel

open PrincipalOpenNativeTorRestriction
open scoped nonZeroDivisors

noncomputable section

/-- The integer-to-residue map through Γ(D(f)) and its actual quotient. -/
def restrictedIntegerResidue (f M : ℤ) :
    ℤ →+* ((principalOpenRing f) ⧸ restrictedModulusIdeal f M) :=
  (Ideal.Quotient.mk (restrictedModulusIdeal f M)).comp (algebraMap ℤ (principalOpenRing f))

theorem restrictedIntegerResidue_eq_intCast (f M z : ℤ) :
    restrictedIntegerResidue f M z = (z : (principalOpenRing f) ⧸ restrictedModulusIdeal f M) := by
  simpa using map_intCast (restrictedIntegerResidue f M) z

theorem restrictedIntegerResidue_modulus (f M : ℤ) :
    restrictedIntegerResidue f M M = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_map_of_mem (algebraMap ℤ (principalOpenRing f))
    (Ideal.subset_span (Set.mem_singleton M))

/-- The actual principal-open ring maps to the residue field at every
prime that remains on the open. -/
def principalPrimeResidue {f : ℤ} {p : ℕ} (hp : p.Prime) (hf : ¬ (p : ℤ) ∣ f) :
    principalOpenRing f →+* ZMod p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hF : IsUnit ((f : ℤ) : ZMod p) := isUnit_iff_ne_zero.mpr fun h ↦
    hf ((ZMod.intCast_zmod_eq_zero_iff_dvd f p).mp h)
  exact IsLocalization.Away.lift (S := principalOpenRing f)
    (g := Int.castRingHom (ZMod p)) f hF

theorem principalPrimeResidue_integer {f : ℤ} {p : ℕ} (hp : p.Prime)
    (hf : ¬ (p : ℤ) ∣ f) (z : ℤ) :
    principalPrimeResidue hp hf (algebraMap ℤ (principalOpenRing f) z) = (z : ZMod p) := by
  simp [principalPrimeResidue]

private theorem powers_le_nonZeroDivisors {f : ℤ} (hf : f ≠ 0) :
    Submonoid.powers f ≤ nonZeroDivisors ℤ := by
  rintro _ ⟨n, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n hf)

/-- If p remains on D(f) and divides the nonzero modulus M, the actual
class of M/p is nonzero and killed by every positive power of p. -/
theorem divided_modulus_residue_witness {f M : ℤ} {p k : ℕ}
    (hp : p.Prime) (hf : ¬ (p : ℤ) ∣ f) (hM : M ≠ 0)
    (hMdiv : (p : ℤ) ∣ M) (hk : 0 < k) :
    restrictedIntegerResidue f M (M / (p : ℤ)) ≠ 0 ∧
      ((p : ℤ) ^ k) • restrictedIntegerResidue f M (M / (p : ℤ)) = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hfZero : f ≠ 0 := by
    intro h
    apply hf
    rw [h]
    exact dvd_zero _
  letI : IsDomain (principalOpenRing f) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (principalOpenRing f)
      (powers_le_nonZeroDivisors hfZero)
  let F := algebraMap ℤ (principalOpenRing f)
  have hF : Function.Injective F :=
    IsLocalization.injective (principalOpenRing f) (powers_le_nonZeroDivisors hfZero)
  let w : ℤ := M / (p : ℤ)
  have hFactor : M = (p : ℤ) * w := (Int.mul_ediv_cancel_of_dvd hMdiv).symm
  have hw : w ≠ 0 := by
    intro hw
    exact hM (by simpa only [hw, mul_zero] using hFactor)
  have hwImage : F w ≠ 0 := fun h ↦ hw (hF (h.trans (map_zero F).symm))
  constructor
  · intro hZero
    have hMem : F w ∈ restrictedModulusIdeal f M :=
      Ideal.Quotient.eq_zero_iff_mem.mp hZero
    rw [restrictedModulusIdeal, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton] at hMem
    obtain ⟨r, hr⟩ := hMem
    have hFactorImage : F M = F (p : ℤ) * F w := by
      exact (congrArg F hFactor).trans (map_mul F _ _)
    have hMul : F w * 1 = F w * (F (p : ℤ) * r) := by
      calc
        F w * 1 = F w := mul_one _
        _ = F M * r := hr
        _ = F w * (F (p : ℤ) * r) := by rw [hFactorImage]; ac_rfl
    have hUnit : IsUnit (F (p : ℤ)) :=
      IsUnit.of_mul_eq_one r (mul_left_cancel₀ hwImage hMul).symm
    have hUnitResidue := hUnit.map (principalPrimeResidue hp hf)
    change IsUnit (principalPrimeResidue hp hf (algebraMap ℤ (principalOpenRing f) (p : ℤ)))
      at hUnitResidue
    rw [principalPrimeResidue_integer, show ((p : ℤ) : ZMod p) = 0 from
      (ZMod.intCast_zmod_eq_zero_iff_dvd (p : ℤ) p).mpr (dvd_refl _)] at hUnitResidue
    exact not_isUnit_zero hUnitResidue
  · obtain ⟨r, hr⟩ := dvd_pow_self (p : ℤ) hk.ne'
    have hProduct : (p : ℤ) ^ k * w = M * r := by
      calc
        (p : ℤ) ^ k * w = ((p : ℤ) * r) * w := congrArg (fun a : ℤ ↦ a * w) hr
        _ = ((p : ℤ) * w) * r := by ac_rfl
        _ = M * r := congrArg (fun a : ℤ ↦ a * r) hFactor.symm
    have hImage := congrArg (restrictedIntegerResidue f M) hProduct
    change ((p : ℤ) ^ k) • restrictedIntegerResidue f M w = 0
    rw [zsmul_eq_mul, ← restrictedIntegerResidue_eq_intCast f M ((p : ℤ) ^ k)]
    simpa only [map_mul, restrictedIntegerResidue_modulus, zero_mul] using hImage

/-- The two ways for the multiplier to be a unit in the actual quotient
are that p is inverted by the open or that p is coprime to M. -/
theorem prime_power_unit_in_restricted_residue {f M : ℤ} {p k : ℕ}
    (hp : p.Prime) (h : (p : ℤ) ∣ f ∨ ¬ (p : ℤ) ∣ M) :
    IsUnit (restrictedIntegerResidue f M ((p : ℤ) ^ k)) := by
  rcases h with hf | hM
  · have hUnit : IsUnit (algebraMap ℤ (principalOpenRing f) ((p : ℤ) ^ k)) := by
      rw [map_pow]
      exact (IsLocalization.Away.isUnit_of_dvd (S := principalOpenRing f) f hf).pow k
    exact hUnit.map (Ideal.Quotient.mk (restrictedModulusIdeal f M))
  · have hPrime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hCoprime : IsCoprime ((p : ℤ) ^ k) M :=
      (hPrime.coprime_iff_not_dvd.mpr hM).pow_left
    have hMapped := hCoprime.map (restrictedIntegerResidue f M)
    rw [restrictedIntegerResidue_modulus] at hMapped
    exact isCoprime_zero_right.mp hMapped

/-- Exact criterion for the nonzero kernel of the actual multiplication
map on Γ(D(f))/(M). This is phrased as an integer scalar action so it
can be used directly with the derived tensor kernel description. -/
theorem restricted_prime_power_kernel_nontrivial_iff {f M : ℤ} {p k : ℕ}
    (hp : p.Prime) (hM : M ≠ 0) (hk : 0 < k) :
    (∃ x : restrictedResidue f M, x ≠ 0 ∧ ((p : ℤ) ^ k) • x = 0) ↔
      ¬ (p : ℤ) ∣ f ∧ (p : ℤ) ∣ M := by
  classical
  constructor
  · rintro ⟨x, hx, hKill⟩
    change ((p : ℤ) ^ k) • (x : (principalOpenRing f) ⧸ restrictedModulusIdeal f M) = 0 at hKill
    rw [zsmul_eq_mul, ← restrictedIntegerResidue_eq_intCast f M ((p : ℤ) ^ k)] at hKill
    have hNotUnit : ¬ IsUnit (restrictedIntegerResidue f M ((p : ℤ) ^ k)) := by
      intro hUnit
      exact hx (hUnit.mul_left_cancel (hKill.trans (mul_zero _).symm))
    constructor
    · intro hf
      exact hNotUnit (prime_power_unit_in_restricted_residue hp (Or.inl hf))
    · by_contra hNo
      exact hNotUnit (prime_power_unit_in_restricted_residue hp (Or.inr hNo))
  · rintro ⟨hf, hDiv⟩
    exact ⟨restrictedIntegerResidue f M (M / (p : ℤ)),
      divided_modulus_residue_witness hp hf hM hDiv hk⟩

end

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``restrictedIntegerResidue_eq_intCast, ``restrictedIntegerResidue_modulus,
      ``principalPrimeResidue_integer, ``divided_modulus_residue_witness,
      ``prime_power_unit_in_restricted_residue, ``restricted_prime_power_kernel_nontrivial_iff] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter (fun axiomName ↦ !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"

end ManuscriptAudit.PrincipalOpenResidueKernel
