import Lean.Util.CollectAxioms
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The equalizer kernel under p-adic completion

At the prime p, the intersection of the two extended modulus ideals
has exponent max(vₚ(M), k). Extending the actual intersection from ℤ
gives the same ideal. Its quotient is the native p-adic reduction at
that exponent. This is the completion calculation for the kernel
displayed in Paper 3, physical pp. 82–83.
-/

namespace ManuscriptAudit.Paper3CompletedKernelThickness

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem completed_int_valuation (M : ℤ) :
    (M : ℤ_[p]).valuation = padicValInt p M := by
  simp [PadicInt.valuation]

private theorem completed_int_factor {M : ℤ} (hM : M ≠ 0) :
    ∃ u : ℤ_[p]ˣ, (M : ℤ_[p]) = (u : ℤ_[p]) * (p : ℤ_[p]) ^ padicValInt p M := by
  have hNonzero : (M : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hM
  exact ⟨PadicInt.unitCoeff hNonzero,
    by simpa only [completed_int_valuation] using PadicInt.unitCoeff_spec hNonzero⟩

theorem extended_integer_ideal_eq_valuation_power {M : ℤ} (hM : M ≠ 0) :
    (Ideal.span ({M} : Set ℤ)).map (Int.castRingHom ℤ_[p]) =
      Ideal.span {(p : ℤ_[p]) ^ padicValInt p M} := by
  obtain ⟨u, hFactor⟩ := completed_int_factor (p := p) hM
  rw [Ideal.map_span, Set.image_singleton]
  symm
  apply Ideal.span_singleton_eq_span_singleton.mpr
  exact ⟨u, (mul_comm _ _).trans hFactor.symm⟩

theorem prime_power_ideals_intersection (a b : ℕ) :
    (Ideal.span ({(p : ℤ_[p]) ^ a} : Set ℤ_[p]) ⊓
      Ideal.span ({(p : ℤ_[p]) ^ b} : Set ℤ_[p])) =
      Ideal.span {(p : ℤ_[p]) ^ max a b} := by
  ext x
  by_cases hx : x = 0
  · simp [hx]
  · simp only [Ideal.mem_inf, PadicInt.mem_span_pow_iff_le_valuation x hx, max_le_iff]

/-- Intersecting the two extended ideals takes the larger local exponent. -/
theorem extended_modulus_ideals_intersection {M : ℤ} (hM : M ≠ 0) (k : ℕ) :
    (Ideal.span ({M} : Set ℤ)).map (Int.castRingHom ℤ_[p]) ⊓
      (Ideal.span ({(p : ℤ) ^ k} : Set ℤ)).map (Int.castRingHom ℤ_[p]) =
      Ideal.span {(p : ℤ_[p]) ^ max (padicValInt p M) k} := by
  have hP : Int.castRingHom ℤ_[p] (p : ℤ) = (p : ℤ_[p]) := by
    change ((p : ℤ) : ℤ_[p]) = (p : ℤ_[p])
    exact Int.cast_natCast p
  rw [extended_integer_ideal_eq_valuation_power hM, Ideal.map_span, Set.image_singleton,
    map_pow, hP, prime_power_ideals_intersection]

/-- The actual extension of the integer kernel ideal to ℤₚ. -/
def completedOverlapKernel (M : ℤ) (k : ℕ) : Ideal ℤ_[p] :=
  (Ideal.span ({M} : Set ℤ) ⊓ Ideal.span ({(p : ℤ) ^ k} : Set ℤ)).map
    (Int.castRingHom ℤ_[p])

/-- Extending the actual integer intersection gives the same maximal
power, without replacing the extension by the intersection by definition. -/
theorem completed_overlap_kernel_eq_maximum {M : ℤ} (hM : M ≠ 0) (k : ℕ) :
    completedOverlapKernel (p := p) M k =
      Ideal.span {(p : ℤ_[p]) ^ max (padicValInt p M) k} := by
  apply le_antisymm
  · rw [← extended_modulus_ideals_intersection hM k]
    exact le_inf (Ideal.map_mono inf_le_left) (Ideal.map_mono inf_le_right)
  · apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    let v := padicValInt p M
    let r := max v k
    let z : ℤ := M * (p : ℤ) ^ (r - v)
    have hRV : v + (r - v) = r := Nat.add_sub_of_le (le_max_left v k)
    have hRK : k + (r - k) = r := Nat.add_sub_of_le (le_max_right v k)
    obtain ⟨q, hSource⟩ := padicValInt_dvd (p := p) M
    have hz : z = (p : ℤ) ^ r * q := by
      calc
        z = ((p : ℤ) ^ v * q) * (p : ℤ) ^ (r - v) :=
          congrArg (fun t : ℤ ↦ t * (p : ℤ) ^ (r - v)) hSource
        _ = ((p : ℤ) ^ v * (p : ℤ) ^ (r - v)) * q := by ac_rfl
        _ = (p : ℤ) ^ r * q := by rw [← pow_add, hRV]
    have hzMod : z ∈ Ideal.span ({M} : Set ℤ) :=
      Ideal.mem_span_singleton.mpr ⟨(p : ℤ) ^ (r - v), rfl⟩
    have hzPower : z ∈ Ideal.span ({(p : ℤ) ^ k} : Set ℤ) := by
      apply Ideal.mem_span_singleton.mpr
      refine ⟨(p : ℤ) ^ (r - k) * q, ?_⟩
      rw [hz, ← mul_assoc, ← pow_add, hRK]
    have hzCompleted : (z : ℤ_[p]) ∈ completedOverlapKernel (p := p) M k :=
      Ideal.mem_map_of_mem (Int.castRingHom ℤ_[p]) ⟨hzMod, hzPower⟩
    obtain ⟨u, hUnit⟩ := completed_int_factor (p := p) hM
    have hzValue : (z : ℤ_[p]) = (u : ℤ_[p]) * (p : ℤ_[p]) ^ r := by
      calc
        (z : ℤ_[p]) = (M : ℤ_[p]) * (p : ℤ_[p]) ^ (r - v) := by
          simp only [z, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
        _ = ((u : ℤ_[p]) * (p : ℤ_[p]) ^ v) * (p : ℤ_[p]) ^ (r - v) :=
          congrArg (fun t : ℤ_[p] ↦ t * (p : ℤ_[p]) ^ (r - v)) hUnit
        _ = (u : ℤ_[p]) * (p : ℤ_[p]) ^ r := by rw [mul_assoc, ← pow_add, hRV]
    rw [hzValue] at hzCompleted
    change (p : ℤ_[p]) ^ r ∈ completedOverlapKernel (p := p) M k
    simpa only [Units.inv_mul_cancel_left] using
      (completedOverlapKernel (p := p) M k).mul_mem_left (↑(u⁻¹) : ℤ_[p]) hzCompleted

theorem completion_commutes_with_modulus_intersection {M : ℤ} (hM : M ≠ 0) (k : ℕ) :
    completedOverlapKernel (p := p) M k =
      (Ideal.span ({M} : Set ℤ)).map (Int.castRingHom ℤ_[p]) ⊓
      (Ideal.span ({(p : ℤ) ^ k} : Set ℤ)).map (Int.castRingHom ℤ_[p]) :=
  (completed_overlap_kernel_eq_maximum hM k).trans (extended_modulus_ideals_intersection hM k).symm

theorem completed_overlap_kernel_eq_native_reduction_kernel {M : ℤ} (hM : M ≠ 0) (k : ℕ) :
    completedOverlapKernel (p := p) M k =
      RingHom.ker (PadicInt.toZModPow (p := p) (max (padicValInt p M) k)) := by
  rw [completed_overlap_kernel_eq_maximum hM k, PadicInt.ker_toZModPow]

/-- The quotient of ℤₚ by the completed actual kernel is the native
residue ring modulo the corresponding maximal power. -/
def completed_overlap_quotient_equiv {M : ℤ} (hM : M ≠ 0) (k : ℕ) :
    (ℤ_[p] ⧸ completedOverlapKernel (p := p) M k) ≃+*
      ZMod (p ^ max (padicValInt p M) k) := by
  let n := max (padicValInt p M) k
  let reduction : ℤ_[p] →+* ZMod (p ^ n) := PadicInt.toZModPow n
  have hKer : completedOverlapKernel (p := p) M k = RingHom.ker reduction :=
    completed_overlap_kernel_eq_native_reduction_kernel hM k
  exact (Ideal.quotEquivOfEq hKer).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective reduction))


/-- The actual principal powers in ℤₚ form a strictly descending chain. -/
theorem prime_power_ideal_le_iff (a b : ℕ) :
    Ideal.span ({(p : ℤ_[p]) ^ a} : Set ℤ_[p]) ≤
      Ideal.span ({(p : ℤ_[p]) ^ b} : Set ℤ_[p]) ↔ b ≤ a := by
  have hp : (p : ℤ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [Ideal.span_le, Set.singleton_subset_iff]
  change (p : ℤ_[p]) ^ a ∈ Ideal.span ({(p : ℤ_[p]) ^ b} : Set ℤ_[p]) ↔ b ≤ a
  rw [PadicInt.mem_span_pow_iff_le_valuation _ (pow_ne_zero _ hp),
    PadicInt.valuation_pow, PadicInt.valuation_p, mul_one]

theorem prime_power_ideals_eq_iff (a b : ℕ) :
    Ideal.span ({(p : ℤ_[p]) ^ a} : Set ℤ_[p]) =
      Ideal.span ({(p : ℤ_[p]) ^ b} : Set ℤ_[p]) ↔ a = b := by
  constructor
  · intro h
    exact le_antisymm ((prime_power_ideal_le_iff (p := p) b a).mp h.ge)
      ((prime_power_ideal_le_iff (p := p) a b).mp h.le)
  · rintro rfl
    rfl

/-- The printed minimum exponent describes the completed kernel precisely
when the two exponents coincide. -/
theorem completed_overlap_kernel_eq_printed_minimum_iff {M : ℤ} (hM : M ≠ 0) (k : ℕ) :
    completedOverlapKernel (p := p) M k =
      Ideal.span ({(p : ℤ_[p]) ^ min (padicValInt p M) k} : Set ℤ_[p]) ↔
      padicValInt p M = k := by
  rw [completed_overlap_kernel_eq_maximum hM k, prime_power_ideals_eq_iff]
  constructor
  · intro h
    apply le_antisymm
    · exact (le_max_left _ _).trans (h.le.trans (min_le_right _ _))
    · exact (le_max_right _ _).trans (h.le.trans (min_le_left _ _))
  · intro h
    simp [h]

section Three

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- For M = 6 and 3² = 9 the actual completed kernel is generated by 3².
The printed minimum would give exponent one. -/
theorem printed_six_nine_completed_minimum_refuted :
    completedOverlapKernel (p := 3) 6 2 = Ideal.span ({((3 : ℕ) : ℤ_[3]) ^ 2} : Set ℤ_[3]) ∧
      completedOverlapKernel (p := 3) 6 2 ≠
        Ideal.span ({((3 : ℕ) : ℤ_[3]) ^ min (padicValInt 3 (6 : ℤ)) 2} : Set ℤ_[3]) := by
  have hSix : padicValInt 3 (6 : ℤ) = 1 := by
    have hTwo : padicValInt 3 (2 : ℤ) = 0 :=
      padicValInt.eq_zero_of_not_dvd (by decide)
    calc
      padicValInt 3 (6 : ℤ) = padicValInt 3 ((3 : ℤ) * 2) := rfl
      _ = padicValInt 3 (3 : ℤ) + padicValInt 3 (2 : ℤ) :=
        padicValInt.mul (by decide) (by decide)
      _ = 1 := by
        change padicValInt 3 ((3 : ℕ) : ℤ) + padicValInt 3 (2 : ℤ) = 1
        rw [padicValInt_self, hTwo, add_zero]
  have hM : (6 : ℤ) ≠ 0 := by decide
  constructor
  · simpa only [hSix, max_eq_right (by decide : 1 ≤ 2)] using
      (completed_overlap_kernel_eq_maximum (p := 3) hM 2)
  · intro h
    have hVal := (completed_overlap_kernel_eq_printed_minimum_iff (p := 3) hM 2).mp h
    exact (by decide : (1 : ℕ) ≠ 2) (hSix.symm.trans hVal)

end Three

end

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``completed_int_valuation, ``extended_integer_ideal_eq_valuation_power,
      ``prime_power_ideals_intersection, ``extended_modulus_ideals_intersection,
      ``completed_overlap_kernel_eq_maximum, ``completion_commutes_with_modulus_intersection,
      ``completed_overlap_kernel_eq_native_reduction_kernel, ``completed_overlap_quotient_equiv,
      ``prime_power_ideal_le_iff, ``prime_power_ideals_eq_iff,
      ``completed_overlap_kernel_eq_printed_minimum_iff, ``printed_six_nine_completed_minimum_refuted] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter (fun axiomName ↦ !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"

end ManuscriptAudit.Paper3CompletedKernelThickness
