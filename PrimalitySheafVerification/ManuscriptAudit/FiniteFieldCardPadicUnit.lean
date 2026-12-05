import Lean.Util.CollectAxioms
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-! The cardinality of a finite field is a unit over every different
prime-adic integer ring. -/

namespace ManuscriptAudit.FiniteFieldCardPadicUnit

open scoped Padic

/-- Reduction modulo the coefficient prime detects invertibility of the
field cardinality in its prime-adic integer ring. -/
theorem isUnit_card (p l : ℕ) [Fact p.Prime] [Fact l.Prime]
    (E : Type*) [Field E] [Fintype E] [CharP E p] (hpl : p ≠ l) :
    IsUnit (Fintype.card E : ℤ_[l]) := by
  have hmod : (p : ZMod l) ≠ 0 := by
    intro hz
    have hd := (CharP.cast_eq_zero_iff (ZMod l) l p).mp hz
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hd with h | h
    · exact (Fact.out : l.Prime).ne_one h
    · exact hpl h.symm
  have hp : IsUnit (p : ℤ_[l]) := by
    by_contra hu
    have hd := (PadicInt.norm_lt_one_iff_dvd (p : ℤ_[l])).mp (PadicInt.not_isUnit_iff.mp hu)
    obtain ⟨x, hx⟩ := hd
    apply hmod
    have h := congrArg (PadicInt.toZMod (p := l)) hx
    simpa only [map_natCast, map_mul, ZMod.natCast_self, zero_mul] using h
  obtain ⟨n, _, hn⟩ := FiniteField.card E p
  rw [hn, Nat.cast_pow]
  exact hp.pow _

end ManuscriptAudit.FiniteFieldCardPadicUnit

open Lean Elab Command in
run_cmd do
  let name := ``ManuscriptAudit.FiniteFieldCardPadicUnit.isUnit_card
  let ax ← collectAxioms name
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := ax.filter fun n => !allowed.contains n
  unless bad.isEmpty do
    throwError m!"{name} depends on unexpected axioms {bad}"
  logInfo m!"{name} uses {ax}"
