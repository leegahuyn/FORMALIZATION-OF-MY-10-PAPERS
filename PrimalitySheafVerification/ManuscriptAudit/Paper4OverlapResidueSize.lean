import Lean.Util.CollectAxioms
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq

/-!
# Size of the printed residue obstruction

The manuscript's size is bounded by M if M is fixed. There is no bound
depending only on the progression when M and the prime power are allowed
to vary independently. The example fixes AP(1,3), its prime 7, and the
discriminant 1, and varies M = 7^k. This concerns the unlocalized residue
obstruction with no imposed CRT coprimality condition.
-/

namespace ManuscriptAudit.Paper4OverlapResidueSize

noncomputable section

/-- The cardinality of the printed cyclic residue obstruction. -/
theorem residue_card_eq_gcd {m p k : ℕ} (hm : 0 < m) :
    Nat.card (ZMod (Nat.gcd m (p ^ k))) = Nat.gcd m (p ^ k) := by
  letI : NeZero (Nat.gcd m (p ^ k)) := ⟨(Nat.gcd_pos_of_pos_left (p ^ k) hm).ne'⟩
  rw [Nat.card_eq_fintype_card, ZMod.card]

theorem residue_card_le_coefficient {m p k : ℕ} (hm : 0 < m) :
    Nat.card (ZMod (Nat.gcd m (p ^ k))) ≤ m := by
  rw [residue_card_eq_gcd hm]
  exact Nat.le_of_dvd hm (Nat.gcd_dvd_left _ _)

theorem diagonal_residue_card {p : ℕ} (hp : 0 < p) (k : ℕ) :
    Nat.card (ZMod (Nat.gcd (p ^ k) (p ^ k))) = p ^ k := by
  rw [residue_card_eq_gcd (pow_pos hp k), Nat.gcd_self]

theorem fixed_progression_residue_card_unbounded (B : ℕ) :
    ∃ k > 0, (7 : ℕ).Prime ∧ 7 ≡ 1 [MOD 3] ∧ ¬ 7 ∣ (1 : ℕ) ∧
      B < Nat.card (ZMod (Nat.gcd (7 ^ k) (7 ^ k))) := by
  refine ⟨B + 1, Nat.succ_pos _, by decide, by decide, by decide, ?_⟩
  rw [diagonal_residue_card (p := 7) (by decide)]
  induction B with
  | zero => decide
  | succ n ih =>
    rw [show n.succ + 1 = (n + 1) + 1 by omega, pow_succ]
    omega

end

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``residue_card_eq_gcd, ``residue_card_le_coefficient, ``diagonal_residue_card,
      ``fixed_progression_residue_card_unbounded] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"

end ManuscriptAudit.Paper4OverlapResidueSize
