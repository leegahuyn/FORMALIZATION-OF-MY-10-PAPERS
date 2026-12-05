import Lean.Util.CollectAxioms
import Mathlib.Data.ZMod.Basic

/-!
# The actual residue pairs in Paper 4's two worked examples

The simultaneous residue equations are checked in the stated cyclic rings.
For (6,9), the pair (5,2) is compatible and has the lift 11 mod 18. Its
gcd obstruction is zero, including for the displayed 3 mod 18 reduced
modulo 3. For (10,9) and target 1 mod 90, the proposed pair (1 mod 10,
0 mod 9) instead lifts to 81 mod 90.
-/

namespace ManuscriptAudit.Paper4PrintedOverlapExamples

def sixOfEighteen : ZMod 18 →+* ZMod 6 :=
  ZMod.castHom (by decide : 6 ∣ 18) (ZMod 6)

def nineOfEighteen : ZMod 18 →+* ZMod 9 :=
  ZMod.castHom (by decide : 9 ∣ 18) (ZMod 9)

def tenOfNinety : ZMod 90 →+* ZMod 10 :=
  ZMod.castHom (by decide : 10 ∣ 90) (ZMod 10)

def nineOfNinety : ZMod 90 →+* ZMod 9 :=
  ZMod.castHom (by decide : 9 ∣ 90) (ZMod 9)

/-- The actual gcd-residue difference of the printed noncoprime pair is zero. -/
theorem six_nine_printed_pair_has_zero_gcd_obstruction :
    ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) 5 -
      ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) 2 = 0 := by
  decide

/-- The displayed comparison of 3 mod 18 to the gcd quotient gives zero. -/
theorem six_nine_printed_three_reduces_to_zero :
    ZMod.castHom (by decide : 3 ∣ 18) (ZMod 3) 3 = 0 := by
  decide

theorem six_nine_printed_pair_lifts_exactly_to_eleven :
    ∀ r : ZMod 18, sixOfEighteen r = 5 ∧ nineOfEighteen r = 2 ↔ r = 11 := by
  decide

/-- At the target r = 1, the proposed local pair has lift 81 modulo 90. -/
theorem ten_nine_printed_pair_at_one_lifts_exactly_to_eighty_one :
    ∀ r : ZMod 90, tenOfNinety r = tenOfNinety 1 ∧ nineOfNinety r = 0 ↔ r = 81 := by
  decide

theorem ten_nine_printed_choice_does_not_lift_one :
    ¬ (tenOfNinety 1 = tenOfNinety 1 ∧ nineOfNinety 1 = 0) := by
  decide

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``six_nine_printed_pair_has_zero_gcd_obstruction,
      ``six_nine_printed_three_reduces_to_zero, ``six_nine_printed_pair_lifts_exactly_to_eleven,
      ``ten_nine_printed_pair_at_one_lifts_exactly_to_eighty_one,
      ``ten_nine_printed_choice_does_not_lift_one] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter (fun axiomName ↦ !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"

end ManuscriptAudit.Paper4PrintedOverlapExamples
