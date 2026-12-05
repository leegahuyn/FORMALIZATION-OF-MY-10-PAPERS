import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.Paper4NativeTorPrimeSupport
import PrimalitySheafVerification.ManuscriptAudit.Paper4OverlapResidueSize

/-!
# Cardinality of the native degree-one Tor obstruction

The residue sizes transfer along the actual integral derived Tor
isomorphism. In particular, fixing the progression alone cannot bound
these orders if its overlap profile is unconstrained.
-/

namespace ManuscriptAudit.Paper4OverlapTorSize

open CategoryTheory
open Paper4NativeTorPrimeSupport Paper4OverlapResidueSize

noncomputable section

theorem obstruction_card_eq_gcd {m p k : ℕ} (hm : 0 < m) (hp : 0 < p) :
    Nat.card (obstruction m p k) = Nat.gcd m (p ^ k) := by
  let e := IntCyclicDerivedTorGcd.torOneIsoGcdResidues m (p ^ k) hm (pow_pos hp k)
  exact (Nat.card_congr e.toLinearEquiv.toEquiv).trans (residue_card_eq_gcd hm)

theorem obstruction_card_le_coefficient {m p k : ℕ} (hm : 0 < m) (hp : 0 < p) :
    Nat.card (obstruction m p k) ≤ m := by
  rw [obstruction_card_eq_gcd hm hp]
  exact Nat.le_of_dvd hm (Nat.gcd_dvd_left _ _)

theorem fixed_progression_obstruction_card_unbounded (B : ℕ) :
    ∃ k > 0, (7 : ℕ).Prime ∧ 7 ≡ 1 [MOD 3] ∧ ¬ 7 ∣ (1 : ℕ) ∧
      B < Nat.card (obstruction (7 ^ k) 7 k) := by
  obtain ⟨k, hk, hp, hClass, hD, hLarge⟩ := fixed_progression_residue_card_unbounded B
  rw [residue_card_eq_gcd (pow_pos hp.pos k)] at hLarge
  exact ⟨k, hk, hp, hClass, hD, by
    rw [obstruction_card_eq_gcd (pow_pos hp.pos k) hp.pos]
    exact hLarge⟩

end

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``obstruction_card_eq_gcd, ``obstruction_card_le_coefficient,
      ``fixed_progression_obstruction_card_unbounded] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"

end ManuscriptAudit.Paper4OverlapTorSize
