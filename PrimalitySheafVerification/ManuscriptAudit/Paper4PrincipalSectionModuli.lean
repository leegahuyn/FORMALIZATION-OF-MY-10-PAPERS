import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.Paper4PrincipalOpenTorComparison

/-! The section and overlap moduli printed on physical page 143
cannot all refer to one presheaf on the actual principal opens. -/

namespace ManuscriptAudit.Paper4PrincipalSectionModuli

open CategoryTheory Opposite TopologicalSpace
open Paper4PrincipalOpenTorComparison (principalOpens_le_primePower_of_dvd)

noncomputable section

/-- When the opens are nested, the two indicated section identifications
force the larger arithmetic modulus to equal the original modulus. -/
theorem sectionModuli_force_power_dvd
    (F : (Opens (PrimeSpectrum ℤ))ᵒᵖ ⥤ AddCommGrpCat.{0})
    {m p k : ℕ} (hm : 0 < m) (hp : p.Prime) (hk : 0 < k) (h : p ∣ m)
    (hU : Nonempty (F.obj (op (PrimeSpectrum.basicOpen (m : ℤ))) ≃+ ZMod m))
    (hI : Nonempty (F.obj (op (PrimeSpectrum.basicOpen (m : ℤ) ⊓
      PrimeSpectrum.basicOpen ((p : ℤ) ^ k))) ≃+ ZMod (m.lcm (p ^ k)))) :
    p ^ k ∣ m := by
  have hOpen := inf_eq_left.mpr (principalOpens_le_primePower_of_dvd h hk)
  rw [hOpen] at hI
  obtain ⟨eU⟩ := hU
  obtain ⟨eI⟩ := hI
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero (m.lcm (p ^ k)) := ⟨(Nat.lcm_pos hm (pow_pos hp.pos k)).ne'⟩
  have hCard : Nat.card (ZMod m) = Nat.card (ZMod (m.lcm (p ^ k))) :=
    Nat.card_congr (eU.symm.trans eI).toEquiv
  simp only [Nat.card_eq_fintype_card, ZMod.card] at hCard
  rw [hCard]
  exact Nat.dvd_lcm_right _ _

/-- With M=6 and p^k=9, even the displayed first-open and overlap terms
already contradict the actual principal-open geometry. -/
theorem printed_sectionModuli_refuted (F : (Opens (PrimeSpectrum ℤ))ᵒᵖ ⥤ AddCommGrpCat.{0}) :
    ¬ (Nonempty (F.obj (op (PrimeSpectrum.basicOpen (6 : ℤ))) ≃+ ZMod 6) ∧
       Nonempty (F.obj (op (PrimeSpectrum.basicOpen (6 : ℤ) ⊓
         PrimeSpectrum.basicOpen ((3 : ℤ) ^ 2))) ≃+ ZMod 18)) := by
  rintro ⟨hU, hI⟩
  have h := sectionModuli_force_power_dvd F (m := 6) (p := 3) (k := 2)
    (by decide) (by decide) (by decide) (by decide) hU hI
  exact (by decide : ¬ 3 ^ 2 ∣ 6) h

end

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``sectionModuli_force_power_dvd, ``printed_sectionModuli_refuted] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"

end ManuscriptAudit.Paper4PrincipalSectionModuli
