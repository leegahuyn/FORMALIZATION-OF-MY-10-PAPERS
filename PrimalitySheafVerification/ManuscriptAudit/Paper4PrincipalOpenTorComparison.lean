import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.Paper4NativeTorPrimeSupport
import PrimalitySheafVerification.ManuscriptAudit.TwoOpenDerivedComparison

/-!
# Principal-open Čech versus integral Tor at any shared prime

For a prime p dividing M and positive k, D(M) lies inside D(p^k),
so the actual restriction difference is onto for every abelian presheaf.
The native integral Tor obstruction is nonzero under the same hypotheses.
-/

namespace ManuscriptAudit.Paper4PrincipalOpenTorComparison

open CategoryTheory Opposite TopologicalSpace
open Paper4NativeTorPrimeSupport TwoOpenDerivedComparison

noncomputable section

/-- The actual principal opens are nested at every shared prime. -/
theorem principalOpens_le_primePower_of_dvd {m p k : ℕ} (h : p ∣ m) (hk : 0 < k) :
    PrimeSpectrum.basicOpen (m : ℤ) ≤ PrimeSpectrum.basicOpen ((p : ℤ) ^ k) := by
  rw [PrimeSpectrum.basicOpen_pow (p : ℤ) k hk]
  exact principalOpens_le_of_dvd (Int.natCast_dvd_natCast.mpr h)

/-- The actual Čech cokernel cannot agree with the nonzero integral Tor
on any shared-prime pair, including the pair printed in Paper 4. -/
theorem principalOpen_cech_not_sharedPrimeTor
    (F : (Opens (PrimeSpectrum ℤ))ᵒᵖ ⥤ AddCommGrpCat.{0})
    {m p k : ℕ} (hm : 0 < m) (hp : p.Prime) (hk : 0 < k) (h : p ∣ m) :
    ¬ Nonempty
      (((F.obj (op (PrimeSpectrum.basicOpen (m : ℤ) ⊓
          PrimeSpectrum.basicOpen ((p : ℤ) ^ k)))) ⧸
        (twoOpenDifferential F (PrimeSpectrum.basicOpen (m : ℤ))
          (PrimeSpectrum.basicOpen ((p : ℤ) ^ k))).range) ≃+ obstruction m p k) := by
  letI := twoOpenCech1_subsingleton_of_le F (principalOpens_le_primePower_of_dvd h hk)
  rintro ⟨e⟩
  have hSub : Subsingleton (obstruction m p k) := e.symm.injective.subsingleton
  exact (obstruction_isZero_iff hm hp hk).mp (ModuleCat.isZero_iff_subsingleton.mpr hSub) h

end

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``principalOpens_le_primePower_of_dvd, ``principalOpen_cech_not_sharedPrimeTor] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"

end ManuscriptAudit.Paper4PrincipalOpenTorComparison
