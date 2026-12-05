import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.CyclicQuotientNativeTor
import PrimalitySheafVerification.ManuscriptAudit.PrincipalOpenNativeTorRestriction

/-!
# Derived principal-open Tor and its scalar kernel

On the actual nonempty principal open of the integer spectrum, the second
residue module has the two-term free resolution by the literal prime-power
scalar. The first derived tensor is the kernel of that scalar on the other
actual residue module, and the higher Tor objects vanish.
-/

namespace ManuscriptAudit.PrincipalOpenNativeTorKernel

open CategoryTheory CategoryTheory.Limits
open PrincipalOpenNativeTorRestriction
open CyclicQuotientNativeTor (quotientModule torOneEquivKernel higher_quotient_isZero)
open scoped MonoidalCategory

noncomputable section

theorem restrictedModulusIdeal_eq_span (f n : ℤ) :
    restrictedModulusIdeal f n =
      Ideal.span ({(n : principalOpenRing f)} : Set (principalOpenRing f)) := by
  rw [restrictedModulusIdeal, Ideal.map_span, Set.image_singleton]

private def quotientIsoRestrictedResidue (f n : ℤ) :
    quotientModule (principalOpenRing f) n ≅ restrictedResidue f n :=
  eqToIso (congrArg
    (fun I : Ideal (principalOpenRing f) =>
      ModuleCat.of (principalOpenRing f) ((principalOpenRing f) ⧸ I))
    (restrictedModulusIdeal_eq_span f n).symm)

private theorem scalar_mul_injective (f n : ℤ) (hf : f ≠ 0) (hn : n ≠ 0) :
    Function.Injective
      (fun x : principalOpenRing f => (n : principalOpenRing f) * x) := by
  let R := principalOpenRing f
  letI : IsDomain R := IsLocalization.Away.isDomain R hf
  have hι : Function.Injective (algebraMap ℤ R) :=
    IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  have hScalar : (n : R) ≠ 0 := by
    change algebraMap ℤ R n ≠ 0
    intro hZero
    exact hn (hι (hZero.trans (map_zero (algebraMap ℤ R)).symm))
  intro x y hxy
  exact mul_left_cancel₀ hScalar hxy

/-- The exact native Tor isomorphism on the actual affine open D(f). -/
def restrictedTorOneIsoKernel {f : ℤ} {m p k : ℕ} (hf : f ≠ 0) (hp : p.Prime) :
    restrictedTor f m p k ≅
      ModuleCat.of (principalOpenRing f)
        (LinearMap.ker (((p : ℤ) ^ k) •
          (LinearMap.id : restrictedResidue f (m : ℤ) →ₗ[principalOpenRing f]
            restrictedResidue f (m : ℤ)))) := by
  let R := principalOpenRing f
  let n : ℤ := (p : ℤ) ^ k
  let A := restrictedResidue f (m : ℤ)
  let F := (Tor (ModuleCat.{0} R) 1).obj A
  have hn : n ≠ 0 := pow_ne_zero k (Int.ofNat_ne_zero.mpr hp.ne_zero)
  exact F.mapIso (quotientIsoRestrictedResidue f n).symm ≪≫
    torOneEquivKernel R A n (scalar_mul_injective f n hf hn)

/-- A literal criterion on elements of the native residue module. -/
theorem restrictedTor_isZero_iff_scalar_injective_at_zero {f : ℤ} {m p k : ℕ}
    (hf : f ≠ 0) (hp : p.Prime) :
    IsZero (restrictedTor f m p k) ↔
      ∀ x : restrictedResidue f (m : ℤ), ((p : ℤ) ^ k) • x = 0 → x = 0 := by
  rw [(restrictedTorOneIsoKernel (m := m) (p := p) (k := k) hf hp).isZero_iff,
    ModuleCat.isZero_iff_subsingleton]
  let A := restrictedResidue f (m : ℤ)
  let D : A →ₗ[principalOpenRing f] A := ((p : ℤ) ^ k) • LinearMap.id
  change Subsingleton ↥D.ker ↔ ∀ x : A, ((p : ℤ) ^ k) • x = 0 → x = 0
  constructor
  · intro h x hx
    have hMem : x ∈ D.ker := LinearMap.mem_ker.mpr hx
    exact congrArg (fun v : ↥D.ker => (v : A)) (h.elim ⟨x, hMem⟩ 0)
  · intro h
    refine ⟨fun x y => Subtype.ext ?_⟩
    exact (h x (LinearMap.mem_ker.mp x.property)).trans
      (h y (LinearMap.mem_ker.mp y.property)).symm

/-- The corresponding actual derived tensor vanishes in every degree at least two. -/
theorem higher_restricted_residue_tor_isZero {f : ℤ} {p : ℕ} (hf : f ≠ 0) (hp : p.Prime)
    (m k j : ℕ) :
    IsZero (((Tor (ModuleCat.{0} (principalOpenRing f)) (j + 2)).obj
      (restrictedResidue f (m : ℤ))).obj (restrictedResidue f ((p : ℤ) ^ k))) := by
  let R := principalOpenRing f
  let n : ℤ := (p : ℤ) ^ k
  let A := restrictedResidue f (m : ℤ)
  let F := (Tor (ModuleCat.{0} R) (j + 2)).obj A
  have hn : n ≠ 0 := pow_ne_zero k (Int.ofNat_ne_zero.mpr hp.ne_zero)
  exact IsZero.of_iso
    (higher_quotient_isZero R A n j (scalar_mul_injective f n hf hn))
    (F.mapIso (quotientIsoRestrictedResidue f n).symm)

end
end ManuscriptAudit.PrincipalOpenNativeTorKernel

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.PrincipalOpenNativeTorKernel.restrictedModulusIdeal_eq_span,
      ``ManuscriptAudit.PrincipalOpenNativeTorKernel.restrictedTorOneIsoKernel,
      ``ManuscriptAudit.PrincipalOpenNativeTorKernel.restrictedTor_isZero_iff_scalar_injective_at_zero,
      ``ManuscriptAudit.PrincipalOpenNativeTorKernel.higher_restricted_residue_tor_isZero] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter (fun axiomName ↦ !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"
