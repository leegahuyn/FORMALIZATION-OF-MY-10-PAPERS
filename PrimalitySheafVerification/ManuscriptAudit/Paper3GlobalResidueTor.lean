import Lean.Util.CollectAxioms
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import PrimalitySheafVerification.ManuscriptAudit.Paper4NativeTorPrimeSupport

/-!
# A common global residue lift can coexist with nonzero Tor

Paper 3, physical p. 82, uses Tor vanishing as an intermediate inference
from global compatibility in the modular and p-adic residue layers. Here
the arithmetic comparison takes place on the actual affine schemes and
their actual rings of global sections. The result addresses that inference
from residue compatibility and leaves the full four-layer predicate separate.
-/

namespace ManuscriptAudit.Paper3GlobalResidueTor

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Paper4NativeTorPrimeSupport

noncomputable section

abbrev integerSpec : Scheme := Spec (CommRingCat.of ℤ)

abbrev residueSpec (n : ℕ) : Scheme := Spec (CommRingCat.of (ZMod n))

def intReduction (n : ℕ) : CommRingCat.of ℤ ⟶ CommRingCat.of (ZMod n) :=
  CommRingCat.ofHom (Int.castRingHom (ZMod n))

/-- The actual map Spec ℤ/n → Spec ℤ inducing reduction on global sections. -/
def residueClosedImmersion (n : ℕ) : residueSpec n ⟶ integerSpec :=
  Spec.map (intReduction n)

theorem residueClosedImmersion_isClosed (n : ℕ) :
    IsClosedImmersion (residueClosedImmersion n) :=
  IsClosedImmersion.spec_of_surjective (intReduction n) ZMod.intCast_surjective

/-- The actual global section corresponding to an integer. -/
def sectionFromInt (z : ℤ) : Γ(integerSpec, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv z

/-- The coordinate of the restricted global section under the affine
global-sections isomorphism of the residue scheme. -/
def residueCoordinates (n : ℕ) (s : Γ(integerSpec, ⊤)) : ZMod n :=
  (Scheme.ΓSpecIso (CommRingCat.of (ZMod n))).hom ((residueClosedImmersion n).appTop s)

theorem residueCoordinates_sectionFromInt (n : ℕ) (z : ℤ) :
    residueCoordinates n (sectionFromInt z) = (z : ZMod n) := by
  have hSquare := Scheme.ΓSpecIso_naturality (intReduction n)
  have hValue := congrArg
    (fun f : Γ(integerSpec, ⊤) ⟶ CommRingCat.of (ZMod n) ↦ f (sectionFromInt z)) hSquare
  change residueCoordinates n (sectionFromInt z) =
      intReduction n ((Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom (sectionFromInt z)) at hValue
  have hIso : (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom (sectionFromInt z) = z :=
    Iso.inv_hom_id_apply (C := CommRingCat) _ _
  rw [hIso] at hValue
  exact hValue

/-- Each common residue map uses the genuine reduction modulo the gcd. -/
def commonToLeft (m n : ℕ) : residueSpec (Nat.gcd m n) ⟶ residueSpec m :=
  Spec.map (CommRingCat.ofHom (ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n))))

def commonToRight (m n : ℕ) : residueSpec (Nat.gcd m n) ⟶ residueSpec n :=
  Spec.map (CommRingCat.ofHom (ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n))))

theorem common_residue_square_commutes (m n : ℕ) :
    commonToLeft m n ≫ residueClosedImmersion m = commonToRight m n ≫ residueClosedImmersion n := by
  unfold commonToLeft commonToRight residueClosedImmersion
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  change (ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n))) (z : ZMod m) =
    (ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n))) (z : ZMod n)
  simp only [map_intCast]

theorem actual_restrictions_agree_on_common_residue (m n : ℕ) (s : Γ(integerSpec, ⊤)) :
    (commonToLeft m n).appTop ((residueClosedImmersion m).appTop s) =
      (commonToRight m n).appTop ((residueClosedImmersion n).appTop s) := by
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using
    congrArg (fun f : residueSpec (Nat.gcd m n) ⟶ integerSpec ↦ f.appTop s)
      (common_residue_square_commutes m n)

/-- For every shared prime the globally lifted native residue pair is
compatible, while the actual integral degree-one Tor object is nonzero. -/
theorem globally_lifted_residues_with_nonzero_tor {m p k : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hk : 0 < k) (hDiv : p ∣ m) (z : ℤ) :
    (∃ s : Γ(integerSpec, ⊤),
      residueCoordinates m s = (z : ZMod m) ∧
      residueCoordinates (p ^ k) s = (z : ZMod (p ^ k)) ∧
      (commonToLeft m (p ^ k)).appTop ((residueClosedImmersion m).appTop s) =
        (commonToRight m (p ^ k)).appTop ((residueClosedImmersion (p ^ k)).appTop s)) ∧
      ¬ IsZero (obstruction m p k) := by
  refine ⟨⟨sectionFromInt z, residueCoordinates_sectionFromInt m z,
    residueCoordinates_sectionFromInt (p ^ k) z, actual_restrictions_agree_on_common_residue _ _ _⟩, ?_⟩
  intro hZero
  exact (obstruction_isZero_iff hm hp hk).mp hZero hDiv

/-- The integer 11 is a native global lift of (5 mod 6, 2 mod 9),
and the actual integral Tor obstruction is nonzero. -/
theorem eleven_lifts_five_two_with_nonzero_tor :
    (∃ s : Γ(integerSpec, ⊤), residueCoordinates 6 s = 5 ∧ residueCoordinates 9 s = 2 ∧
      (commonToLeft 6 9).appTop ((residueClosedImmersion 6).appTop s) =
        (commonToRight 6 9).appTop ((residueClosedImmersion 9).appTop s)) ∧
    ¬ IsZero (obstruction 6 3 2) := by
  have h := globally_lifted_residues_with_nonzero_tor (m := 6) (p := 3) (k := 2)
    (by decide) (by decide) (by decide) (by decide) 11
  obtain ⟨⟨s, hSix, hNine, hCommon⟩, hTor⟩ := h
  have ha : ((11 : ℤ) : ZMod 6) = 5 := by decide
  have hb : ((11 : ℤ) : ZMod 9) = 2 := by decide
  exact ⟨⟨s, hSix.trans ha, hNine.trans hb, hCommon⟩, hTor⟩

end

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``residueClosedImmersion_isClosed, ``residueCoordinates_sectionFromInt,
      ``common_residue_square_commutes, ``actual_restrictions_agree_on_common_residue,
      ``globally_lifted_residues_with_nonzero_tor, ``eleven_lifts_five_two_with_nonzero_tor] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter (fun axiomName ↦ !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"

end ManuscriptAudit.Paper3GlobalResidueTor
