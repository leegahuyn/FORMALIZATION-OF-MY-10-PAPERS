import Lean.Util.CollectAxioms
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Spectrum.Prime.Topology
import PrimalitySheafVerification.ManuscriptAudit.ClosedSupportDetection
import PrimalitySheafVerification.ManuscriptAudit.Paper4ExceptionalPrimeProgression

/-!
# Minimum cohomological detection degree of a reduced progression

For the support-containment condition in Paper 4, p. 143, a finite skyscraper
at a single prime in the progression gives a degree-zero witness. The same
argument works on the actual discriminant open, even when the progression
itself is not closed. The witness's two strata are the point and its open
complement.
-/

namespace ManuscriptAudit.Paper4ProgressionDetectionIndex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace TopCat
open ClosedSupportDetection

noncomputable section

set_option maxHeartbeats 800000

local instance (X : TopCat.{0}) : HasExt.{0} (AbelianSheaf X) :=
  IsGrothendieckAbelian.hasExt _

private abbrev G := AddCommGrpCat.{0}

private instance : Fact (1 < (2 : ℕ)) := ⟨by decide⟩

/-- The finite cyclic skyscraper used on each progression. -/
def pointWitness (X : TopCat.{0}) (x : X) : AbelianSheaf X := by
  classical
  exact skyscraperSheaf x (AddCommGrpCat.of (ZMod 2))

/-- The point stratum carries the finite coefficient group. -/
theorem pointWitness_pointStalk (X : TopCat.{0}) (x : X) :
    Nonempty (TopCat.Presheaf.stalk (C := G) (X := X) (pointWitness X x).obj x ≅
      AddCommGrpCat.of (ZMod 2)) := by
  classical
  exact ⟨skyscraperPresheafStalkOfSpecializes x (AddCommGrpCat.of (ZMod 2)) specializes_rfl⟩

/-- On the open complement every section group is the zero group. -/
theorem pointWitness_complementSections (X : TopCat.{0}) (x : X) (V : Opens X)
    (hx : x ∉ V) : IsZero ((pointWitness X x).obj.obj (op V)) := by
  classical
  have hSections : (pointWitness X x).obj.obj (op V) = terminal G := by
    change (if x ∈ V then AddCommGrpCat.of (ZMod 2) else terminal G) = _
    rw [if_neg hx]
  rw [hSections]
  exact (terminalIsTerminal (C := G)).isZero

/-- The finite cyclic witness is supported exactly at its closed point. -/
theorem pointWitness_support (X : TopCat.{0}) {x : X} (hx : IsClosed ({x} : Set X)) :
    stalkSupport (pointWitness X x) = {x} := by
  classical
  ext y
  change Nontrivial (TopCat.Presheaf.stalk (C := G) (X := X) (pointWitness X x).obj y) ↔
    y ∈ ({x} : Set X)
  constructor
  · intro h
    by_contra hy
    have hspec : ¬ Specializes x y := fun hs ↦ hy (hs.mem_closed hx (by simp))
    have hz : IsZero (TopCat.Presheaf.stalk (C := G) (X := X) (pointWitness X x).obj y) :=
      (skyscraperPresheafStalkOfNotSpecializesIsTerminal x
        (AddCommGrpCat.of (ZMod 2)) hspec).isZero
    letI := AddCommGrpCat.subsingleton_of_isZero hz
    obtain ⟨a, b, hab⟩ := h
    exact hab (Subsingleton.elim a b)
  · intro hy
    have heq : y = x := Set.mem_singleton_iff.mp hy
    subst y
    obtain ⟨e⟩ := pointWitness_pointStalk X x
    exact e.symm.addCommGroupIsoToAddEquiv.injective.nontrivial

theorem pointWitness_H0_nontrivial (X : TopCat.{0}) (x : X) :
    Nontrivial ((pointWitness X x).H 0) := by
  classical
  have hSections : (pointWitness X x).obj.obj (op (⊤ : Opens X)) =
      AddCommGrpCat.of (ZMod 2) := by
    change (if x ∈ (⊤ : Opens X) then AddCommGrpCat.of (ZMod 2) else terminal G) = _
    rw [if_pos (show x ∈ (⊤ : Opens X) by simp)]
  letI : Nontrivial ((pointWitness X x).obj.obj (op (⊤ : Opens X))) := by
    rw [hSections]
    change Nontrivial (ZMod 2)
    infer_instance
  let hTop : IsTerminal (⊤ : Opens X) :=
    IsTerminal.ofUniqueHom (fun _ ↦ homOfLE le_top) (fun _ _ ↦ Subsingleton.elim _ _)
  exact (Sheaf.H.equiv₀ (pointWitness X x) hTop).symm.injective.nontrivial

private theorem detectionIndex_eq_zero_of_closed_point (X : TopCat.{0}) {P : Set X}
    {x : X} (hxClosed : IsClosed ({x} : Set X)) (hx : x ∈ P) :
    detectionIndex X P = 0 := by
  have hs : stalkSupport (pointWitness X x) ⊆ P := by
    rw [pointWitness_support X hxClosed]
    exact Set.singleton_subset_iff.mpr hx
  have hDegree : (0 : ℕ∞) ∈ detectionDegrees X P :=
    ⟨0, rfl, pointWitness X x, hs, pointWitness_H0_nontrivial X x⟩
  exact le_antisymm (sInf_le hDegree) bot_le

/-- The closed point of Spec ℤ corresponding to the positive prime p. -/
def primePoint {p : ℕ} (hp : p.Prime) : PrimeSpectrum ℤ := by
  letI : Fact p.Prime := ⟨hp⟩
  exact PrimeSpectrum.comap (Int.castRingHom (ZMod p)) ⊥

theorem primePoint_asIdeal {p : ℕ} (hp : p.Prime) :
    (primePoint hp).asIdeal = Ideal.span ({(p : ℤ)} : Set ℤ) := by
  ext a
  change ((a : ℤ) : ZMod p) ∈ (⊥ : Ideal (ZMod p)) ↔
    a ∈ Ideal.span ({(p : ℤ)} : Set ℤ)
  rw [Ideal.mem_bot, Ideal.mem_span_singleton]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd a p

theorem primePoint_isClosed {p : ℕ} (hp : p.Prime) :
    IsClosed ({primePoint hp} : Set (PrimeSpectrum ℤ)) := by
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
  apply IsPrime.to_maximal_ideal
  intro hbot
  have hpMember : (p : ℤ) ∈ (primePoint hp).asIdeal := by
    rw [primePoint_asIdeal]
    exact Ideal.mem_span_singleton.mpr (dvd_refl _)
  rw [hbot, Ideal.mem_bot] at hpMember
  exact (show (p : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne_zero) hpMember

/-- The actual closed prime points of a reduced residue class. -/
def progressionSupport (a q : ℕ) : Set (PrimeSpectrum ℤ) :=
  {x | ∃ (p : ℕ) (hp : p.Prime), p ≡ a [MOD q] ∧ x = primePoint hp}

theorem progression_detectionIndex_eq_zero {a q : ℕ} (hq : q ≠ 0) (ha : a.Coprime q) :
    detectionIndex (TopCat.of (PrimeSpectrum ℤ)) (progressionSupport a q) = 0 := by
  obtain ⟨p, _, hp, hClass⟩ := Nat.forall_exists_prime_gt_and_modEq 0 hq ha
  exact detectionIndex_eq_zero_of_closed_point _ (primePoint_isClosed hp)
    ⟨p, hp, hClass, rfl⟩

/-- The restriction is to the genuine principal open of the integer spectrum. -/
def discriminantOpen (d : ℕ) : Opens (PrimeSpectrum ℤ) :=
  PrimeSpectrum.basicOpen (d : ℤ)

def restrictedProgressionSupport (a q d : ℕ) : Set (discriminantOpen d) :=
  Subtype.val ⁻¹' progressionSupport a q

/-- Every reduced progression still has a finite skyscraper witness after
restriction to the discriminant open of a nonzero discriminant. -/
theorem restricted_progression_detectionIndex_eq_zero {a q d : ℕ}
    (hq : q ≠ 0) (ha : a.Coprime q) (hd : d ≠ 0) :
    detectionIndex (TopCat.of (discriminantOpen d)) (restrictedProgressionSupport a q d) = 0 := by
  obtain ⟨p, _, hp, hClass, _, hNoD⟩ :=
    Paper4ExceptionalPrimeProgression.exists_large_good_prime hq ha one_ne_zero hd 0
  have hOpen : primePoint hp ∈ discriminantOpen d := by
    change (d : ℤ) ∉ (primePoint hp).asIdeal
    rw [primePoint_asIdeal, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
    exact hNoD
  let x : discriminantOpen d := ⟨primePoint hp, hOpen⟩
  have hBase := (primePoint_isClosed hp).preimage
    (show Continuous (Subtype.val : discriminantOpen d → PrimeSpectrum ℤ) from
      continuous_subtype_val)
  have hEq : (Subtype.val : discriminantOpen d → PrimeSpectrum ℤ) ⁻¹'
      ({primePoint hp} : Set (PrimeSpectrum ℤ)) = {x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  have hxClosed : IsClosed ({x} : Set (discriminantOpen d)) := hEq ▸ hBase
  exact detectionIndex_eq_zero_of_closed_point _ hxClosed ⟨p, hp, hClass, rfl⟩

end

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``pointWitness_pointStalk, ``pointWitness_complementSections, ``pointWitness_support,
      ``pointWitness_H0_nontrivial, ``primePoint_asIdeal, ``primePoint_isClosed,
      ``progression_detectionIndex_eq_zero, ``restricted_progression_detectionIndex_eq_zero] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"

end ManuscriptAudit.Paper4ProgressionDetectionIndex
