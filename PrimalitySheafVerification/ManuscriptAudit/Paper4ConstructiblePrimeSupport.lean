import Lean.Util.CollectAxioms
import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
import PrimalitySheafVerification.ManuscriptAudit.ClosedPointSupportDetection
import PrimalitySheafVerification.ManuscriptAudit.GenericPointSupportDetection
import PrimalitySheafVerification.ManuscriptAudit.Paper4ProgressionDetectionIndex

/-!
# Infinite sets of closed primes are not constructible supports

Paper 4 writes an exact support equality in the p. 114 reference formula
and support containment in Definition 3.18 and on pp. 142–143. The exact-support
modeling phrase on pp. 133 and 143 also specifies constructibility. The actual
closed-prime locus and each reduced progression are nonconstructible, including
on a nonzero discriminant open. With arbitrary abelian sheaves the p. 114
exact-support index has a degree-zero witness for every such progression.
-/

namespace ManuscriptAudit.Paper4ConstructiblePrimeSupport

open Topology TopologicalSpace
open GenericPointSupportDetection Paper4ProgressionDetectionIndex

noncomputable section

theorem finite_of_constructible_closed_points {P : Set (PrimeSpectrum ℤ)}
    (hClosed : ∀ x ∈ P, IsClosed ({x} : Set (PrimeSpectrum ℤ)))
    (hGeneric : (⊥ : PrimeSpectrum ℤ) ∉ P) (hP : IsConstructible P) : P.Finite := by
  have hStable : StableUnderSpecialization P := by
    intro x y hxy hx
    have hy : y ∈ ({x} : Set (PrimeSpectrum ℤ)) :=
      (hClosed x hx).stableUnderSpecialization hxy (by simp)
    rwa [Set.mem_singleton_iff.mp hy]
  have hClosedP := PrimeSpectrum.isClosed_of_stableUnderSpecialization_of_isConstructible hStable hP
  let U : Opens (PrimeSpectrum ℤ) := ⟨Pᶜ, hClosedP.isOpen_compl⟩
  have hU : (⊥ : PrimeSpectrum ℤ) ∈ U := hGeneric
  simpa only [U, Opens.coe_mk, compl_compl] using
    specInt_generic_neighborhood_compl_finite U hU

private theorem primePoint_nat_mem_iff {p n : ℕ} (hp : p.Prime) :
    (n : ℤ) ∈ (primePoint hp).asIdeal ↔ p ∣ n := by
  rw [primePoint_asIdeal, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]

theorem primePoint_eq_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    primePoint hp = primePoint hq ↔ p = q := by
  constructor
  · intro hEq
    apply Nat.dvd_antisymm
    · apply (primePoint_nat_mem_iff hp).mp
      rw [hEq]
      exact (primePoint_nat_mem_iff hq).mpr (dvd_refl _)
    · apply (primePoint_nat_mem_iff hq).mp
      rw [← hEq]
      exact (primePoint_nat_mem_iff hp).mpr (dvd_refl _)
  · intro h
    subst q
    rfl

theorem primePoint_ne_generic {p : ℕ} (hp : p.Prime) :
    primePoint hp ≠ (⊥ : PrimeSpectrum ℤ) := by
  intro h
  have hm := (primePoint_nat_mem_iff (n := p) hp).mpr (dvd_refl _)
  rw [h] at hm
  change (p : ℤ) ∈ (⊥ : Ideal ℤ) at hm
  exact (Nat.cast_ne_zero.mpr hp.ne_zero) (Ideal.mem_bot.mp hm)

theorem progression_basicOpen_inter_infinite {a q d : ℕ}
    (hq : q ≠ 0) (ha : a.Coprime q) (hd : d ≠ 0) :
    (progressionSupport a q ∩ (discriminantOpen d : Set (PrimeSpectrum ℤ))).Infinite := by
  classical
  let P : Set ℕ := {p | p.Prime ∧ (p ≡ a [MOD q]) ∧ ¬ p ∣ d}
  have hP : P.Infinite := by
    intro hFin
    obtain ⟨p, hLarge, hp, hClass, _, hD⟩ :=
      Paper4ExceptionalPrimeProgression.exists_large_good_prime
        (g := 1) hq ha one_ne_zero hd (hFin.toFinset.sup id)
    have hpP : p ∈ P := ⟨hp, hClass, hD⟩
    have hpFin : p ∈ hFin.toFinset := hFin.mem_toFinset.mpr hpP
    exact (Finset.le_sup (f := id) hpFin).not_gt hLarge
  let f : P → PrimeSpectrum ℤ := fun p ↦ primePoint p.property.1
  have hf : Function.Injective f := by
    intro p r h
    exact Subtype.ext ((primePoint_eq_iff p.property.1 r.property.1).mp h)
  letI : Infinite P := Set.infinite_coe_iff.mpr hP
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨p, rfl⟩
  refine ⟨⟨p, p.property.1, p.property.2.1, rfl⟩, ?_⟩
  change (d : ℤ) ∉ (primePoint p.property.1).asIdeal
  exact fun h ↦ p.property.2.2 ((primePoint_nat_mem_iff p.property.1).mp h)

private theorem progression_subset_not_constructible {a q : ℕ} {P : Set (PrimeSpectrum ℤ)}
    (hSub : P ⊆ progressionSupport a q) (hInf : P.Infinite) : ¬ IsConstructible P := by
  intro hConstructible
  have hClosed (x : PrimeSpectrum ℤ) (hx : x ∈ P) : IsClosed ({x} : Set (PrimeSpectrum ℤ)) := by
    obtain ⟨_, hp, _, rfl⟩ := hSub hx
    exact primePoint_isClosed hp
  have hGeneric : (⊥ : PrimeSpectrum ℤ) ∉ P := by
    intro hx
    obtain ⟨_, hp, _, hEq⟩ := hSub hx
    exact primePoint_ne_generic hp hEq.symm
  exact hInf (finite_of_constructible_closed_points hClosed hGeneric hConstructible)

theorem progression_not_constructible {a q : ℕ} (hq : q ≠ 0) (ha : a.Coprime q) :
    ¬ IsConstructible (progressionSupport a q) :=
  progression_subset_not_constructible (fun _ hx ↦ hx)
    ((progression_basicOpen_inter_infinite hq ha (d := 1) one_ne_zero).mono Set.inter_subset_left)

theorem restricted_progression_not_constructible {a q d : ℕ}
    (hq : q ≠ 0) (ha : a.Coprime q) (hd : d ≠ 0) :
    ¬ IsConstructible (restrictedProgressionSupport a q d) := by
  intro h
  let U := discriminantOpen d
  let f : U → PrimeSpectrum ℤ := Subtype.val
  have hRange : Set.range f = (U : Set (PrimeSpectrum ℤ)) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hRetrocompact : IsRetrocompact (Set.range f) := by
    rw [hRange]
    exact PrimeSpectrum.isRetrocompact_basicOpen
  have hImage := h.image_of_isOpenEmbedding (f := f) U.isOpenEmbedding' hRetrocompact
  have hEq : f '' restrictedProgressionSupport a q d =
      progressionSupport a q ∩ (U : Set (PrimeSpectrum ℤ)) := by
    ext x
    exact ⟨fun ⟨y, hy, he⟩ ↦ he ▸ ⟨hy, y.property⟩,
      fun hx ↦ ⟨⟨x, hx.2⟩, hx.1, rfl⟩⟩
  rw [hEq] at hImage
  exact progression_subset_not_constructible Set.inter_subset_left
    (progression_basicOpen_inter_infinite hq ha hd) hImage

/-- The reference formula with equality of support has degree zero when
arbitrary abelian sheaves are allowed, even for an infinite progression. -/
theorem progression_exact_abelian_detection_eq_zero {a q : ℕ}
    (hq : q ≠ 0) (ha : a.Coprime q) :
    ExactSupportDetection.exactDetectionIndex (TopCat.of (PrimeSpectrum ℤ))
      (progressionSupport a q) = 0 := by
  apply ClosedPointSupportDetection.exactDetectionIndex_eq_zero_of_nonempty_closed_points
  · intro x hx
    obtain ⟨_, hp, _, rfl⟩ := hx
    exact primePoint_isClosed hp
  · exact ((progression_basicOpen_inter_infinite hq ha (d := 1) one_ne_zero).mono
      Set.inter_subset_left).nonempty

/-- The locus of all ordinary prime numbers is exactly the reduced
modulo-one progression in the integer spectrum. -/
theorem all_closed_prime_numbers_not_constructible :
    ¬ IsConstructible ({x : PrimeSpectrum ℤ | ∃ (p : ℕ) (hp : p.Prime),
      x = primePoint hp}) := by
  have hEq : ({x : PrimeSpectrum ℤ | ∃ (p : ℕ) (hp : p.Prime), x = primePoint hp}) =
      progressionSupport 0 1 := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, Nat.modEq_one, rfl⟩
    · rintro ⟨p, hp, _, h⟩
      exact ⟨p, hp, h⟩
  rw [hEq]
  exact progression_not_constructible one_ne_zero (Nat.coprime_one_right 0)

/-- A sheaf whose nonzero stalks are constant in incidence on a finite
constructible stratification cannot have exactly the closed primes as support. -/
theorem no_exact_prime_support_for_finite_stratification {ι : Type} [Finite ι]
    (F : ClosedSupportDetection.AbelianSheaf (TopCat.of (PrimeSpectrum ℤ)))
    (stratum : ι → Set (PrimeSpectrum ℤ)) (hStratum : ∀ i, IsConstructible (stratum i))
    (hCover : (⋃ i, stratum i) = Set.univ)
    (hIncidence : ∀ i, stratum i ⊆ ClosedSupportDetection.stalkSupport F ∨
      Disjoint (stratum i) (ClosedSupportDetection.stalkSupport F)) :
    ClosedSupportDetection.stalkSupport F ≠
      {x : PrimeSpectrum ℤ | ∃ (p : ℕ) (hp : p.Prime), x = primePoint hp} := by
  let T : Set ι := {i | stratum i ⊆ ClosedSupportDetection.stalkSupport F}
  have hSup : ClosedSupportDetection.stalkSupport F = ⋃ i ∈ T, stratum i := by
    ext x
    constructor
    · intro hx
      have hUnion : x ∈ ⋃ i, stratum i := by
        rw [hCover]
        trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hUnion
      rcases hIncidence i with hIn | hOut
      · exact Set.mem_iUnion₂.mpr ⟨i, hIn, hi⟩
      · exact (Set.disjoint_left.mp hOut hi hx).elim
    · intro hx
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
      exact hi hxi
  have hConstructible : IsConstructible (ClosedSupportDetection.stalkSupport F) := by
    rw [hSup]
    exact IsConstructible.biUnion (Set.toFinite T) (fun i _ ↦ hStratum i)
  intro h
  exact all_closed_prime_numbers_not_constructible (h ▸ hConstructible)

end

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``finite_of_constructible_closed_points, ``primePoint_eq_iff, ``primePoint_ne_generic,
      ``progression_basicOpen_inter_infinite, ``progression_not_constructible,
      ``restricted_progression_not_constructible, ``progression_exact_abelian_detection_eq_zero,
      ``all_closed_prime_numbers_not_constructible, ``no_exact_prime_support_for_finite_stratification] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter (fun axiomName ↦ !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"

end ManuscriptAudit.Paper4ConstructiblePrimeSupport
