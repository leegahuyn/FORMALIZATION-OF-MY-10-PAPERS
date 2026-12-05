import Lean.Util.CollectAxioms
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Sheaves.LocalPredicate
import PrimalitySheafVerification.ManuscriptAudit.Paper3CompositeGates

/-! The actual sheaves of candidate values for the four fixed predicates of
Paper 3, physical pages 60–62 and 81–82, in the discriminant interpretation
of its elliptic gate. Their sectionwise amalgam has composite sections. -/

namespace ManuscriptAudit.Paper3GlobalSectionCounterexample

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

noncomputable section

private abbrev Base : TopCat.{0} := TopCat.of (PrimeSpectrum ℤ)

inductive Layer where
  | numeric
  | modular
  | padic
  | elliptic

/-- The four predicates for the printed profile with base 23, prime 3,
first precision, and normalized modulus 2. -/
def accepts (r : ℕ) (c : ℝ) (X : ℕ) : Layer → Prop
  | .numeric =>
    (23 : ℝ) ^ (-c * (r : ℝ)) ≤ |(X : ℝ) - ((23 ^ r : ℕ) : ℝ)| ∧
      |(X : ℝ) - ((23 ^ r : ℕ) : ℝ)| ≤ 23 / (r : ℝ)
  | .modular =>
    (∃ y : ℤ, (2 : ℤ) = (r : ℤ) * y - (23 - 1)) ∧ 2 ∣ X ∧ Nat.Coprime 2 3
  | .padic => padicValNat 3 (23 ^ r) + 1 ≤ padicValNat 3 (X - 23 ^ r)
  | .elliptic => (Paper3CompositeGates.testCurve.map (Int.castRingHom (ZMod 3))).IsElliptic

private abbrev LayerValue (r : ℕ) (c : ℝ) (i : Layer) := {x : ℕ // accepts r c x i}
private abbrev Value (r : ℕ) (c : ℝ) := {x : ℕ // ∀ i, accepts r c x i}

/-- The ambient constant sheaf of candidates, realized by continuous
functions with values in discrete natural numbers. -/
def candidateSheaf : TopCat.Sheaf (Type) Base :=
  TopCat.sheafToTop (X := Base) (TopCat.of ℕ)

/-- The actual sheaf of a single predicate in the fixed profile. -/
def layerSheaf (r : ℕ) (c : ℝ) (i : Layer) : TopCat.Sheaf (Type) Base :=
  TopCat.sheafToTop (X := Base) (TopCat.of (LayerValue r c i))

/-- The sectionwise amalgam of the four actual predicate sheaves. -/
def filterSheaf (r : ℕ) (c : ℝ) : TopCat.Sheaf (Type) Base :=
  TopCat.sheafToTop (X := Base) (TopCat.of (Value r c))

/-- Compatible sections of the four sheaves over the same open have a
unique section of the amalgam. Agreement is measured in the ambient
candidate sheaf, using the actual underlying continuous functions. -/
theorem compatible_sections_amalgamate (r : ℕ) (c : ℝ) (U : Opens Base)
    (s : (i : Layer) → C(U, LayerValue r c i))
    (h : ∀ i j (x : U), (s i x).val = (s j x).val) :
    ∃! t : C(U, Value r c), ∀ i (x : U), (t x).val = (s i x).val := by
  let f : U → ℕ := fun x => (s .numeric x).val
  have hf : ∀ x i, accepts r c (f x) i := by
    intro x i
    change accepts r c (s .numeric x).val i
    rw [h .numeric i x]
    exact (s i x).property
  have hCont : Continuous f := continuous_subtype_val.comp (s .numeric).continuous
  let t : C(U, Value r c) := ⟨fun x => ⟨f x, hf x⟩, hCont.subtype_mk hf⟩
  refine ⟨t, fun i x => h .numeric i x, ?_⟩
  intro q hq
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (hq .numeric x)

private abbrev GlobalSection (r : ℕ) (c : ℝ) :=
  (filterSheaf r c).presheaf.obj (op (⊤ : Opens Base))

private def constantSection (r : ℕ) (c : ℝ) (x : Value r c) : GlobalSection r c := by
  change (Opens.toTopCat Base).obj (⊤ : Opens Base) ⟶ TopCat.of (Value r c)
  exact TopCat.ofHom (ContinuousMap.const _ x)

/-- The candidate displayed by a global section at the generic point. -/
def globalCandidate (r : ℕ) (c : ℝ) (s : GlobalSection r c) : ℕ :=
  let f : (Opens.toTopCat Base).obj (⊤ : Opens Base) ⟶ TopCat.of (Value r c) := s
  let x₀ : PrimeSpectrum ℤ := ⟨⊥, Ideal.bot_prime⟩
  let x : (Opens.toTopCat Base).obj (⊤ : Opens Base) := ⟨x₀, Set.mem_univ x₀⟩
  (f x).val

private theorem accepts_of_passes {r : ℕ} {c : ℝ} (h : Paper3CompositeGates.passes r c) :
    ∀ i, accepts r c (23 ^ r + 3) i := by
  unfold Paper3CompositeGates.passes at h
  rcases h with ⟨hLow, hHigh, hMod, hDvd, hAdic, hEC, hCoprime⟩
  intro i
  cases i with
  | numeric => exact ⟨hLow, hHigh⟩
  | modular => exact ⟨hMod, hDvd, hCoprime⟩
  | padic => exact hAdic
  | elliptic => exact hEC

/-- The actual global sections include composites for both printed readings
of the exponent at the second index. -/
theorem composite_global_section (r : ℕ) (hr : r = 3 ∨ r = 6) (c : ℝ) (hc : 1 < c) :
    ∃ X : ℕ, 2 ≤ X ∧ ¬ X.Prime ∧
      ∃ s : GlobalSection r c, globalCandidate r c s = X := by
  have h : Paper3CompositeGates.passes r c ∧ ¬ (23 ^ r + 3).Prime := by
    rcases hr with rfl | rfl
    · exact Paper3CompositeGates.indexed_prime_composite_passes c hc
    · exact Paper3CompositeGates.product_exponent_composite_passes c hc
  have hSize : 2 ≤ (23 ^ r + 3 : ℕ) :=
    (show 2 ≤ (3 : ℕ) by decide).trans (Nat.le_add_left 3 (23 ^ r))
  refine ⟨23 ^ r + 3, hSize, h.2, ?_⟩
  exact ⟨constantSection r c ⟨23 ^ r + 3, accepts_of_passes h.1⟩, rfl⟩

end

end ManuscriptAudit.Paper3GlobalSectionCounterexample

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ManuscriptAudit.Paper3GlobalSectionCounterexample.compatible_sections_amalgamate,
      ``ManuscriptAudit.Paper3GlobalSectionCounterexample.composite_global_section] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun a ↦ !allowed.contains a
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"
