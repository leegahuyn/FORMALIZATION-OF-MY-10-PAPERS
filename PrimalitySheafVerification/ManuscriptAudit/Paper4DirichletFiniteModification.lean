import Lean.Util.CollectAxioms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PrimalitySheafVerification.ManuscriptAudit.Paper4LiteralDirichletDensity

/-! Paper 4, physical pp. 139–140: finite alterations of any prime set
preserve its actual Dirichlet density, whenever that density exists. -/

namespace ManuscriptAudit.Paper4DirichletFiniteModification

open Filter Topology
open FiniteSupportDirichletLimit (normalizer normalizer_tendsto)
open Paper4LiteralDirichletDensity (allPrimeSeriesOutside normalized_allPrimeSeriesOutside
  tendsto_div_allPrimeSeriesOutside)
open Paper4PrimeDirichletDerivative (countCoeff primeTerm_summable)

noncomputable section

private def term (P : Set ℕ) (s : ℝ) (p : ℕ) : ℝ := by
  classical
  exact if p.Prime ∧ p ∈ P then (p : ℝ) ^ (-s) else 0

/-- The actual Dirichlet series of the primes in a prescribed set. -/
def selectedPrimeSeries (P : Set ℕ) (s : ℝ) : ℝ :=
  ∑' p : ℕ, term P s p

private theorem term_bounds (P : Set ℕ) {s : ℝ} (hs : 0 ≤ s) (p : ℕ) :
    0 ≤ term P s p ∧ term P s p ≤ 1 := by
  classical
  by_cases hp : p.Prime ∧ p ∈ P
  · rw [term, if_pos hp]
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hp.1.pos)
    exact ⟨Real.rpow_nonneg (Nat.cast_nonneg p) _, Real.rpow_le_one_of_one_le_of_nonpos hp'
      (neg_nonpos.mpr hs)⟩
  · simp [term, hp]

private theorem selected_summable (P : Set ℕ) {s : ℝ} (hs : 1 < s) :
    Summable (term P s) := by
  classical
  have h := primeTerm_summable (a := (1 : ZMod 1)) hs
  have hAll : Summable (term Set.univ s) := by
    apply h.congr
    intro p
    have hCast : (p : ZMod 1) = 1 := Subsingleton.elim _ _
    by_cases hp : p.Prime <;>
      simp [term, countCoeff, hp, hCast, one_div, Real.rpow_neg (Nat.cast_nonneg p)]
  apply Summable.of_nonneg_of_le
    (fun p ↦ (term_bounds P (zero_le_one.trans hs.le) p).1) _ hAll
  intro p
  by_cases hp : p.Prime
  · by_cases hP : p ∈ P <;> simp [term, hp, hP, Real.rpow_nonneg (Nat.cast_nonneg p)]
  · simp [term, hp]

/-- The exact amount of the alteration is a finite sum. -/
theorem selected_difference_finite {P Q : Set ℕ} (E : Finset ℕ)
    (hPQ : ∀ p ∉ E, p.Prime → (p ∈ P ↔ p ∈ Q)) {s : ℝ} (hs : 1 < s) :
    selectedPrimeSeries P s - selectedPrimeSeries Q s =
      ∑ p ∈ E, (term P s p - term Q s p) := by
  classical
  unfold selectedPrimeSeries
  rw [← (selected_summable P hs).tsum_sub (selected_summable Q hs)]
  apply tsum_eq_sum
  intro p hpE
  by_cases hp : p.Prime
  · simp [term, hp, hPQ p hpE hp]
  · simp [term, hp]

private theorem selected_difference_bound {P Q : Set ℕ} (E : Finset ℕ)
    (hPQ : ∀ p ∉ E, p.Prime → (p ∈ P ↔ p ∈ Q)) {s : ℝ} (hs : 1 < s) :
    |selectedPrimeSeries P s - selectedPrimeSeries Q s| ≤ (E.card : ℝ) := by
  rw [selected_difference_finite E hPQ hs]
  have hP (p : ℕ) := term_bounds P (zero_le_one.trans hs.le) p
  have hQ (p : ℕ) := term_bounds Q (zero_le_one.trans hs.le) p
  apply abs_le.mpr
  constructor
  · calc
      -(E.card : ℝ) = ∑ p ∈ E, (-1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun p _ ↦ by
        linarith only [(hP p).1, (hQ p).2])
  · calc
      _ ≤ ∑ p ∈ E, (1 : ℝ) := Finset.sum_le_sum (fun p _ ↦ by
        linarith only [(hP p).2, (hQ p).1])
      _ = (E.card : ℝ) := by simp

theorem finite_change_normalized_difference_tendsto_zero {P Q : Set ℕ} (E : Finset ℕ)
    (hPQ : ∀ p ∉ E, p.Prime → (p ∈ P ↔ p ∈ Q)) :
    Tendsto (fun s ↦ (selectedPrimeSeries P s - selectedPrimeSeries Q s) / normalizer s)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (normalizer_tendsto.const_div_atTop (E.card : ℝ))
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · have hOne : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), 1 < s := self_mem_nhdsWithin
    have hDenom := normalizer_tendsto.eventually (eventually_gt_atTop (0 : ℝ))
    filter_upwards [hOne, hDenom] with s hs hn
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hn.le]
    exact div_le_div_of_nonneg_right (selected_difference_bound E hPQ hs) hn.le

private theorem normalized_of_literal (F : Finset ℕ) {f : ℝ → ℝ} {δ : ℝ}
    (h : Tendsto (fun s ↦ f s / allPrimeSeriesOutside F s) (𝓝[>] (1 : ℝ)) (𝓝 δ)) :
    Tendsto (fun s ↦ f s / normalizer s) (𝓝[>] (1 : ℝ)) (𝓝 δ) := by
  have hAll := normalized_allPrimeSeriesOutside F
  have hPos := hAll.eventually (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1))
  have hMul := h.mul hAll
  rw [mul_one] at hMul
  apply hMul.congr'
  filter_upwards [hPos] with s hs
  have hNZ : allPrimeSeriesOutside F s ≠ 0 := by
    intro hz
    rw [hz, zero_div] at hs
    exact (lt_irrefl _) hs
  calc
    (f s / allPrimeSeriesOutside F s) * (allPrimeSeriesOutside F s / normalizer s) =
        (f s / allPrimeSeriesOutside F s * allPrimeSeriesOutside F s) / normalizer s :=
      (mul_div_assoc _ _ _).symm
    _ = f s / normalizer s := by rw [div_mul_cancel₀ _ hNZ]

private theorem literal_density_after_finite_change {P Q : Set ℕ} (E F G : Finset ℕ)
    (hPQ : ∀ p ∉ E, p.Prime → (p ∈ P ↔ p ∈ Q)) {δ : ℝ}
    (h : Tendsto (fun s ↦ selectedPrimeSeries P s / allPrimeSeriesOutside F s)
      (𝓝[>] (1 : ℝ)) (𝓝 δ)) :
    Tendsto (fun s ↦ selectedPrimeSeries Q s / allPrimeSeriesOutside G s)
      (𝓝[>] (1 : ℝ)) (𝓝 δ) := by
  apply tendsto_div_allPrimeSeriesOutside G
  have hSub := (normalized_of_literal F h).sub (finite_change_normalized_difference_tendsto_zero E hPQ)
  rw [sub_zero] at hSub
  apply hSub.congr
  intro s
  change selectedPrimeSeries P s / normalizer s -
    (selectedPrimeSeries P s - selectedPrimeSeries Q s) / normalizer s =
      selectedPrimeSeries Q s / normalizer s
  rw [sub_div]
  ring

/-- Arbitrary changes on a fixed finite support preserve existence and value
of the Dirichlet density. The two denominators may also omit independent
finite sets of primes. -/
theorem literal_density_iff_of_finite_change {P Q : Set ℕ} (E F G : Finset ℕ)
    (hPQ : ∀ p ∉ E, p.Prime → (p ∈ P ↔ p ∈ Q)) (δ : ℝ) :
    Tendsto (fun s ↦ selectedPrimeSeries P s / allPrimeSeriesOutside F s)
        (𝓝[>] (1 : ℝ)) (𝓝 δ) ↔
      Tendsto (fun s ↦ selectedPrimeSeries Q s / allPrimeSeriesOutside G s)
        (𝓝[>] (1 : ℝ)) (𝓝 δ) :=
  ⟨literal_density_after_finite_change E F G hPQ,
    literal_density_after_finite_change E G F (fun p hp hPrime ↦ (hPQ p hp hPrime).symm)⟩

end
end ManuscriptAudit.Paper4DirichletFiniteModification

open Lean Elab Command in
run_cmd do
  for name in [``ManuscriptAudit.Paper4DirichletFiniteModification.selected_difference_finite,
      ``ManuscriptAudit.Paper4DirichletFiniteModification.finite_change_normalized_difference_tendsto_zero,
      ``ManuscriptAudit.Paper4DirichletFiniteModification.literal_density_iff_of_finite_change] do
    let ax ← collectAxioms name
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    unless ax.all (fun a ↦ allowed.contains a) do
      throwError m!"{name} depends on unexpected axioms {ax}"
    logInfo m!"{name} uses {ax}"
