import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.Paper4PrimeDirichletExceptions

/-! Paper 4, physical pp. 139–140. The denominator in the manuscript's
definition of Dirichlet density is the actual sum over all primes. The
logarithmic normalization is converted to that exact denominator. -/

namespace ManuscriptAudit.Paper4LiteralDirichletDensity

open Filter Topology
open FiniteSupportDirichletLimit (normalizer normalizer_tendsto)

noncomputable section

/-- The sum over the actual prime set, with finitely many primes optionally
removed from the denominator. -/
def allPrimeSeriesOutside (F : Finset ℕ) (s : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ p ∉ F then (p : ℝ) ^ (-s) else 0

theorem normalized_allPrimeSeriesOutside (F : Finset ℕ) :
    Tendsto (fun s ↦ allPrimeSeriesOutside F s / normalizer s)
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
  have h := Paper4PrimeDirichletExceptions.reduced_progression_density
    (q := 1) F 1 (Nat.coprime_one_left 1)
  simp only [Nat.totient_one, Nat.cast_one, inv_one] at h
  apply h.congr
  intro s
  unfold allPrimeSeriesOutside
  congr 1
  apply tsum_congr
  intro p
  have hMod : p ≡ 1 [MOD 1] := by
    change p % 1 = 1 % 1
    simp
  simp only [hMod, true_and]

/-- Replace the real logarithmic normalizer by the literal prime denominator,
allowing independent fixed finite omissions in it. -/
theorem tendsto_div_allPrimeSeriesOutside (F : Finset ℕ) {f : ℝ → ℝ} {δ : ℝ}
    (hf : Tendsto (fun s ↦ f s / normalizer s) (𝓝[>] (1 : ℝ)) (𝓝 δ)) :
    Tendsto (fun s ↦ f s / allPrimeSeriesOutside F s) (𝓝[>] (1 : ℝ)) (𝓝 δ) := by
  have hRatio := hf.div (normalized_allPrimeSeriesOutside F) (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [div_one] at hRatio
  apply hRatio.congr'
  filter_upwards [normalizer_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with s hs
  exact div_div_div_cancel_right₀ hs.ne' _ _

/-- The true prime-series ratio for a reduced residue class permits independent
finite omissions from both its numerator and its denominator. -/
theorem reduced_progression_dirichlet_density {q : ℕ} [NeZero q] (a : ℕ) (ha : a.Coprime q)
    (E F : Finset ℕ) :
    Tendsto (fun s : ℝ ↦ (∑' p : ℕ, if p.Prime ∧ (p ≡ a [MOD q]) ∧ p ∉ E then
      (p : ℝ) ^ (-s) else 0) / allPrimeSeriesOutside F s) (𝓝[>] (1 : ℝ))
      (𝓝 ((q.totient : ℝ)⁻¹)) :=
  tendsto_div_allPrimeSeriesOutside F
    (Paper4PrimeDirichletExceptions.reduced_progression_density E a ha)

/-- The exact ratio in the manuscript, with both series indexed by actual primes. -/
theorem reduced_progression_dirichlet_density_all_primes {q : ℕ} [NeZero q]
    (a : ℕ) (ha : a.Coprime q) :
    Tendsto (fun s : ℝ ↦ (∑' p : ℕ, if p.Prime ∧ (p ≡ a [MOD q]) then (p : ℝ) ^ (-s) else 0) /
      (∑' p : ℕ, if p.Prime then (p : ℝ) ^ (-s) else 0))
      (𝓝[>] (1 : ℝ)) (𝓝 ((q.totient : ℝ)⁻¹)) := by
  simpa [allPrimeSeriesOutside] using
    (reduced_progression_dirichlet_density a ha ∅ ∅)

end
end ManuscriptAudit.Paper4LiteralDirichletDensity

open Lean Elab Command in
run_cmd do
  for name in [``ManuscriptAudit.Paper4LiteralDirichletDensity.normalized_allPrimeSeriesOutside,
      ``ManuscriptAudit.Paper4LiteralDirichletDensity.tendsto_div_allPrimeSeriesOutside,
      ``ManuscriptAudit.Paper4LiteralDirichletDensity.reduced_progression_dirichlet_density,
      ``ManuscriptAudit.Paper4LiteralDirichletDensity.reduced_progression_dirichlet_density_all_primes] do
    let ax ← collectAxioms name
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    unless ax.all (fun a ↦ allowed.contains a) do
      throwError m!"{name} depends on unexpected axioms {ax}"
    logInfo m!"{name} uses {ax}"
