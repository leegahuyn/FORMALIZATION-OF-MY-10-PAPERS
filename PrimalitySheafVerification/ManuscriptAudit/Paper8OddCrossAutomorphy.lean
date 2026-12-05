import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCrossRowCosets
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCuspFloquetPhase

/-! Genuine modular covariance of the summed odd cross-cusp Poincaré seed. -/

namespace ManuscriptAudit.Paper8OddCrossAutomorphy

open UpperHalfPlane Matrix
open Paper8ActualEtaSquaredModularity Paper8EtaHalfWeightPhase Paper8EtaPhaseCocycle
open Paper8EtaCriticalOddVanishing Paper8OddCrossCuspRows Paper8ActualEtaTranslation
open Paper8OddCrossPoincareConvergence Paper8OddCrossPoincareKernel Paper8OddCrossPoincareTranslate
open Paper8OddCrossPoincareHeight Paper8OddCrossScaledRows Paper8OddCrossRowCosets
open Paper8EtaInverseWeightedVanishing (levelCharacter_sq)
open scoped MatrixGroups

noncomputable section

local notation "Γ" => CongruenceSubgroup.Gamma0 4

private theorem conj_oddEtaPhase_mul_self (g : Γ) (z : ℍ) :
    (starRingEnd ℂ) (oddEtaPhase g z) * oddEtaPhase g z = 1 := by
  have hSq : ‖(levelCharacter g : ℂ)‖ ^ 2 = 1 := by
    rw [← norm_pow, levelCharacter_sq, norm_one]
  have hC : ‖(levelCharacter g : ℂ)‖ = 1 := by nlinarith [norm_nonneg (levelCharacter g : ℂ)]
  have hN : ‖oddEtaPhase g z‖ = 1 := by
    rw [oddEtaPhase, norm_mul, hC, negativePhase_norm, mul_one]
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hN]
  norm_num

set_option maxHeartbeats 1400000 in
private theorem seed_infinityStabilizer (s : ℂ) (g : Γ) (hg : g ∈ crossInfinityStabilizer) (z : ℍ) :
    oddCrossAmbientSeed s ((g : SL(2, ℤ)) • z : ℍ) =
      oddEtaPhase g z * oddCrossAmbientSeed s z := by
  let G : SL(2, ℤ) := g
  let d : ℤ := G 1 1
  let m : ℤ := G 0 1 * d
  have hC : G 1 0 = 0 := hg
  have hDet : G 0 0 * d = 1 := by
    simpa only [Matrix.det_fin_two, hC, mul_zero, sub_zero, d] using Matrix.SpecialLinearGroup.det_coe G
  have hD := Int.eq_one_or_neg_one_of_mul_eq_one' hDet
  have hAct : ((G • z : ℍ) : ℂ) = (z : ℂ) + (m : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change (((G 0 0 : ℤ) : ℂ) * (z : ℂ) + ((G 0 1 : ℤ) : ℂ)) /
        (((G 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ)) = _
    rcases hD with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · simp [ha, hC, m, hd]
    · simp [ha, hC, m, hd] <;> ring
  have hDen : denominator G z = (d : ℂ) := by simp [denominator, hC, d]
  have hN : ‖(d : ℂ)‖ = 1 := by rcases hD with ⟨_, hd⟩ | ⟨_, hd⟩ <;> simp [hd]
  have hNZ : (d : ℂ) ≠ 0 := by rintro h; simp [h] at hN
  have hChar : levelCharacter g = d := by
    rw [levelCharacter_apply]
    change chiFour (d : ZMod 4) = d
    rcases hD with ⟨_, hd⟩ | ⟨_, hd⟩ <;> rw [hd] <;> decide
  let E : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / 24)
  have hPhase : oddEtaPhase g z = E := by
    unfold oddEtaPhase
    change (levelCharacter g : ℂ) * negativePhase G z = E
    rw [hChar]
    unfold negativePhase positivePhase
    simp only [hAct, hDen, hN, Real.sqrt_one, Complex.ofReal_one, mul_one, eta_add_integer]
    change (d : ℂ) * (E * ModularForm.eta z / ModularForm.eta z * ((1 : ℂ) / (d : ℂ))) = E
    field_simp [ModularForm.eta_ne_zero z.im_pos, hNZ] <;> ring
  have hIm : (((G • z : ℍ) : ℂ)).im = z.im := by
    rw [hAct, Complex.add_im, Complex.intCast_im, add_zero] <;> rfl
  have hExp : exponentialPhase ((oddInfinityFrequency : ℂ) * ((z : ℂ) + (m : ℂ))) =
      E * exponentialPhase ((oddInfinityFrequency : ℂ) * (z : ℂ)) := by
    unfold E exponentialPhase oddInfinityFrequency
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  change oddCrossAmbientSeed s (G • z : ℍ) = oddEtaPhase g z * oddCrossAmbientSeed s z
  unfold oddCrossAmbientSeed
  rw [hIm, hAct, hExp, hPhase]
  ring

private def seedAtGroupElement (s : ℂ) (g : Γ) (z : ℍ) : ℂ :=
  (starRingEnd ℂ) (oddEtaPhase g z) * oddCrossAmbientSeed s ((g : SL(2, ℤ)) • z : ℍ)

private theorem seedAtGroupElement_mul_left (s : ℂ) (k g : Γ) (hk : k ∈ crossInfinityStabilizer) (z : ℍ) :
    seedAtGroupElement s (k * g) z = seedAtGroupElement s g z := by
  simp only [seedAtGroupElement, oddEtaPhase_mul, map_mul, Subgroup.coe_mul, mul_smul,
    seed_infinityStabilizer s k hk]
  calc
    _ = (starRingEnd ℂ) (oddEtaPhase g z) *
        ((starRingEnd ℂ) (oddEtaPhase k ((g : SL(2, ℤ)) • z)) *
          oddEtaPhase k ((g : SL(2, ℤ)) • z)) * oddCrossAmbientSeed s ((g : SL(2, ℤ)) • z : ℍ) := by ring
    _ = _ := by rw [conj_oddEtaPhase_mul_self, mul_one]

private def seedAtCoset (s : ℂ) (q : CrossInfinityCosets) : ℍ → ℂ :=
  Quotient.lift (seedAtGroupElement s) (fun a b h => by
    funext z
    have hk : b * a⁻¹ ∈ crossInfinityStabilizer := QuotientGroup.rightRel_apply.mp h
    calc
      _ = seedAtGroupElement s (b * a⁻¹ * a) z := (seedAtGroupElement_mul_left s (b * a⁻¹) a hk z).symm
      _ = _ := by rw [mul_assoc, inv_mul_cancel, mul_one]) q

private theorem seedAtGroupElement_smul (s : ℂ) (g h : Γ) (z : ℍ) :
    seedAtGroupElement s g ((h : SL(2, ℤ)) • z) =
      oddEtaPhase h z * seedAtGroupElement s (g * h) z := by
  simp only [seedAtGroupElement, oddEtaPhase_mul, map_mul, Subgroup.coe_mul, mul_smul]
  calc
    _ = ((starRingEnd ℂ) (oddEtaPhase h z) * oddEtaPhase h z) *
        ((starRingEnd ℂ) (oddEtaPhase g ((h : SL(2, ℤ)) • z)) *
          oddCrossAmbientSeed s ((g : SL(2, ℤ)) • ((h : SL(2, ℤ)) • z) : ℍ)) := by
          rw [conj_oddEtaPhase_mul_self, one_mul]
    _ = _ := by ring

/-- The native odd Poincaré family on the upper half-plane. -/
def oddCrossPoincare (s w : ℂ) : ℂ :=
  ∑' i : CrossIndex, seedAtCoset s (crossRowCoset i) (ofComplex w)

private theorem oddCrossPoincare_coe (s : ℂ) (z : ℍ) :
    oddCrossPoincare s z = ∑' i : CrossIndex, seedAtCoset s (crossRowCoset i) z := by
  unfold oddCrossPoincare
  rw [ofComplex_apply_of_im_pos z.im_pos]

/-- The genuine arithmetic row sum has the required odd automorphy after reindexing the actual cosets. -/
theorem oddCrossPoincare_automorphic (s : ℂ) : OddMaassLaw (oddCrossPoincare s) := by
  intro h z
  change oddCrossPoincare s ((h : SL(2, ℤ)) • z : ℍ) = oddEtaPhase h z * oddCrossPoincare s z
  rw [oddCrossPoincare_coe, oddCrossPoincare_coe, ← tsum_mul_left]
  calc
    _ = ∑' i : CrossIndex, oddEtaPhase h z *
        seedAtCoset s (crossRowCoset (crossRowRightReindex h i)) z := by
      apply tsum_congr
      intro i
      rw [crossRowRightReindex_coset]
      exact seedAtGroupElement_smul s (crossRowElement i) h z
    _ = _ := (crossRowRightReindex h).tsum_eq
      (fun i => oddEtaPhase h z * seedAtCoset s (crossRowCoset i) z)

/-- In the width-four zero chart the actual row expansion is this same automorphic family. -/
theorem oddCrossPoincare_zero_chart (s : ℂ) (z : ℍ) :
    (∑' i : CrossIndex, actualCrossPhase z i * oddCrossSeed s z i) =
      (starRingEnd ℂ) (negativeSquareRootPhase ModularGroup.S (realDiagonalWidthFour • z)) *
        oddCrossPoincare s (ModularGroup.S • (realDiagonalWidthFour • z : ℍ) : ℍ) := by
  rw [oddCrossPoincare_coe, ← tsum_mul_left]
  apply tsum_congr
  intro i
  let q : ℍ := realDiagonalWidthFour • z
  let g := crossRowElement i
  have hW : scaledCrossMatrix i.2.1 • translatePoint i.2.2 z = (g : SL(2, ℤ)) • (ModularGroup.S • q) :=
    scaledCross_translate_eq_orbit i.2.1 i.2.2 z
  change (starRingEnd ℂ) (oddEtaPhase g (ModularGroup.S • q)) *
    (starRingEnd ℂ) (negativeSquareRootPhase ModularGroup.S q) * oddCrossSeed s z i =
    (starRingEnd ℂ) (negativeSquareRootPhase ModularGroup.S q) *
      seedAtGroupElement s g (ModularGroup.S • q)
  have hSeed : oddCrossSeed s z i = oddCrossAmbientSeed s ((g : SL(2, ℤ)) • (ModularGroup.S • q) : ℍ) := by
    change oddCrossAmbientSeed s (scaledCrossMatrix i.2.1 • translatePoint i.2.2 z : ℍ) = _
    rw [hW]
  rw [hSeed]
  unfold seedAtGroupElement
  ring

end
end ManuscriptAudit.Paper8OddCrossAutomorphy

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.Paper8OddCrossAutomorphy.oddCrossPoincare_automorphic,
      ``ManuscriptAudit.Paper8OddCrossAutomorphy.oddCrossPoincare_zero_chart] do
    let ax ← collectAxioms name
    let bad := ax.filter fun x => !allowed.contains x
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
