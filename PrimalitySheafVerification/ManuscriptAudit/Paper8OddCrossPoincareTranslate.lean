import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCrossPoincareConvergence
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCuspFloquetPhase
import PrimalitySheafVerification.ManuscriptAudit.Paper8CrossCuspScalingWidths
import PrimalitySheafVerification.ManuscriptAudit.Paper8MaassCovariantPullback

/-! The exact right-cusp translation phase needed to unfold the first cross-cusp Fourier mode. -/

namespace ManuscriptAudit.Paper8OddCrossPoincareTranslate

open UpperHalfPlane MaassLaplacian Paper8OddCrossCuspNormalization
open Paper8OddCrossPoincareConvergence Paper8OddCrossPoincareHeight
open Paper8OddCrossPoincareKernel Paper8OddCrossScaledRows Paper8OddCrossCuspActualMultiplier
open Paper8OddCrossCuspRows Paper8CrossCuspScalingWidths Paper8OddCuspFloquetPhase
open Paper8EtaHalfWeightPhase Paper8EtaPhaseCocycle Paper8EtaPositiveLowerLeftMultiplier
open Paper8MaassCovariantGeometry Paper8MaassCovariantPullback
open scoped MatrixGroups

noncomputable section

theorem translatePoint_coe (n : ℤ) (z : ℍ) :
    (translatePoint n z : ℂ) = (n : ℂ) + (z : ℂ) := by
  calc
    _ = (n : ℂ) + complexPoint z.re z.im := by
      change complexPoint ((n : ℝ) + z.re) z.im = _
      unfold complexPoint
      push_cast
      ring
    _ = _ := by rw [show complexPoint z.re z.im = (z : ℂ) from Complex.re_add_im z]

theorem translatePoint_re (n : ℤ) (z : ℍ) : (translatePoint n z).re = (n : ℝ) + z.re := by
  change ((translatePoint n z : ℍ) : ℂ).re = _
  rw [translatePoint_coe, Complex.add_re, Complex.intCast_re]
  rfl

theorem translatePoint_zero (z : ℍ) : translatePoint 0 z = z := by
  apply UpperHalfPlane.ext
  rw [translatePoint_coe, Int.cast_zero, zero_add]

theorem realDiagonalWidthFour_smul_coe (z : ℍ) :
    ((realDiagonalWidthFour • z : ℍ) : ℂ) = 4 * (z : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change (((2 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ)) /
    (((0 : ℝ) : ℂ) * z + ((1 / 2 : ℝ) : ℂ)) = _
  norm_num <;> ring

theorem realDiagonalWidthFour_translate (n : ℤ) (z : ℍ) :
    ModularGroup.T ^ (4 * n) • (realDiagonalWidthFour • z : ℍ) =
      realDiagonalWidthFour • translatePoint n z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd,
    realDiagonalWidthFour_smul_coe, realDiagonalWidthFour_smul_coe, translatePoint_coe]
  push_cast
  ring

private theorem rightCuspStabilizer_mul_S (n : ℤ) :
    (rightCuspStabilizer n : SL(2, ℤ)) * ModularGroup.S = ModularGroup.S * ModularGroup.T ^ (4 * n) := by
  change (ModularGroup.S * ModularGroup.T ^ (4 * n) * ModularGroup.S⁻¹) * ModularGroup.S = _
  simp only [mul_assoc, inv_mul_cancel, mul_one]

theorem scaledCross_translate_eq_orbit {D : ℕ} (A : CrossRow D) (n : ℤ) (z : ℍ) :
    scaledCrossMatrix A • translatePoint n z =
      ((crossGroupElement A * rightCuspStabilizer n : CongruenceSubgroup.Gamma0 4) : SL(2, ℤ)) •
        (ModularGroup.S • (realDiagonalWidthFour • z : ℍ)) := by
  have hMat : scaledCrossMatrix A = (A.matrix : SL(2, ℝ)) * realDiagonalWidthFour := by
    apply Subtype.ext
    exact scaledCrossMatrix_as_product A
  have hAction (v : ℍ) : (A.matrix : SL(2, ℝ)) • v = A.matrix • v := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    rfl
  rw [hMat, mul_smul, hAction, ← realDiagonalWidthFour_translate n z,
    ← crossGroupElement_mul_S A, mul_smul]
  change (crossGroupElement A : SL(2, ℤ)) •
      (ModularGroup.S • (ModularGroup.T ^ (4 * n) • (realDiagonalWidthFour • z : ℍ))) =
    ((crossGroupElement A : SL(2, ℤ)) * (rightCuspStabilizer n : SL(2, ℤ))) •
      (ModularGroup.S • (realDiagonalWidthFour • z : ℍ))
  rw [mul_smul, ← mul_smul (rightCuspStabilizer n : SL(2, ℤ)),
    rightCuspStabilizer_mul_S, mul_smul]

def crossRowElement (i : CrossIndex) : CongruenceSubgroup.Gamma0 4 :=
  crossGroupElement i.2.1 * rightCuspStabilizer i.2.2

private def crossRowConstant (i : CrossIndex) : ℂ :=
  (starRingEnd ℂ) (levelCharacter (crossRowElement i) : ℂ) *
    ((starRingEnd ℂ) (principalEtaMultiplier ModularGroup.S))⁻¹

private theorem conjugate_negativePhase_eq_inv (g : SL(2, ℤ)) (z : ℍ) :
    (starRingEnd ℂ) (negativePhase g z) = (negativePhase g z)⁻¹ := by
  have h₀ : negativePhase g z ≠ 0 := by
    intro h
    have hn := negativePhase_norm g z
    simp [h] at hn
  rw [← one_div]
  apply (eq_div_iff h₀).2
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, negativePhase_norm]
  norm_num

private theorem actualCrossPhase_eq_chart_pullbacks (z : ℍ) (i : CrossIndex) :
    actualCrossPhase z i =
      crossRowConstant i * (negativePhase ModularGroup.S (realDiagonalWidthFour • z))⁻¹ *
        (negativePhase (crossRowElement i : SL(2, ℤ))
          (ModularGroup.S • (realDiagonalWidthFour • z : ℍ)))⁻¹ := by
  let q : ℍ := realDiagonalWidthFour • z
  let g := crossRowElement i
  have hS : 0 < ModularGroup.S 1 0 := by norm_num [ModularGroup.coe_S]
  have hNu : principalEtaMultiplier ModularGroup.S ≠ 0 := by
    intro h
    have hPow := principalEtaMultiplier_pow_twentyFour ModularGroup.S
    rw [h, zero_pow (by decide : (24 : ℕ) ≠ 0)] at hPow
    exact zero_ne_one hPow
  have hNuConj := (map_ne_zero (starRingEnd ℂ)).2 hNu
  have hPrincipal := congrArg (starRingEnd ℂ) (negativePhase_principal ModularGroup.S hS q)
  simp only [map_mul] at hPrincipal
  have hRoot : (starRingEnd ℂ) (negativeSquareRootPhase ModularGroup.S q) =
      ((starRingEnd ℂ) (principalEtaMultiplier ModularGroup.S))⁻¹ *
        (negativePhase ModularGroup.S q)⁻¹ := by
    rw [← conjugate_negativePhase_eq_inv, hPrincipal, ← mul_assoc, inv_mul_cancel₀ hNuConj, one_mul]
  change (starRingEnd ℂ) (oddEtaPhase g (ModularGroup.S • q)) *
      (starRingEnd ℂ) (negativeSquareRootPhase ModularGroup.S q) =
    crossRowConstant i * (negativePhase ModularGroup.S q)⁻¹ *
      (negativePhase (g : SL(2, ℤ)) (ModularGroup.S • q))⁻¹
  rw [oddEtaPhase, map_mul, conjugate_negativePhase_eq_inv, hRoot]
  change _ = ((starRingEnd ℂ) (levelCharacter g : ℂ) *
      ((starRingEnd ℂ) (principalEtaMultiplier ModularGroup.S))⁻¹) * _ * _
  ring

/-- The same seed on the ambient complex plane, restricted to the upper half-plane when used. -/
def oddCrossAmbientSeed (s w : ℂ) : ℂ :=
  (w.im : ℂ) ^ s * exponentialPhase ((oddInfinityFrequency : ℂ) * w)

private theorem oddCrossAmbientSeed_differentiableAt (s : ℂ) (z : ℍ) :
    DifferentiableAt ℝ (oddCrossAmbientSeed s) (z : ℂ) := by
  have hPower : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ) ^ s) z.im := by
    by_cases hs : s = 0
    · simp only [hs, Complex.cpow_zero]
      fun_prop
    · exact (hasDerivAt_ofReal_cpow_const z.im_ne_zero hs).differentiableAt
  have hIm : DifferentiableAt ℝ Complex.im (z : ℂ) := Complex.imCLM.differentiableAt
  have hPhase : Differentiable ℂ (fun w : ℂ => exponentialPhase ((oddInfinityFrequency : ℂ) * w)) := by
    unfold exponentialPhase
    fun_prop
  exact (hPower.comp (z : ℂ) hIm).mul (hPhase.differentiableAt.restrictScalars ℝ)

/-- Each arithmetic row is the two genuine weight-negative-half pullbacks, with the cusp width dilation. -/
def oddCrossAmbientTerm (s : ℂ) (i : CrossIndex) (w : ℂ) : ℂ :=
  crossRowConstant i *
    oddMaassPullback ModularGroup.S
      (oddMaassPullback (crossRowElement i : SL(2, ℤ)) (oddCrossAmbientSeed s)) (4 * w)

theorem oddCrossAmbientTerm_coe (s : ℂ) (z : ℍ) (i : CrossIndex) :
    oddCrossAmbientTerm s i z = actualCrossPhase z i * oddCrossSeed s z i := by
  unfold oddCrossAmbientTerm
  rw [← realDiagonalWidthFour_smul_coe, oddMaassPullback_coe, oddMaassPullback_coe,
    actualCrossPhase_eq_chart_pullbacks]
  have hSeed : oddCrossAmbientSeed s
      ((crossRowElement i : SL(2, ℤ)) • (ModularGroup.S • (realDiagonalWidthFour • z : ℍ)) : ℍ) =
      oddCrossSeed s z i := by
    have hw : scaledCrossMatrix i.2.1 • translatePoint i.2.2 z =
        (crossRowElement i : SL(2, ℤ)) • (ModularGroup.S • (realDiagonalWidthFour • z : ℍ)) :=
      scaledCross_translate_eq_orbit i.2.1 i.2.2 z
    change oddCrossAmbientSeed s
        ((crossRowElement i : SL(2, ℤ)) • (ModularGroup.S • (realDiagonalWidthFour • z : ℍ)) : ℍ) =
      oddCrossAmbientSeed s (scaledCrossMatrix i.2.1 • translatePoint i.2.2 z : ℍ)
    rw [hw]
  rw [hSeed]
  ring

private theorem maassCovariantValue_width_four {F : ℂ → ℂ} (z : ℍ)
    (hF : DifferentiableAt ℝ F ((realDiagonalWidthFour • z : ℍ) : ℂ)) (v : ℂ) :
    maassCovariantValue (fun w : ℂ => F (4 * w)) z v =
      maassCovariantValue F (realDiagonalWidthFour • z) v := by
  let q : ℍ := realDiagonalWidthFour • z
  let L : ℂ →L[ℝ] ℂ := (4 : ℝ) • ContinuousLinearMap.id ℝ ℂ
  have hLinFun : (fun w : ℂ => (4 : ℂ) * w) = (L : ℂ → ℂ) := by
    funext w
    simp only [L, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      Complex.real_smul, Complex.ofReal_ofNat]
  have hL : HasFDerivAt (fun w : ℂ => (4 : ℂ) * w) L (z : ℂ) := by
    rw [hLinFun]
    exact L.hasFDerivAt
  have hF' : HasFDerivAt F (fderiv ℝ F (q : ℂ)) ((4 : ℂ) * (z : ℂ)) := by
    rw [← realDiagonalWidthFour_smul_coe]
    exact hF.hasFDerivAt
  have hC := hF'.comp (z : ℂ) hL
  have hIm : q.im = 4 * z.im := by
    change (((realDiagonalWidthFour • z : ℍ) : ℂ)).im = _
    rw [realDiagonalWidthFour_smul_coe]
    norm_num [Complex.mul_im]
  unfold maassCovariantValue
  change (z.im : ℂ) * fderiv ℝ (fun w : ℂ => F (4 * w)) (z : ℂ) v +
      (Complex.I / 4) * (v.re : ℂ) * F (4 * (z : ℂ)) =
    (q.im : ℂ) * fderiv ℝ F (q : ℂ) v + (Complex.I / 4) * (v.re : ℂ) * F q
  rw [show fderiv ℝ (fun w : ℂ => F (4 * w)) (z : ℂ) = (fderiv ℝ F (q : ℂ)).comp L from hC.fderiv,
    ContinuousLinearMap.comp_apply, ← realDiagonalWidthFour_smul_coe, hIm]
  simp only [L, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_smul, Complex.real_smul]
  push_cast
  ring

set_option maxHeartbeats 1500000 in
/-- Exact covariant derivative of an actual Poincaré summand in its two modular charts. -/
theorem oddCrossAmbientTerm_covariantValue (s : ℂ) (z : ℍ) (i : CrossIndex) (v : ℂ) :
    let q : ℍ := realDiagonalWidthFour • z
    let g : SL(2, ℤ) := crossRowElement i
    maassCovariantValue (oddCrossAmbientTerm s i) z v =
      actualCrossPhase z i * maassCovariantValue (oddCrossAmbientSeed s)
        (scaledCrossMatrix i.2.1 • translatePoint i.2.2 z)
        (moebiusFrameRotation g (ModularGroup.S • q) *
          (moebiusFrameRotation ModularGroup.S q * v)) := by
  dsimp only
  let q : ℍ := realDiagonalWidthFour • z
  let g : SL(2, ℤ) := crossRowElement i
  let B := oddCrossAmbientSeed s
  let F := oddMaassPullback g B
  let G := oddMaassPullback ModularGroup.S F
  have hB : DifferentiableAt ℝ B ((g • (ModularGroup.S • q : ℍ) : ℍ) : ℂ) :=
    oddCrossAmbientSeed_differentiableAt s _
  have hF := oddMaassPullback_differentiableAt g (ModularGroup.S • q) hB
  have hG := oddMaassPullback_differentiableAt ModularGroup.S q hF
  have hScaled : DifferentiableAt ℝ (fun w : ℂ => G (4 * w)) (z : ℂ) := by
    have hLinear : DifferentiableAt ℝ (fun w : ℂ => (4 : ℂ) * w) (z : ℂ) := by fun_prop
    have h := hG
    change DifferentiableAt ℝ G (((realDiagonalWidthFour • z : ℍ)) : ℂ) at h
    rw [realDiagonalWidthFour_smul_coe] at h
    exact h.comp (z : ℂ) hLinear
  have hProduct : maassCovariantValue (oddCrossAmbientTerm s i) z v =
      crossRowConstant i * maassCovariantValue (fun w : ℂ => G (4 * w)) z v := by
    unfold maassCovariantValue
    change (z.im : ℂ) * fderiv ℝ (fun w : ℂ => crossRowConstant i * G (4 * w)) (z : ℂ) v +
        (Complex.I / 4) * (v.re : ℂ) * (crossRowConstant i * G (4 * (z : ℂ))) = _
    rw [fderiv_const_mul hScaled]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hProduct, maassCovariantValue_width_four z hG v]
  change crossRowConstant i * maassCovariantValue G q v = _
  rw [show G = oddMaassPullback ModularGroup.S F from rfl,
    maassCovariantValue_pullback ModularGroup.S q hF v, show F = oddMaassPullback g B from rfl,
    maassCovariantValue_pullback g (ModularGroup.S • q) hB]
  have hOrbit : scaledCrossMatrix i.2.1 • translatePoint i.2.2 z = g • (ModularGroup.S • q) :=
    scaledCross_translate_eq_orbit i.2.1 i.2.2 z
  rw [hOrbit, actualCrossPhase_eq_chart_pullbacks]
  ring

private theorem rightCuspStabilizer_phase (n : ℤ) (q : ℍ) :
    oddEtaPhase (rightCuspStabilizer n) (ModularGroup.S • q) *
      negativeSquareRootPhase ModularGroup.S q =
      negativeSquareRootPhase ModularGroup.S (ModularGroup.T ^ (4 * n) • q) *
        negativePhase (ModularGroup.T ^ (4 * n)) q := by
  have hChar : levelCharacter (rightCuspStabilizer n) = 1 := by
    rw [levelCharacter_apply]
    exact character_zero_translation (4 * n)
  have hC : 0 < ModularGroup.S 1 0 := by norm_num [ModularGroup.coe_S]
  have h := congrArg (fun g : SL(2, ℤ) => negativePhase g q) (rightCuspStabilizer_mul_S n)
  simp only [negativePhase_mul] at h
  rw [negativePhase_principal ModularGroup.S hC q,
    negativePhase_principal ModularGroup.S hC (ModularGroup.T ^ (4 * n) • q)] at h
  have hNu : principalEtaMultiplier ModularGroup.S ≠ 0 := by
    intro h0
    have hp := principalEtaMultiplier_pow_twentyFour ModularGroup.S
    rw [h0, zero_pow (by decide : (24 : ℕ) ≠ 0)] at hp
    exact zero_ne_one hp
  rw [oddEtaPhase, hChar, Int.cast_one, one_mul]
  apply mul_left_cancel₀ hNu
  calc
    _ = negativePhase (rightCuspStabilizer n : SL(2, ℤ)) (ModularGroup.S • q) *
      (principalEtaMultiplier ModularGroup.S * negativeSquareRootPhase ModularGroup.S q) := by ring
    _ = _ := h.trans (by ring)

private theorem conjugate_right_translation (n : ℤ) (q : ℍ) :
    (starRingEnd ℂ) (negativePhase (ModularGroup.T ^ (4 * n)) q) =
      exponentialPhase (((-oddZeroFrequency * (n : ℝ)) : ℝ) : ℂ) := by
  rw [negativePhase_T_pow, ← Complex.exp_conj, exponentialPhase]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I,
    oddZeroFrequency]
  push_cast
  ring

theorem actualCrossPhase_zero {D : ℕ} (A : CrossRow (D + 1)) (z : ℍ) :
    actualCrossPhase z ⟨D, A, 0⟩ =
      (starRingEnd ℂ) (oddEtaPhase (crossGroupElement A) (ModularGroup.S • (realDiagonalWidthFour • z : ℍ))) *
        (starRingEnd ℂ) (negativeSquareRootPhase ModularGroup.S (realDiagonalWidthFour • z)) := by
  have h0 : rightCuspStabilizer 0 = 1 := by
    apply Subtype.ext
    change ModularGroup.S * ModularGroup.T ^ (4 * (0 : ℤ)) * ModularGroup.S⁻¹ = 1
    simp
  change (starRingEnd ℂ) (oddEtaPhase (crossGroupElement A * rightCuspStabilizer 0)
      (ModularGroup.S • (realDiagonalWidthFour • z : ℍ))) * _ = _
  rw [h0, mul_one]

theorem actualCrossPhase_translate {D : ℕ} (A : CrossRow (D + 1)) (n : ℤ) (z : ℍ) :
    actualCrossPhase z ⟨D, A, n⟩ =
      actualCrossPhase (translatePoint n z) ⟨D, A, 0⟩ *
        exponentialPhase (((-oddZeroFrequency * (n : ℝ)) : ℝ) : ℂ) := by
  let q : ℍ := realDiagonalWidthFour • z
  let t : SL(2, ℤ) := ModularGroup.T ^ (4 * n)
  have hAct : (rightCuspStabilizer n : SL(2, ℤ)) • (ModularGroup.S • q) =
      ModularGroup.S • (t • q) := by
    rw [← mul_smul, rightCuspStabilizer_mul_S, mul_smul]
  change (starRingEnd ℂ) (oddEtaPhase (crossGroupElement A * rightCuspStabilizer n) (ModularGroup.S • q)) *
    (starRingEnd ℂ) (negativeSquareRootPhase ModularGroup.S q) = _
  rw [oddEtaPhase_mul, hAct, map_mul, mul_assoc, ← map_mul, rightCuspStabilizer_phase, map_mul,
    conjugate_right_translation, actualCrossPhase_zero]
  rw [show t • q = realDiagonalWidthFour • translatePoint n z from realDiagonalWidthFour_translate n z]
  ring

def oddCrossFourierTerm (s : ℂ) (z : ℍ) (i : CrossIndex) : ℂ :=
  actualCrossPhase z i * oddCrossSeed s z i *
    exponentialPhase (((-oddZeroFrequency * z.re) : ℝ) : ℂ)

theorem oddCrossFourierTerm_translate {D : ℕ} (A : CrossRow (D + 1)) (n : ℤ) (s : ℂ) (z : ℍ) :
    oddCrossFourierTerm s z ⟨D, A, n⟩ =
      oddCrossFourierTerm s (translatePoint n z) ⟨D, A, 0⟩ := by
  have hSeed : oddCrossSeed s z ⟨D, A, n⟩ =
      oddCrossSeed s (translatePoint n z) ⟨D, A, 0⟩ := by
    unfold oddCrossSeed
    simp only [translatePoint_zero]
  have hExp : exponentialPhase (((-oddZeroFrequency * (n : ℝ)) : ℝ) : ℂ) *
      exponentialPhase (((-oddZeroFrequency * z.re) : ℝ) : ℂ) =
      exponentialPhase (((-oddZeroFrequency * (translatePoint n z).re) : ℝ) : ℂ) := by
    rw [exponentialPhase, exponentialPhase, exponentialPhase, ← Complex.exp_add, translatePoint_re]
    congr 1
    push_cast
    ring
  unfold oddCrossFourierTerm
  rw [actualCrossPhase_translate, hSeed]
  calc
    _ = actualCrossPhase (translatePoint n z) ⟨D, A, 0⟩ *
        oddCrossSeed s (translatePoint n z) ⟨D, A, 0⟩ * _ := by
          rw [← hExp]
          ring
    _ = _ := rfl

end
end ManuscriptAudit.Paper8OddCrossPoincareTranslate

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.Paper8OddCrossPoincareTranslate.oddCrossFourierTerm_translate,
      ``ManuscriptAudit.Paper8OddCrossPoincareTranslate.oddCrossAmbientTerm_coe,
      ``ManuscriptAudit.Paper8OddCrossPoincareTranslate.oddCrossAmbientTerm_covariantValue] do
    let ax ← collectAxioms name
    let bad := ax.filter fun x => !allowed.contains x
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
