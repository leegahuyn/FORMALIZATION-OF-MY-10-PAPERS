import Lean.Util.CollectAxioms
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCrossCuspRowMajorant
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddCrossAutomorphy
import PrimalitySheafVerification.ManuscriptAudit.Paper8ModularCoreRectangle
import PrimalitySheafVerification.ManuscriptAudit.Paper8OddMaassHilbertCore
import PrimalitySheafVerification.ManuscriptAudit.ModularDomainFiniteVolume

/-! Uniform cusp-tail mass bounds for the actual uncut odd Poincaré family. -/

namespace ManuscriptAudit.Paper8OddCrossNativeCuspMass

open UpperHalfPlane Filter MeasureTheory Set
open Paper8OddCrossCuspRowMajorant Paper8OddCrossAutomorphy
open Paper8OddCrossPoincareConvergence Paper8OddCrossPoincareTranslate Paper8OddCrossPoincareKernel
open Paper8OddCrossScaledRows Paper8OddCrossCuspRows Paper8EtaPhaseCocycle Paper8EtaHalfWeightPhase
open Paper8EtaInverseWeightedVanishing (levelCharacter_sq)
open FiniteIndexWeightZeroCosets Paper8EtaCosetMass Paper8OddGlobalCutoffEnergy
open Paper8MaassStripFubini Paper8ModularCoreRectangle Paper8OddMaassHilbertCore
open Paper8NegativeEtaPhaseDifferential Paper8OddCrossPoincareHeight
open scoped MatrixGroups Topology ENNReal

noncomputable section

private def decayRate : ℝ := 2 * Real.pi * oddInfinityFrequency

private theorem decayRate_pos : 0 < decayRate := by
  unfold decayRate oddInfinityFrequency
  positivity

private theorem norm_nativeSeed (s : ℂ) (z : ℍ) :
    ‖oddCrossAmbientSeed s z‖ = z.im ^ s.re * Real.exp (-decayRate * z.im) := by
  change ‖(z.im : ℂ) ^ s * exponentialPhase ((oddInfinityFrequency : ℂ) * (z : ℂ))‖ = _
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos z.im_pos, exponentialPhase, Complex.norm_exp]
  have hRe : (2 * (Real.pi : ℂ) * Complex.I * ((oddInfinityFrequency : ℂ) * (z : ℂ))).re =
      -decayRate * z.im := by
    norm_num [decayRate, Complex.mul_re, Complex.mul_im] <;> ring
  rw [hRe]

private theorem nativeSeed_bounded_on_nonnegative_height (σ : ℝ) (hσ : 1 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 ≤ y → y ^ σ * Real.exp (-decayRate * y) ≤ C := by
  have hT := Real.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero σ decayRate decayRate_pos
  have hEvent : ∀ᶠ y : ℝ in atTop, y ^ σ * Real.exp (-decayRate * y) < 1 :=
    hT.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨L, hL⟩ := eventually_atTop.1 hEvent
  let R := max 1 L
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  let C := R ^ σ + 1
  have hPow : 0 ≤ R ^ σ := Real.rpow_nonneg hR _
  refine ⟨C, add_nonneg hPow zero_le_one, fun y hy => ?_⟩
  by_cases hyR : R ≤ y
  · exact (hL y ((le_max_right 1 L).trans hyR)).le.trans (le_add_of_nonneg_left hPow)
  · have hExp : Real.exp (-decayRate * y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr decayRate_pos.le) hy)
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hy _) hExp).trans
      ((Real.rpow_le_rpow hy (le_of_not_ge hyR) (by linarith)).trans (le_add_of_nonneg_right zero_le_one))

private theorem norm_nativeOddPhase (i : CrossIndex) (z : ℍ) : ‖oddEtaPhase (crossRowElement i) z‖ = 1 := by
  have hSq : ‖(levelCharacter (crossRowElement i) : ℂ)‖ ^ 2 = 1 := by
    rw [← norm_pow, levelCharacter_sq, norm_one]
  have hChi : ‖(levelCharacter (crossRowElement i) : ℂ)‖ = 1 := by
    nlinarith [norm_nonneg (levelCharacter (crossRowElement i) : ℂ)]
  rw [oddEtaPhase, norm_mul, hChi, negativePhase_norm, one_mul]

private theorem oddCrossPoincare_eq_native_terms (s : ℂ) (z : ℍ) :
    oddCrossPoincare s z = ∑' i : CrossIndex,
      (starRingEnd ℂ) (oddEtaPhase (crossRowElement i) z) *
        oddCrossAmbientSeed s ((crossRowElement i : SL(2, ℤ)) • z : ℍ) := by
  unfold oddCrossPoincare
  rw [ofComplex_apply_of_im_pos z.im_pos]

/-- For initial complex parameters the actual automorphic family is bounded on every modular
cusp tail, including all level-four quotient charts. -/
theorem exists_oddCrossPoincare_uniform_in_chart (s : ℂ) (hs : 1 < s.re) (g : SL(2, ℤ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, (1 / 2 : ℝ) ≤ z.im → |z.re| ≤ 1 →
      ‖oddCrossPoincare s (g • z : ℍ)‖ ≤ C := by
  classical
  obtain ⟨M, hM, hMnn, hMpoint⟩ := exists_summable_chart_nonvertical_height_majorant g hs
  obtain ⟨K, hK, hKpoint⟩ := nativeSeed_bounded_on_nonnegative_height s.re hs
  let N (i : CrossIndex) : ℝ := if (chartBottomPair g i).1 = 0 then K else 0
  have hNnn (i : CrossIndex) : 0 ≤ N i := by unfold N; split_ifs <;> positivity
  have hN : Summable N := by
    apply summable_of_hasFiniteSupport
    refine (finite_chartBottomPair_vertical g).subset ?_
    intro i hi
    by_contra h
    exact hi (if_neg h)
  let B (i : CrossIndex) : ℝ := M i + N i
  have hB : Summable B := hM.add hN
  have hBnn (i : CrossIndex) : 0 ≤ B i := add_nonneg (hMnn i) (hNnn i)
  refine ⟨∑' i, B i, tsum_nonneg hBnn, fun z hY hX => ?_⟩
  let f (i : CrossIndex) : ℂ :=
    (starRingEnd ℂ) (oddEtaPhase (crossRowElement i) (g • z)) *
      oddCrossAmbientSeed s ((crossRowElement i : SL(2, ℤ)) • (g • z : ℍ) : ℍ)
  have hF (i : CrossIndex) : ‖f i‖ ≤ B i := by
    let q : SL(2, ℤ) := (crossRowElement i : SL(2, ℤ)) * g
    have hNorm : ‖f i‖ = (q • z : ℍ).im ^ s.re * Real.exp (-decayRate * (q • z : ℍ).im) := by
      unfold f
      rw [norm_mul, Complex.norm_conj, norm_nativeOddPhase, one_mul, norm_nativeSeed,
        ← mul_smul]
    rw [hNorm]
    by_cases hC : (chartBottomPair g i).1 = 0
    · have hHeight : (q • z).im = z.im := integer_chart_height_eq_of_vertical q z hC
      rw [hHeight]
      exact (hKpoint z.im z.im_pos.le).trans (by
        unfold B N
        rw [if_pos hC]
        exact le_add_of_nonneg_left (hMnn i))
    · have hExp : Real.exp (-decayRate * (q • z : ℍ).im) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr decayRate_pos.le) (q • z : ℍ).im_pos.le
      exact ((mul_le_of_le_one_right (Real.rpow_nonneg (q • z : ℍ).im_pos.le _) hExp).trans
        (hMpoint z hY hX i hC)).trans (le_add_of_nonneg_right (hNnn i))
  have hSum : Summable (fun i => ‖f i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hB
  rw [oddCrossPoincare_eq_native_terms]
  exact (norm_tsum_le_tsum_norm hSum).trans (hSum.tsum_le_tsum hF hB)

/-- The actual odd Poincaré family has finite quotient mass on the entire level-four domain
throughout its initial complex half-plane. -/
theorem lintegral_oddCrossPoincare_levelFour_lt_top (s : ℂ) (hs : 1 < s.re) :
    (∫⁻ z in levelFourCells, normSquareDensity (oddCrossPoincare s) z) < ⊤ := by
  let H := CongruenceSubgroup.Gamma0 4
  letI := rightCosetFintype H
  let D := normSquareDensity (oddCrossPoincare s)
  have hCore : (1 / 2 : ℝ) ≤ coreMinimumHeight := by
    unfold coreMinimumHeight
    by_contra! h
    have h₁ : Real.sqrt 3 < 1 := by linarith
    have h₂ := mul_pos (sub_pos.mpr h₁) (show 0 < 1 + Real.sqrt 3 by positivity)
    nlinarith only [h₂, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hCell (q : RightCoset H) :
      (∫⁻ z in translate (cellRepresentative H q) ModularGroup.fd, D z) < ⊤ := by
    let g := cellRepresentative H q
    have hM : MeasurePreserving (fun z : ℍ => g • z) (volume : Measure ℍ) volume :=
      measurePreserving_smul (g : GL (Fin 2) ℝ) volume
    have hEmb : MeasurableEmbedding (fun z : ℍ => g • z) :=
      measurableEmbedding_const_smul (g : GL (Fin 2) ℝ)
    change (∫⁻ z in translate g ModularGroup.fd, D z) < ⊤
    rw [← hM.setLIntegral_comp_emb hEmb D ModularGroup.fd]
    obtain ⟨C, hC, hPoint⟩ := exists_oddCrossPoincare_uniform_in_chart s hs g
    refine (setLIntegral_mono (g := fun _ => ENNReal.ofReal (C ^ 2)) measurable_const ?_).trans_lt ?_
    · intro z hz
      have hY : (1 / 2 : ℝ) ≤ z.im := hCore.trans (fd_height_ge_coreMinimum hz)
      have hX : |z.re| ≤ (1 / 2 : ℝ) := hz.2
      unfold D normSquareDensity
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hPoint z hY (hX.trans (by norm_num))) 2)
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ModularDomainFiniteVolume.volume_fd_lt_top
  change (∫⁻ z in ⋃ q : RightCoset H, translate (cellRepresentative H q) ModularGroup.fd, D z) < ⊤
  refine (lintegral_iUnion_le _ _).trans_lt ?_
  rw [tsum_fintype, ENNReal.sum_lt_top]
  exact fun q _ => hCell q


private def nativeTerm (s : ℂ) (i : CrossIndex) (z : ℍ) : ℂ :=
  (starRingEnd ℂ) (oddEtaPhase (crossRowElement i) z) *
    oddCrossAmbientSeed s ((crossRowElement i : SL(2, ℤ)) • z : ℍ)

private theorem continuous_nativeTerm (s : ℂ) (hs : 1 < s.re) (i : CrossIndex) :
    Continuous (nativeTerm s i) := by
  let g : SL(2, ℤ) := crossRowElement i
  have hNegative : Continuous (fun z : ℍ => negativePhase g z) := by
    have hEq : (fun z : ℍ => negativePhase g z) = fun z : ℍ => negativeEtaPhaseComplex g z :=
      funext (fun z => (negativeEtaPhaseComplex_coe g z).symm)
    rw [hEq]
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (negativeEtaPhaseComplex_differentiableAt g z).continuousAt.comp
      UpperHalfPlane.continuous_coe.continuousAt
  have hPow : Continuous (fun z : ℍ => (z.im : ℂ) ^ s) :=
    (Complex.continuous_ofReal_cpow_const (show 0 < s.re by linarith)).comp UpperHalfPlane.continuous_im
  have hExp : Continuous (fun z : ℍ => exponentialPhase ((oddInfinityFrequency : ℂ) * (z : ℂ))) := by
    unfold exponentialPhase
    fun_prop
  have hSeed : Continuous (fun z : ℍ => oddCrossAmbientSeed s z) := hPow.mul hExp
  have hEta : Continuous (fun z : ℍ => oddEtaPhase (crossRowElement i) z) :=
    continuous_const.mul hNegative
  exact (Complex.continuous_conj.comp hEta).mul
    (hSeed.comp (continuous_const_smul (crossRowElement i : SL(2, ℤ))))

private theorem summable_nativeTerm_norm (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    Summable (fun i => ‖nativeTerm s i z‖) := by
  let w : ℍ := realDiagonalWidthFour⁻¹ • (ModularGroup.S⁻¹ • z)
  have hw : ModularGroup.S • (realDiagonalWidthFour • w : ℍ) = z := by
    simp [w, smul_smul]
  refine (actualOddCrossSeries_summable s hs w).congr (fun i => ?_)
  have hRow : scaledCrossMatrix i.2.1 • translatePoint i.2.2 w =
      (crossRowElement i : SL(2, ℤ)) • z := by
    rw [scaledCross_translate_eq_orbit i.2.1 i.2.2 w, hw]
  have hSeed : oddCrossSeed s w i = oddCrossAmbientSeed s ((crossRowElement i : SL(2, ℤ)) • z : ℍ) := by
    change oddCrossAmbientSeed s (scaledCrossMatrix i.2.1 • translatePoint i.2.2 w : ℍ) = _
    rw [hRow]
  simp only [nativeTerm, norm_mul, actualCrossPhase_norm, Complex.norm_conj,
    norm_nativeOddPhase, one_mul, hSeed]

set_option maxHeartbeats 1800000 in
theorem measurable_oddCrossPoincare (s : ℂ) (hs : 1 < s.re) :
    Measurable (fun z : ℍ => oddCrossPoincare s z) := by
  classical
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset CrossIndex))
    (f := fun I z => ∑ i ∈ I, nativeTerm s i z)
  · intro I
    exact Finset.measurable_fun_sum I (fun i _ => (continuous_nativeTerm s hs i).measurable)
  · apply tendsto_pi_nhds.mpr
    intro z
    rw [oddCrossPoincare_eq_native_terms]
    exact (summable_nativeTerm_norm s hs z).of_norm.hasSum

/-- The native uncut family belongs to the actual level-four quotient L² space at its initial
parameters. -/
theorem memLp_oddCrossPoincare (s : ℂ) (hs : 1 < s.re) :
    MemLp (fun z : ℍ => oddCrossPoincare s z) 2 oddMaassMeasure := by
  have hMeas := measurable_oddCrossPoincare s hs
  apply (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).2
  constructor
  · exact (hMeas.norm.pow_const 2).aestronglyMeasurable
  · exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun z : ℍ =>
      sq_nonneg ‖oddCrossPoincare s z‖))).2 (lintegral_oddCrossPoincare_levelFour_lt_top s hs)


set_option maxHeartbeats 1800000 in
/-- The genuine arithmetic Poincaré series is holomorphic in its initial parameter at each
point of the upper half-plane. -/
theorem analyticOnNhd_oddCrossPoincare_parameter (z : ℍ) :
    AnalyticOnNhd ℂ (fun s => oddCrossPoincare s z) {s : ℂ | 1 < s.re} := by
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) (isOpen_lt continuous_const Complex.continuous_re)
  have hs₀ : 1 < s.re := hs
  let σ := (1 + s.re) / 2
  let τ := s.re + 1
  let U : Set ℂ := {v | σ < v.re ∧ v.re < τ}
  have hσ : 1 < σ := by unfold σ; linarith
  have hτ : 1 < τ := by unfold τ; linarith
  have hOpen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hSU : s ∈ U := by
    change σ < s.re ∧ s.re < τ
    dsimp [σ, τ]
    constructor <;> linarith
  let w : ℍ := realDiagonalWidthFour⁻¹ • (ModularGroup.S⁻¹ • z)
  have hw : ModularGroup.S • (realDiagonalWidthFour • w : ℍ) = z := by
    simp [w, smul_smul]
  obtain ⟨M, hM, hMpoint⟩ := exists_summable_crossHeightMajorant_on_box
    (a := w.im) (b := w.im) (R := |w.re|) hσ w.im_pos
  obtain ⟨N, hN, hNpoint⟩ := exists_summable_crossHeightMajorant_on_box
    (a := w.im) (b := w.im) (R := |w.re|) hτ w.im_pos
  let F (i : CrossIndex) (v : ℂ) := nativeTerm v i z
  have hF (i : CrossIndex) : DifferentiableOn ℂ (F i) U := by
    intro v _
    let q : ℍ := ((crossRowElement i : SL(2, ℤ)) • z : ℍ)
    have hPow : DifferentiableAt ℂ (fun t : ℂ => (q.im : ℂ) ^ t) v :=
      differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr q.im_pos.ne'))
    have hK : DifferentiableAt ℂ
        (fun _ : ℂ => exponentialPhase ((oddInfinityFrequency : ℂ) * (q : ℂ))) v :=
      differentiableAt_const _
    have hP : DifferentiableAt ℂ
        (fun _ : ℂ => (starRingEnd ℂ) (oddEtaPhase (crossRowElement i) z)) v :=
      differentiableAt_const _
    exact (hP.mul (hPow.mul hK)).differentiableWithinAt
  have hBound (i : CrossIndex) (v : ℂ) (hv : v ∈ U) : ‖F i v‖ ≤ M i + N i := by
    let q : ℍ := ((crossRowElement i : SL(2, ℤ)) • z : ℍ)
    have hRow : scaledCrossMatrix i.2.1 • translatePoint i.2.2 w = q := by
      rw [scaledCross_translate_eq_orbit i.2.1 i.2.2 w, hw]
    have hLo : q.im ^ σ ≤ M i := hRow ▸ hMpoint w le_rfl le_rfl le_rfl i
    have hHi : q.im ^ τ ≤ N i := hRow ▸ hNpoint w le_rfl le_rfl le_rfl i
    have hExp : Real.exp (-decayRate * q.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr decayRate_pos.le) q.im_pos.le)
    have hNorm : ‖F i v‖ ≤ q.im ^ v.re := by
      simp only [F, nativeTerm, norm_mul, Complex.norm_conj, norm_nativeOddPhase, one_mul, norm_nativeSeed]
      exact mul_le_of_le_one_right (Real.rpow_nonneg q.im_pos.le _) hExp
    have hv' : σ < v.re ∧ v.re < τ := hv
    apply hNorm.trans
    by_cases hq : q.im ≤ 1
    · exact ((Real.rpow_le_rpow_of_exponent_ge q.im_pos hq hv'.1.le).trans hLo).trans
        (le_add_of_nonneg_right ((Real.rpow_nonneg q.im_pos.le _).trans hHi))
    · exact ((Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hq) hv'.2.le).trans hHi).trans
        (le_add_of_nonneg_left ((Real.rpow_nonneg q.im_pos.le _).trans hLo))
  have hT := (Complex.differentiableOn_tsum_of_summable_norm (hM.add hN) hF hOpen hBound).differentiableAt
    (hOpen.mem_nhds hSU)
  have heq : (fun v => oddCrossPoincare v z) = fun v => ∑' i : CrossIndex, F i v :=
    funext (fun v => oddCrossPoincare_eq_native_terms v z)
  rw [heq]
  exact hT.differentiableWithinAt


end
end ManuscriptAudit.Paper8OddCrossNativeCuspMass

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.Paper8OddCrossNativeCuspMass.exists_oddCrossPoincare_uniform_in_chart,
      ``ManuscriptAudit.Paper8OddCrossNativeCuspMass.lintegral_oddCrossPoincare_levelFour_lt_top,
      ``ManuscriptAudit.Paper8OddCrossNativeCuspMass.measurable_oddCrossPoincare,
      ``ManuscriptAudit.Paper8OddCrossNativeCuspMass.memLp_oddCrossPoincare,
      ``ManuscriptAudit.Paper8OddCrossNativeCuspMass.analyticOnNhd_oddCrossPoincare_parameter] do
    let ax ← collectAxioms name
    let bad := ax.filter fun x => !allowed.contains x
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
