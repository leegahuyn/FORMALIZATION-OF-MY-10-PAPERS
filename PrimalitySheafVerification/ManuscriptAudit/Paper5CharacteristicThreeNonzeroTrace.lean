import Lean.Util.CollectAxioms
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import PrimalitySheafVerification.ManuscriptAudit.CubicTwoTorsion

/-!
# A good characteristic-three fiber with nonzero trace and trivial geometric torsion

For the fixed integral cubic y² = x³ - 7x + 1, the good fiber at 3 has
seven rational points and trace -3. Its projective point group over the
algebraic closure has no nonzero point killed by 3. This tests the
unrestricted good-prime implication in Paper 5, PDF page 182.
-/

namespace ManuscriptAudit.Paper5CharacteristicThreeNonzeroTrace

open WeierstrassCurve FiniteFieldPointCount CubicTwoTorsion

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def integralModel : WeierstrassCurve ℤ := ⟨0, 0, 0, -7, 1⟩

abbrev specialFiber : WeierstrassCurve (ZMod 3) :=
  integralModel.map (Int.castRingHom (ZMod 3))

theorem specialFiber_eq : specialFiber = shortCubic (1 : ZMod 3) 1 := by
  ext <;> decide

theorem specialFiber_discriminant : specialFiber.Δ = 1 := by
  rw [specialFiber_eq]
  decide

theorem rationalPointCount : Nat.card specialFiber.toProjective.Point = 7 := by
  rw [specialFiber_eq]
  have hΔ : (shortCubic (1 : ZMod 3) 1).Δ ≠ 0 := by decide
  have hChar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hEval (x : ZMod 3) : x ^ 3 - (1 : ZMod 3) * x + 1 = 1 := by
    rw [ZMod.pow_card, one_mul, sub_self, zero_add]
  have hOne : quadraticChar (ZMod 3) 1 = 1 := map_one (quadraticChar (ZMod 3))
  have hCount := shortCubic_projective_count_int hChar hΔ
  simp_rw [hEval, hOne] at hCount
  rw [Finset.sum_const, Finset.card_univ, nsmul_one, ZMod.card] at hCount
  norm_num at hCount
  exact_mod_cast hCount

theorem nonzeroTrace : (3 : ℤ) + 1 - Nat.card specialFiber.toProjective.Point = -3 := by
  rw [rationalPointCount]
  norm_num

/-- In characteristic three the discriminant depends only on the linear coefficient. -/
theorem shortCubic_discriminant_charThree {K : Type*} [Field K] [CharP K 3] (c A : K) :
    (shortCubic c A).Δ = c ^ 3 := by
  have h₃ : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hEight : -(8 : K) = 1 := by
    calc
      _ = 1 - (3 : K) ^ 2 := by ring
      _ = 1 := by simp [h₃]
  calc
    (shortCubic c A).Δ = -(8 : K) * c ^ 3 := by
      rw [WeierstrassCurve.Δ_of_char_three, WeierstrassCurve.b₂_of_char_three,
        WeierstrassCurve.b₄_of_char_three]
      simp [shortCubic, neg_mul]
    _ = c ^ 3 := by rw [hEight, one_mul]

private theorem double_eq_neg_of_three_nsmul_eq_zero {G : Type*} [AddCommGroup G]
    (P : G) (h : 3 • P = 0) : P + P = -P := by
  rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, one_nsmul, two_nsmul] at h
  calc
    P + P = (P + P) + (P + -P) := by rw [add_neg_cancel, add_zero]
    _ = ((P + P) + P) + -P := (add_assoc _ _ _).symm
    _ = -P := by rw [h, zero_add]

private theorem affine_three_torsion_zero {K : Type*} [Field K] [DecidableEq K] [CharP K 3]
    {c A : K} (hc : c ≠ 0) (P : (CubicAffine c A).Point) (hP : 3 • P = 0) : P = 0 := by
  have h₃ : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have h₂ : (2 : K) ≠ 0 := by
    intro h
    have hOne : (1 : K) = (3 : K) - 2 := by ring
    rw [h₃, h, sub_zero] at hOne
    exact one_ne_zero hOne
  cases P with
  | zero => rfl
  | some x y h =>
    exfalso
    let W := CubicAffine c A
    by_cases hy : y = 0
    · have htwo := (two_nsmul_affine_some_iff h₂ h).2 hy
      rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, htwo, zero_add, one_nsmul] at hP
      exact Affine.Point.some_ne_zero h hP
    · have hnegY (u v : K) : W.negY u v = -v := by
        simp [W, CubicAffine, shortCubic, Affine.negY]
      have hden : (2 : K) * y ≠ 0 := mul_ne_zero h₂ hy
      have hY : y ≠ W.negY x y := by
        rw [hnegY]
        intro he
        apply hden
        calc
          _ = y + y := two_mul y
          _ = (-y) + y := congrArg (fun z => z + y) he
          _ = 0 := neg_add_cancel y
      let ell := W.slope x x y y
      have hSlope : ell = -c / (2 * y) := by
        change W.slope x x y y = _
        rw [Affine.slope_of_Y_ne rfl hY, hnegY, sub_neg_eq_add, ← two_mul]
        simp [W, CubicAffine, shortCubic, h₃]
      have hEll : ell ≠ 0 := by
        rw [hSlope]
        exact div_ne_zero (neg_ne_zero.mpr hc) hden
      have hxCoord : W.addX x x ell = ell ^ 2 - x - x := by
        simp [W, CubicAffine, shortCubic, Affine.addX]
      have hDouble := double_eq_neg_of_three_nsmul_eq_zero (Affine.Point.some x y h) hP
      rw [Affine.Point.add_of_Y_ne hY, Affine.Point.neg_some] at hDouble
      have hx : W.addX x x ell = x := (Affine.Point.some.inj hDouble).1
      rw [hxCoord] at hx
      have hZero : ell ^ 2 = 0 := by
        calc
          ell ^ 2 = (ell ^ 2 - x - x) + x + x := by ring
          _ = (3 : K) * x := by rw [hx]; ring
          _ = 0 := by rw [h₃, zero_mul]
      exact pow_ne_zero 2 hEll hZero

/-- A smooth short-cubic model in characteristic three has trivial projective
three-torsion over every field on which it is considered. -/
theorem projective_good_shortCubic_three_torsion_zero {K : Type*} [Field K] [CharP K 3]
    {c A : K} (hΔ : (shortCubic c A).Δ ≠ 0)
    (P : (shortCubic c A).toProjective.Point) (hP : 3 • P = 0) : P = 0 := by
  classical
  have hc : c ≠ 0 := by
    intro h
    apply hΔ
    simp [shortCubic_discriminant_charThree, h]
  let e := Projective.Point.toAffineAddEquiv (W := (shortCubic c A).toProjective)
  apply e.injective
  rw [map_zero]
  exact affine_three_torsion_zero hc (e P) (by rw [← map_nsmul, hP, map_zero])

theorem specialFiber_baseChange {K : Type*} [Field K] [Algebra (ZMod 3) K] :
    specialFiber.baseChange K = shortCubic (1 : K) 1 := by
  rw [specialFiber_eq]
  simp [shortCubic, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem geometricThreeTorsionTrivial
    (P : (specialFiber.baseChange (AlgebraicClosure (ZMod 3))).toProjective.Point)
    (hP : 3 • P = 0) : P = 0 := by
  classical
  let K := AlgebraicClosure (ZMod 3)
  letI : CharP K 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) K).injective 3
  have hModel : specialFiber.baseChange K = shortCubic (1 : K) 1 := specialFiber_baseChange
  have h : ∀ Q : (specialFiber.baseChange K).toProjective.Point, 3 • Q = 0 → Q = 0 := by
    rw [hModel]
    exact projective_good_shortCubic_three_torsion_zero (by simp [shortCubic_discriminant_charThree])
  exact h P hP

/-- The three properties occur on the same actual integral model and its fiber. -/
theorem goodFiber_nonzeroTrace_trivialGeometricTorsion :
    specialFiber.Δ ≠ 0 ∧
      ((3 : ℤ) + 1 - Nat.card specialFiber.toProjective.Point ≠ 0) ∧
      (∀ P : (specialFiber.baseChange (AlgebraicClosure (ZMod 3))).toProjective.Point,
        3 • P = 0 → P = 0) := by
  refine ⟨?_, ?_, geometricThreeTorsionTrivial⟩
  · rw [specialFiber_discriminant]
    exact one_ne_zero
  · rw [nonzeroTrace]
    decide

end ManuscriptAudit.Paper5CharacteristicThreeNonzeroTrace

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
    ``ManuscriptAudit.Paper5CharacteristicThreeNonzeroTrace.specialFiber_eq,
    ``ManuscriptAudit.Paper5CharacteristicThreeNonzeroTrace.specialFiber_discriminant,
    ``ManuscriptAudit.Paper5CharacteristicThreeNonzeroTrace.rationalPointCount,
    ``ManuscriptAudit.Paper5CharacteristicThreeNonzeroTrace.nonzeroTrace,
    ``ManuscriptAudit.Paper5CharacteristicThreeNonzeroTrace.shortCubic_discriminant_charThree,
    ``ManuscriptAudit.Paper5CharacteristicThreeNonzeroTrace.projective_good_shortCubic_three_torsion_zero,
    ``ManuscriptAudit.Paper5CharacteristicThreeNonzeroTrace.specialFiber_baseChange,
    ``ManuscriptAudit.Paper5CharacteristicThreeNonzeroTrace.geometricThreeTorsionTrivial,
    ``ManuscriptAudit.Paper5CharacteristicThreeNonzeroTrace.goodFiber_nonzeroTrace_trivialGeometricTorsion] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"
