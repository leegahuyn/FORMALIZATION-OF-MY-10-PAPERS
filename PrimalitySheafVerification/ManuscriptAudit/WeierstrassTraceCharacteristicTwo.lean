import Lean.Util.CollectAxioms
import Mathlib.Tactic.Ring
import PrimalitySheafVerification.ManuscriptAudit.CubicGeometricConverse

/-!
# The good prime-field curve criterion in characteristic two

This works with the general Weierstrass equation. In characteristic two
a nonidentity two-torsion point has abscissa satisfying a₁x + a₃ = 0.
Over the prime field its ordinate then exists because squaring is the identity.
-/

namespace ManuscriptAudit.WeierstrassTraceCharacteristicTwo

open WeierstrassCurve CubicGeometricConverse

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem neg_eq_self_iff_two_nsmul {G : Type*} [AddCommGroup G] (P : G) :
    -P = P ↔ 2 • P = 0 := by
  rw [two_nsmul]
  constructor
  · intro h
    simpa only [h] using neg_add_cancel P
  · intro h
    calc
      -P = -P + 0 := (add_zero _).symm
      _ = -P + (P + P) := by rw [h]
      _ = P := by rw [← add_assoc, neg_add_cancel, zero_add]

/-- The actual coordinate equation for nonidentity two-torsion in characteristic two. -/
theorem affine_two_nsmul_iff {K : Type*} [Field K] [DecidableEq K] [CharP K 2]
    {W : WeierstrassCurve.Affine K} {x y : K} (h : W.Nonsingular x y) :
    (2 • (Affine.Point.some x y h : W.Point) = 0) ↔ W.a₁ * x + W.a₃ = 0 := by
  have h₂ : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hNeg : -y = y := by
    calc
      -y = y - (2 : K) * y := by ring
      _ = y := by simp [h₂]
  have hOrdinate : W.negY x y = y - (W.a₁ * x + W.a₃) := by
    rw [Affine.negY, hNeg, sub_sub]
  rw [← neg_eq_self_iff_two_nsmul, Affine.Point.neg_some]
  constructor
  · intro hEq
    let ordinate : W.Point → K := fun
      | .zero => 0
      | .some _ z _ => z
    have hY : W.negY x y = y := congrArg ordinate hEq
    rw [hOrdinate] at hY
    exact sub_eq_self.mp hY
  · intro hZero
    have hY : W.negY x y = y := by rw [hOrdinate, hZero, sub_zero]
    simp only [hY]

/-- If a₁ vanishes on a good characteristic-two model, its point group
has trivial two-torsion over the given coefficient field. -/
theorem projective_two_torsion_trivial_of_a1_eq_zero
    {K : Type*} [Field K] [CharP K 2] {W : WeierstrassCurve K}
    (hΔ : W.Δ ≠ 0) (hA : W.a₁ = 0) (P : W.toProjective.Point)
    (hP : 2 • P = 0) : P = 0 := by
  classical
  have h₃ : W.a₃ ≠ 0 := by
    intro h₃
    apply hΔ
    rw [WeierstrassCurve.Δ_of_char_two, hA, h₃]
    simp
  let e := Projective.Point.toAffineAddEquiv (W := W.toProjective)
  apply e.injective
  rw [map_zero]
  have hT : 2 • e P = 0 := by rw [← map_nsmul, hP, map_zero]
  have affineZero (Q : W.toAffine.Point) (hQ : 2 • Q = 0) : Q = 0 := by
    cases Q with
    | zero => rfl
    | some x y h =>
      have hX := (affine_two_nsmul_iff h).1 hQ
      change W.a₁ * x + W.a₃ = 0 at hX
      rw [hA, zero_mul, zero_add] at hX
      exact (h₃ hX).elim
  exact affineZero (e P) hT

/-- On the prime field, nonzero a₁ gives a genuine nonidentity rational two-torsion point. -/
theorem exists_rational_two_torsion_of_a1_ne_zero {W : WeierstrassCurve (ZMod 2)}
    (hΔ : W.Δ ≠ 0) (hA : W.a₁ ≠ 0) :
    ∃ P : W.toProjective.Point, P ≠ 0 ∧ 2 • P = 0 := by
  classical
  let x := -W.a₃ / W.a₁
  let y := x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆
  have hx : W.a₁ * x + W.a₃ = 0 := by
    change W.a₁ * (-W.a₃ / W.a₁) + W.a₃ = 0
    rw [mul_comm W.a₁ _, div_mul_cancel₀ _ hA, neg_add_cancel]
  have h : W.toAffine.Nonsingular x y := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1
    rw [Affine.equation_iff]
    change y ^ 2 + W.a₁ * x * y + W.a₃ * y = y
    calc
      _ = y ^ 2 + (W.a₁ * x + W.a₃) * y := by ring
      _ = y := by rw [hx, zero_mul, add_zero, ZMod.pow_card]
  let e := (Projective.Point.toAffineAddEquiv (W := W.toProjective)).symm
  let P : W.toAffine.Point := Affine.Point.some x y h
  have hP : P ≠ 0 := Affine.Point.some_ne_zero h
  have hT : 2 • P = 0 := (affine_two_nsmul_iff h).2 hx
  refine ⟨e P, ?_, ?_⟩
  · intro hZero
    apply hP
    exact e.injective (hZero.trans (map_zero e).symm)
  · rw [← map_nsmul, hT, map_zero]

private theorem two_dvd_rational_count_of_torsion {W : WeierstrassCurve (ZMod 2)}
    (P : W.toProjective.Point) (hP : P ≠ 0) (hT : 2 • P = 0) :
    2 ∣ Nat.card W.toProjective.Point := by
  classical
  let e := Projective.Point.toAffineAddEquiv (W := W.toProjective)
  let eFinite := e.toEquiv.trans W.toAffine.nonsingularPointEquiv
  letI : Finite (WithZero {xy : (ZMod 2) × (ZMod 2) // W.toAffine.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Finite (Option {xy : (ZMod 2) × (ZMod 2) // W.toAffine.Nonsingular xy.1 xy.2}))
  letI : Finite W.toProjective.Point := Finite.of_injective eFinite eFinite.injective
  have hd : addOrderOf P ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.2 hT
  have ho : addOrderOf P = 2 :=
    ((Nat.dvd_prime Nat.prime_two).1 hd).resolve_left (fun h => hP (AddMonoid.addOrderOf_eq_one_iff.1 h))
  simpa only [ho] using addOrderOf_dvd_natCard P

/-- For the actual good characteristic-two reduction, rational oddness
is equivalent to trivial two-torsion over the algebraic closure. -/
theorem rational_count_not_dvd_iff_geometric_torsion_trivial {W : WeierstrassCurve (ZMod 2)}
    (hΔ : W.Δ ≠ 0) :
    ¬ 2 ∣ Nat.card W.toProjective.Point ↔
      ∀ P : (W.baseChange (AlgebraicClosure (ZMod 2))).toProjective.Point,
        2 • P = 0 → P = 0 := by
  constructor
  · intro hCount P hP
    have hA : W.a₁ = 0 := by
      by_contra hn
      obtain ⟨Q, hQ, hT⟩ := exists_rational_two_torsion_of_a1_ne_zero hΔ hn
      exact hCount (two_dvd_rational_count_of_torsion Q hQ hT)
    let L := AlgebraicClosure (ZMod 2)
    letI : CharP L 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) L).injective 2
    have hΔL : (W.baseChange L).Δ ≠ 0 := by
      change (W.map (algebraMap (ZMod 2) L)).Δ ≠ 0
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero (algebraMap (ZMod 2) L)).2 hΔ
    have hAL : (W.baseChange L).a₁ = 0 := by
      change algebraMap (ZMod 2) L W.a₁ = 0
      rw [hA, map_zero]
    exact projective_two_torsion_trivial_of_a1_eq_zero hΔL hAL P hP
  · intro hTrivial hd
    have hModel : W.baseChange (ZMod 2) = W := by
      ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]
    have hDvd : 2 ∣ Nat.card (W.baseChange (ZMod 2)).toProjective.Point := by
      rw [hModel]
      exact hd
    obtain ⟨Q, hQ, hT⟩ := exists_algebraicClosure_point_of_card_dvd W 2 hDvd
    exact hQ (hTrivial Q hT)

private theorem natCast_eq_one_iff_not_dvd_two (n : ℕ) : (n : ZMod 2) = 1 ↔ ¬ 2 ∣ n := by
  rw [← CharP.cast_eq_zero_iff (ZMod 2) 2 n]
  constructor
  · intro h₁ h₀
    exact one_ne_zero (h₁.symm.trans h₀)
  · intro h₀
    have hSq : (n : ZMod 2) ^ 2 = (n : ZMod 2) := ZMod.pow_card _
    have hProd : (n : ZMod 2) * ((n : ZMod 2) - 1) = 0 := by
      rw [mul_sub, ← pow_two, mul_one, hSq, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left h₀)

/-- The integer Frobenius trace at two is even precisely for the good
reductions with trivial geometric two-torsion. -/
theorem trace_dvd_iff_geometric_torsion_trivial {W : WeierstrassCurve (ZMod 2)}
    (hΔ : W.Δ ≠ 0) :
    (2 : ℤ) ∣ ((2 : ℤ) + 1 - (Nat.card W.toProjective.Point : ℤ)) ↔
      ∀ P : (W.baseChange (AlgebraicClosure (ZMod 2))).toProjective.Point,
        2 • P = 0 → P = 0 := by
  have hTwo : ((2 : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).2 (by decide)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_add,
    Int.cast_one, hTwo, zero_add, Int.cast_natCast, sub_eq_zero]
  exact eq_comm.trans ((natCast_eq_one_iff_not_dvd_two _).trans
    (rational_count_not_dvd_iff_geometric_torsion_trivial hΔ))

end ManuscriptAudit.WeierstrassTraceCharacteristicTwo

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.WeierstrassTraceCharacteristicTwo.affine_two_nsmul_iff,
      ``ManuscriptAudit.WeierstrassTraceCharacteristicTwo.projective_two_torsion_trivial_of_a1_eq_zero,
      ``ManuscriptAudit.WeierstrassTraceCharacteristicTwo.exists_rational_two_torsion_of_a1_ne_zero,
      ``ManuscriptAudit.WeierstrassTraceCharacteristicTwo.rational_count_not_dvd_iff_geometric_torsion_trivial,
      ``ManuscriptAudit.WeierstrassTraceCharacteristicTwo.trace_dvd_iff_geometric_torsion_trivial] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"
