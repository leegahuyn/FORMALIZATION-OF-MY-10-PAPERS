import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.CubicGeometricConverse
import PrimalitySheafVerification.ManuscriptAudit.EllipticFiniteDescent
import PrimalitySheafVerification.ManuscriptAudit.WeierstrassHassePointCount
import PrimalitySheafVerification.ManuscriptAudit.WeierstrassTraceCharacteristicTwo

/-!
# The Frobenius trace criterion for every good prime-field curve

A good Weierstrass curve over the prime field has trivial geometric
p-torsion exactly when its actual Frobenius trace is divisible by p.
In odd characteristic the proof uses finite-coordinate descent and the
actual degree-(p-1) extension count. At two it uses the coordinate
classification on the genuine generalized Weierstrass model.
-/

namespace ManuscriptAudit.WeierstrassGeometricTraceCriterion

open WeierstrassCurve
open WeierstrassHassePointCount (hasseCoefficient projective_extension_count_cast
  trace_cast_eq_hasseCoefficient)
open CubicGeometricConverse (exists_algebraicClosure_point_of_card_dvd)

variable {p : ℕ} [Fact p.Prime]

/-- The signed count of the actual projective points over the prime field. -/
def frobeniusTrace (W : WeierstrassCurve (ZMod p)) : ℤ :=
  (p : ℤ) + 1 - (Nat.card W.toProjective.Point : ℤ)

abbrev GeometricPoints (W : WeierstrassCurve (ZMod p)) :=
  (W.baseChange (AlgebraicClosure (ZMod p))).toProjective.Point

private theorem nsmul_eq_zero_of_card_coprime {G : Type*} [AddGroup G] [Finite G]
    (h : ¬ p ∣ Nat.card G) (Q : G) (hQ : p • Q = 0) : Q = 0 := by
  have hc : p.Coprime (Nat.card G) := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr h
  have hd : addOrderOf Q ∣ p.gcd (Nat.card G) :=
    Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hQ) (addOrderOf_dvd_natCard Q)
  rw [hc.gcd_eq_one] at hd
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

/-- A zero Hasse coefficient rules out nonidentity p-torsion after every
algebraic extension of the actual base field. -/
theorem geometric_torsion_trivial_of_hasse_eq_zero (W : WeierstrassCurve (ZMod p))
    (hpTwo : p ≠ 2) (hΔ : W.Δ ≠ 0) (h₀ : hasseCoefficient W = 0)
    {L : Type} [Field L] [Algebra (ZMod p) L] [Algebra.IsAlgebraic (ZMod p) L]
    (P : (W.baseChange L).toProjective.Point) (hP : p • P = 0) :
    P = 0 := by
  classical
  let e := Projective.Point.toAffineAddEquiv (W := (W.baseChange L).toProjective)
  apply e.injective
  rw [map_zero]
  refine EllipticFiniteDescent.torsion_eq_zero_of_finite_fields
    W.toAffine p ?_ (e P) ?_
  · intro E hE Q hQ
    letI : Finite E := hE
    letI : Fintype E := Fintype.ofFinite E
    letI : FiniteDimensional (ZMod p) E := Module.Finite.of_finite
    letI : DecidableEq E := inferInstanceAs (DecidableEq {x : L // x ∈ E})
    letI : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
    let r := Module.finrank (ZMod p) E
    have hr : 0 < r := Module.finrank_pos
    have hCard : Fintype.card E = p ^ r := by
      simpa only [r, ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod p) (V := E))
    have hCount := projective_extension_count_cast (E := E) W hpTwo hΔ r hCard
    rw [h₀, map_zero, zero_pow hr.ne', sub_zero] at hCount
    let WE := W.baseChange E
    let eE := Projective.Point.toAffineAddEquiv (W := WE.toProjective)
    let eFinite := eE.toEquiv.trans WE.toAffine.nonsingularPointEquiv
    letI : Finite (WithZero {xy : E × E // WE.toAffine.Nonsingular xy.1 xy.2}) :=
      inferInstanceAs (Finite (Option {xy : E × E // WE.toAffine.Nonsingular xy.1 xy.2}))
    letI : Finite WE.toProjective.Point := Finite.of_injective eFinite eFinite.injective
    have hNotDvd : ¬ p ∣ Nat.card WE.toProjective.Point := by
      intro hd
      exact zero_ne_one (((CharP.cast_eq_zero_iff E p _).2 hd).symm.trans hCount)
    have hKilled : p • eE.symm Q = 0 := by rw [← map_nsmul, hQ, map_zero]
    have hZero := nsmul_eq_zero_of_card_coprime hNotDvd (eE.symm Q) hKilled
    apply eE.symm.injective
    simpa only [map_zero] using hZero
  · rw [← map_nsmul, hP, map_zero]

/-- A nonzero coefficient produces a geometric point of order p from the
genuine degree-(p−1) finite extension. -/
theorem exists_geometric_torsion_of_hasse_ne_zero (W : WeierstrassCurve (ZMod p))
    (hpTwo : p ≠ 2) (hΔ : W.Δ ≠ 0) (hn : hasseCoefficient W ≠ 0) :
    ∃ P : GeometricPoints W, P ≠ 0 ∧ p • P = 0 := by
  classical
  let r := p - 1
  let F := GaloisField p r
  letI : Fintype F := Fintype.ofFinite F
  letI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hr : r ≠ 0 := by dsimp only [r]; omega
  have hCard : Fintype.card F = p ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p r hr
  have hCount := projective_extension_count_cast (E := F) W hpTwo hΔ r hCard
  have hPow : hasseCoefficient W ^ r = 1 := ZMod.pow_card_sub_one_eq_one hn
  rw [← map_pow, hPow, map_one, sub_self] at hCount
  have hDvd : p ∣ Nat.card (W.baseChange F).toProjective.Point :=
    (CharP.cast_eq_zero_iff F p _).1 hCount
  exact exists_algebraicClosure_point_of_card_dvd W p hDvd

/-- For every good prime-field curve, p-divisibility of the signed count is
equivalent to trivial native geometric p-torsion. -/
theorem trace_dvd_iff_geometric_torsion_trivial (W : WeierstrassCurve (ZMod p))
    (hΔ : W.Δ ≠ 0) :
    (p : ℤ) ∣ frobeniusTrace W ↔
      ∀ P : GeometricPoints W, p • P = 0 → P = 0 := by
  by_cases hpTwo : p = 2
  · subst p
    exact WeierstrassTraceCharacteristicTwo.trace_dvd_iff_geometric_torsion_trivial hΔ
  · have hCast : (frobeniusTrace W : ZMod p) = hasseCoefficient W :=
      trace_cast_eq_hasseCoefficient W hpTwo hΔ
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hCast]
    constructor
    · exact fun h₀ P hP => geometric_torsion_trivial_of_hasse_eq_zero W hpTwo hΔ h₀ P hP
    · intro h
      by_contra hn
      obtain ⟨Q, hQ, hKilled⟩ := exists_geometric_torsion_of_hasse_ne_zero W hpTwo hΔ hn
      exact hQ (h Q hKilled)

/-- A zero integer trace suffices for trivial geometric p-torsion, as
asserted in the second part of Claim 9.1 on physical page 182. -/
theorem trace_eq_zero_implies_geometric_torsion_trivial (W : WeierstrassCurve (ZMod p))
    (hΔ : W.Δ ≠ 0) (hTrace : frobeniusTrace W = 0) :
    ∀ P : GeometricPoints W, p • P = 0 → P = 0 := by
  apply (trace_dvd_iff_geometric_torsion_trivial W hΔ).1
  rw [hTrace]
  exact dvd_zero _

end ManuscriptAudit.WeierstrassGeometricTraceCriterion

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.WeierstrassGeometricTraceCriterion.geometric_torsion_trivial_of_hasse_eq_zero,
      ``ManuscriptAudit.WeierstrassGeometricTraceCriterion.exists_geometric_torsion_of_hasse_ne_zero,
      ``ManuscriptAudit.WeierstrassGeometricTraceCriterion.trace_dvd_iff_geometric_torsion_trivial,
      ``ManuscriptAudit.WeierstrassGeometricTraceCriterion.trace_eq_zero_implies_geometric_torsion_trivial] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"
