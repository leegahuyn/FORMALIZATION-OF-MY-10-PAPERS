import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.CubicAllGoodFiniteFieldTate
import PrimalitySheafVerification.ManuscriptAudit.FiniteFieldCardPadicUnit
import PrimalitySheafVerification.ManuscriptAudit.WeierstrassGeometricEtaleFrobenius

/-! Actual geometric étale H¹ and the integral Euler determinant of every
good centered cubic over a finite field, at every coefficient prime
different from the residue characteristic. -/

namespace ManuscriptAudit.CubicProjectiveGeometricEtaleEuler

open AlgebraicGeometry CategoryTheory Module Polynomial WeierstrassCurve
open PowerTateModule FullEtaleHOnePadic CubicThreeTorsionOrdinate CubicThreeTorsionCard
open CubicNonsplitFrobeniusTrace CubicNonsplitThreeAdicTrace
open CubicSplitExtensionTraceRecurrence Paper5GoodPrimeTateEuler
open WeierstrassProjectiveClosure WeierstrassProjectiveUnitTate
open WeierstrassCyclicArithmeticAction WeierstrassCyclicArithmeticLinear
open WeierstrassProjectivePointFrobeniusTate WeierstrassGeometricEtaleFrobenius
open scoped Padic

noncomputable section

attribute [local instance] GeometricSkyscraperCohomology.etaleSiteHasExt

variable (p : ℕ) [Fact p.Prime] (E L : Type) [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod p) E] [CharP E p]
    [Field L] [DecidableEq L] [Algebra E L] [Algebra (ZMod p) L]
    [IsAlgClosed L] [Algebra.IsAlgebraic (ZMod p) L]
variable (l : ℕ) [Fact l.Prime]

private theorem small_cast_ne_zero {n : ℕ} (hn : 0 < n) (h : n < p) : (n : E) ≠ 0 := by
  intro hz
  exact (Nat.not_dvd_of_pos_of_lt hn h) ((CharP.cast_eq_zero_iff E p n).mp hz)

private theorem base_elliptic (hp : 5 ≤ p) {a : E} (ha : a ≠ 0) :
    (Curve a).IsElliptic := by
  have h₂ : (2 : E) ≠ 0 :=
    small_cast_ne_zero p E (by decide : 0 < 2) (lt_of_lt_of_le (by decide : 2 < 5) hp)
  have h₃ : (3 : E) ≠ 0 :=
    small_cast_ne_zero p E (by decide : 0 < 3) (lt_of_lt_of_le (by decide : 3 < 5) hp)
  exact ⟨isUnit_iff_ne_zero.mpr (shortCubic_discriminant_ne_zero h₂ h₃ ha)⟩

private theorem coefficient_ne_zero (hpl : p ≠ l) : (l : L) ≠ 0 := by
  have hlE : (l : E) ≠ 0 := by
    intro hz
    have hd := (CharP.cast_eq_zero_iff E p l).mp hz
    rcases (Nat.dvd_prime (Fact.out : l.Prime)).mp hd with h | h
    · exact (Fact.out : p.Prime).ne_one h
    · exact hpl h
  simpa only [map_natCast] using (map_ne_zero (algebraMap E L)).mpr hlE

private def pointsTransport (W : Affine E) (V : Affine L) (h : W.baseChange L = V) :
    (W.baseChange L).Point ≃+ V.Point := by
  subst V
  exact AddEquiv.refl _

private theorem pointsTransport_frobenius (W : Affine E) [W.IsElliptic] (V : Affine L)
    (h : W.baseChange L = V) :
    (mapAddEquiv l (pointsTransport E L W V h)).conj (pointAction E L W l) =
      endMap l (pointMapAt E L W V h (FiniteField.frobeniusAlgHom E L)) := by
  subst V
  have hRefl : mapAddEquiv l (AddEquiv.refl (W.baseChange L).Point) =
      LinearEquiv.refl ℤ_[l] (Tate l (W.baseChange L).Point) := by
    apply LinearEquiv.ext
    intro x
    change (endMap l (1 : AddMonoid.End (W.baseChange L).Point)) x = x
    rw [map_one] <;> rfl
  change (mapAddEquiv l (AddEquiv.refl (W.baseChange L).Point)).conj
    (pointAction E L W l) = endMap l (pointMapAt E L W (W.baseChange L) rfl
      (FiniteField.frobeniusAlgHom E L))
  rw [hRefl] <;> rfl

private abbrev Cohom (a : E) :=
  CyclicHOne (projectiveScheme ((Curve a).baseChange L)) l

/-- The inverse of the genuine arithmetic pullback on the untwisted
étale tower has the integral point-count characteristic polynomial and
the exact Euler determinant. The actual tower itself has rank two. -/
theorem geometric_frobenius_euler (hp : 5 ≤ p) {a : E} (ha : a ≠ 0) (hpl : p ≠ l) :
    letI : (Curve a).IsElliptic := base_elliptic p E hp ha
    letI : NeZero (l : L) := ⟨coefficient_ne_zero p E L l hpl⟩
    ∃ (b : Basis (Fin 2) ℤ_[l] (Cohom E L l a))
      (f : Cohom E L l a ≃ₗ[ℤ_[l]] Cohom E L l a),
      f.toLinearMap = cyclicFrobenius l E L (Curve a) ∧
      (LinearMap.toMatrix b b f.symm.toLinearMap).charpoly =
        X ^ 2 - C (signedTrace a : ℤ_[l]) * X + C (Fintype.card E : ℤ_[l]) ∧
      ∀ z : ℤ_[l],
        LinearMap.det ((1 : Module.End ℤ_[l] (Cohom E L l a)) - z • f.symm.toLinearMap) =
          (localNumerator (signedTrace a) (Fintype.card E)).eval₂ (Int.castRingHom ℤ_[l]) z := by
  letI : (Curve a).IsElliptic := base_elliptic p E hp ha
  letI : NeZero (l : L) := ⟨coefficient_ne_zero p E L l hpl⟩
  let W : Affine E := Curve a
  let V : Affine L := Curve (algebraMap E L a)
  have hV : W.baseChange L = V := centered_baseChange E L a
  let u := mapAddEquiv l (pointsTransport E L W V hV)
  let B := CubicAllGoodFiniteFieldTate.basis p E L l hp ha hpl
  let bP := B.map u.symm
  let bU := bP.map (unitTateEquiv (W.baseChange L) l).symm
  let b := bU.map (comparison L W l).symm
  letI := Module.Free.of_basis B
  letI := Module.Finite.of_basis B
  letI := Module.Free.of_basis bP
  letI := Module.Finite.of_basis bP
  letI := Module.Free.of_basis b
  letI := Module.Finite.of_basis b
  let P := pointAction E L W l
  have ht : u.conj P = CubicAllGoodFiniteFieldTate.actual E L l a :=
    pointsTransport_frobenius E L l W V hV
  have hP : P.charpoly = X ^ 2 - C (signedTrace a : ℤ_[l]) * X + C (Fintype.card E : ℤ_[l]) := by
    rw [← LinearEquiv.charpoly_conj u P, ht]
    exact CubicAllGoodFiniteFieldTate.charpoly p E L l hp ha hpl
  have hd : LinearMap.det P = (Fintype.card E : ℤ_[l]) :=
    (RankTwoUnitCyclotomic.trace_det_of_charpoly bP P _ _ hP).2
  have hq := FiniteFieldCardPadicUnit.isUnit_card p l E hpl
  obtain ⟨f, hf, hGeo⟩ := arithmeticEquiv_geometricCharpoly E L W l bP hq hd
  have hChar := hGeo.trans hP
  have hCoeff := RankTwoUnitCyclotomic.trace_det_of_charpoly b f.symm.toLinearMap _ _ hChar
  refine ⟨b, f, hf, (LinearMap.charpoly_toMatrix f.symm.toLinearMap b).trans hChar, ?_⟩
  intro z
  rw [RankTwoEulerDeterminant.linear_determinant b, hCoeff.1, hCoeff.2, localNumerator_eval]
  ring

end

end ManuscriptAudit.CubicProjectiveGeometricEtaleEuler

open Lean Elab Command in
run_cmd do
  let name := ``ManuscriptAudit.CubicProjectiveGeometricEtaleEuler.geometric_frobenius_euler
  let ax ← collectAxioms name
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := ax.filter fun n => !allowed.contains n
  unless bad.isEmpty do
    throwError m!"{name} depends on unexpected axioms {bad}"
  logInfo m!"{name} uses {ax}"
