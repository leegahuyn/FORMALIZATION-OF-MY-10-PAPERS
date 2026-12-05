import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.RankTwoUnitCyclotomic
import PrimalitySheafVerification.ManuscriptAudit.WeierstrassCyclicArithmeticLinear

/-! Integral geometric Frobenius on the actual untwisted projective
étale H¹ tower, obtained as the inverse of the genuine arithmetic pullback. -/

namespace ManuscriptAudit.WeierstrassGeometricEtaleFrobenius

open AlgebraicGeometry CategoryTheory Module Polynomial
open PowerTateModule FullEtaleHOnePadic KummerUnitsSheaf
open WeierstrassProjectiveClosure WeierstrassProjectiveUnitTate
open WeierstrassCyclicArithmeticAction WeierstrassCyclicArithmeticLinear
open WeierstrassProjectivePointFrobeniusTate
open scoped Padic

noncomputable section

attribute [local instance] GeometricSkyscraperCohomology.etaleSiteHasExt

private abbrev V {k : Type} [Field k] (K : Type) [Field K] [Algebra k K]
    (W : WeierstrassCurve.Affine k) := W.baseChange K
private abbrev X {k : Type} [Field k] (K : Type) [Field K] [Algebra k K]
    (W : WeierstrassCurve.Affine k) := projectiveScheme (V K W)
private abbrev H {k : Type} [Field k] (K : Type) [Field K] [Algebra k K]
    (W : WeierstrassCurve.Affine k) := Sheaf.H (fullCoordinateUnitSheaf (X K W)) 1

variable (k K : Type) [Field k] [Fintype k] [Field K] [Algebra k K]
    [IsAlgClosed K] [DecidableEq K]
variable (W : WeierstrassCurve.Affine k) [W.IsElliptic]
variable (l : ℕ) [Fact l.Prime] [NeZero (l : K)]

private abbrev Cohom := CyclicHOne (X K W) l
private abbrev PointTate := Tate l (V K W).Point

/-- On true integral étale H¹, the inverse of genuine arithmetic
Frobenius has the native point Tate polynomial. -/
theorem arithmeticEquiv_geometricCharpoly
    [Module.Free ℤ_[l] (Cohom K W l)] [Module.Finite ℤ_[l] (Cohom K W l)]
    [Module.Free ℤ_[l] (PointTate K W l)] [Module.Finite ℤ_[l] (PointTate K W l)]
    (b : Basis (Fin 2) ℤ_[l] (PointTate K W l))
    (hq : IsUnit (Fintype.card k : ℤ_[l]))
    (hd : LinearMap.det (pointAction k K W l) = (Fintype.card k : ℤ_[l])) :
    ∃ f : Cohom K W l ≃ₗ[ℤ_[l]] Cohom K W l,
      f.toLinearMap = cyclicFrobenius l k K W ∧
      f.symm.toLinearMap.charpoly = (pointAction k K W l).charpoly := by
  let bU := b.map (unitTateEquiv (V K W) l).symm
  letI := Module.Free.of_basis bU
  letI := Module.Finite.of_basis bU
  let U := projectiveUnitAction k K W l
  let P := pointAction k K W l
  let C := cyclicFrobenius l k K W
  let e := comparison K W l
  have hChar : U.charpoly = P.charpoly :=
    projectiveUnitAction_charpoly k K W l b
  have hconst := congrArg (fun f : ℤ_[l][X] => f.eval 0) hChar
  rw [RankTwoUnitCyclotomic.charpoly_formula bU U, RankTwoUnitCyclotomic.charpoly_formula b P] at hconst
  have hdU : LinearMap.det U = (Fintype.card k : ℤ_[l]) :=
    (by simpa using hconst : LinearMap.det U = LinearMap.det P).trans hd
  obtain ⟨g, hg, hGeo⟩ := RankTwoUnitCyclotomic.inverse_charpoly bU U (e.conj C) hq
    (unitAction_eq_cyclic_smul K W l k) hdU
  let f := (e.trans g).trans e.symm
  refine ⟨f, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    change e.symm (g (e x)) = C x
    apply e.injective
    rw [e.apply_symm_apply]
    have hx := DFunLike.congr_fun hg (e x)
    change g (e x) = e (C (e.symm (e x))) at hx
    rwa [e.symm_apply_apply] at hx
  · have hConj : e.conj f.symm.toLinearMap = g.symm.toLinearMap := by
      apply LinearMap.ext
      intro x
      change e (e.symm (g.symm (e (e.symm x)))) = g.symm x
      rw [e.apply_symm_apply, e.apply_symm_apply]
    rw [← LinearEquiv.charpoly_conj e f.symm.toLinearMap, hConj, hGeo]
    exact hChar

end

end ManuscriptAudit.WeierstrassGeometricEtaleFrobenius

open Lean Elab Command in
run_cmd do
  let name := ``ManuscriptAudit.WeierstrassGeometricEtaleFrobenius.arithmeticEquiv_geometricCharpoly
  let ax ← collectAxioms name
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := ax.filter fun n => !allowed.contains n
  unless bad.isEmpty do
    throwError m!"{name} depends on unexpected axioms {bad}"
  logInfo m!"{name} uses {ax}"
