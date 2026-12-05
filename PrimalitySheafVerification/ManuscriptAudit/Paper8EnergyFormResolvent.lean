import Lean.Util.CollectAxioms
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! The variational inverse defined by the adjoint of a dense energy-space inclusion. -/

namespace ManuscriptAudit.Paper8EnergyFormResolvent

open scoped InnerProductSpace

noncomputable section

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def energyFormResolvent (J : V →L[ℂ] H) : H →L[ℂ] H :=
  J.comp J.adjoint

theorem energyFormResolvent_variational (J : V →L[ℂ] H) (f : H) (v : V) :
    ⟪v, J.adjoint f⟫_ℂ = ⟪J v, f⟫_ℂ :=
  J.adjoint_inner_right v f

theorem energyFormResolvent_symmetric (J : V →L[ℂ] H) :
    (energyFormResolvent J).IsSymmetric := by
  have hAdj : energyFormResolvent J = (energyFormResolvent J).adjoint := by
    simp only [energyFormResolvent, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).1 hAdj

theorem energyFormResolvent_nonnegative (J : V →L[ℂ] H) (f : H) :
    0 ≤ (⟪f, energyFormResolvent J f⟫_ℂ).re := by
  change 0 ≤ (⟪f, J (J.adjoint f)⟫_ℂ).re
  rw [← J.adjoint_inner_left]
  change 0 ≤ RCLike.re ⟪J.adjoint f, J.adjoint f⟫_ℂ
  rw [inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem energyFormResolvent_injective (J : V →L[ℂ] H)
    (hDense : J.range.topologicalClosure = ⊤) : Function.Injective (energyFormResolvent J) := by
  have hOrtho : J.rangeᗮ = ⊥ := Submodule.topologicalClosure_eq_top_iff.mp hDense
  have hKer : (energyFormResolvent J).ker = ⊥ := by
    rw [energyFormResolvent, J.ker_self_comp_adjoint, ← J.orthogonal_range, hOrtho]
  exact LinearMap.ker_eq_bot.mp hKer

theorem energyFormResolvent_compact (J : V →L[ℂ] H) (hCompact : IsCompactOperator J) :
    IsCompactOperator (energyFormResolvent J) :=
  hCompact.comp_clm J.adjoint

/-- The weak shifted energy equation is the adjoint equation on the form domain. -/
theorem energyFormResolvent_weak_iff (J : V →L[ℂ] H) (z : ℂ) (f : H) (u : V) :
    (∀ v : V, ⟪v, u⟫_ℂ - z * ⟪J v, J u⟫_ℂ = ⟪J v, f⟫_ℂ) ↔
      u = J.adjoint (f + z • J u) := by
  constructor
  · intro h
    apply ext_inner_left ℂ
    intro v
    rw [J.adjoint_inner_right, inner_add_right, inner_smul_right]
    exact (sub_eq_iff_eq_add.mp (h v))
  · intro h v
    have hInner : ⟪v, u⟫_ℂ = ⟪J v, f⟫_ℂ + z * ⟪J v, J u⟫_ℂ := by
      have hApplied := congrArg (fun w : V => ⟪v, w⟫_ℂ) h
      simpa only [J.adjoint_inner_right, inner_add_right, inner_smul_right] using hApplied
    exact sub_eq_iff_eq_add.mpr hInner

/-- The image of a weak solution solves the bounded resolvent equation in the ambient space. -/
theorem energyFormResolvent_weak_image (J : V →L[ℂ] H) (z : ℂ) (f : H) (u : V)
    (h : ∀ v : V, ⟪v, u⟫_ℂ - z * ⟪J v, J u⟫_ℂ = ⟪J v, f⟫_ℂ) :
    J u = energyFormResolvent J f + z • energyFormResolvent J (J u) := by
  have hAdj := (energyFormResolvent_weak_iff J z f u).mp h
  have hImage := congrArg (fun v : V => J v) hAdj
  simpa only [energyFormResolvent, ContinuousLinearMap.comp_apply, map_add, map_smul] using hImage

/-- A solution of the bounded resolvent equation lifts to a weak solution in the form domain. -/
theorem energyFormResolvent_weak_lift (J : V →L[ℂ] H) (z : ℂ) (f x : H)
    (h : x = energyFormResolvent J f + z • energyFormResolvent J x) :
    ∃ u : V, J u = x ∧
      ∀ v : V, ⟪v, u⟫_ℂ - z * ⟪J v, J u⟫_ℂ = ⟪J v, f⟫_ℂ := by
  let u := J.adjoint (f + z • x)
  have hImage : J u = x := by
    simpa only [u, energyFormResolvent, ContinuousLinearMap.comp_apply, map_add, map_smul] using h.symm
  refine ⟨u, hImage, (energyFormResolvent_weak_iff J z f u).mpr ?_⟩
  rw [hImage]

end
end ManuscriptAudit.Paper8EnergyFormResolvent

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``ManuscriptAudit.Paper8EnergyFormResolvent.energyFormResolvent_variational,
      ``ManuscriptAudit.Paper8EnergyFormResolvent.energyFormResolvent_injective,
      ``ManuscriptAudit.Paper8EnergyFormResolvent.energyFormResolvent_compact,
      ``ManuscriptAudit.Paper8EnergyFormResolvent.energyFormResolvent_weak_iff,
      ``ManuscriptAudit.Paper8EnergyFormResolvent.energyFormResolvent_weak_image,
      ``ManuscriptAudit.Paper8EnergyFormResolvent.energyFormResolvent_weak_lift] do
    let ax ← collectAxioms name
    let bad := ax.filter fun x => !allowed.contains x
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
