import Lean.Util.CollectAxioms
import Mathlib.AlgebraicGeometry.PullbackCarrier
import PrimalitySheafVerification.ManuscriptAudit.Paper2SmoothDisconnectedGraph

/-! The disconnected smooth curve used for Paper 2 is the literal fiber
at five of a smooth finite-type scheme over Spec ℤ. The disjoint
component identification is the actual scheme base change. -/

namespace ManuscriptAudit.Paper2DisconnectedArithmeticFiber

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithmeticLineModel (lineMap residueMap fiberFiveIso Five)
open Paper2SmoothDisconnectedGraph (twoLines coprodLine_smooth)

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

private abbrev ZLine := Spec (CommRingCat.of (Polynomial ℤ))
private abbrev X := ZLine ⨿ ZLine

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The actual family over Spec ℤ. -/
def family : X ⟶ Spec (CommRingCat.of ℤ) :=
  coprod.desc (lineMap ℤ) (lineMap ℤ)

theorem family_smooth : Smooth family :=
  coprodLine_smooth ℤ

theorem family_flat : Flat family := by
  letI : Smooth family := family_smooth
  infer_instance

theorem family_finite_type : LocallyOfFiniteType family ∧ QuasiCompact family := by
  letI : Smooth family := family_smooth
  refine ⟨inferInstance, ?_⟩
  let e := coprodMk ZLine ZLine
  letI : CompactSpace X := Function.Surjective.compactSpace e.continuous e.surjective
  exact quasiCompact_of_compactSpace _

abbrev fiber := pullback family residueMap

theorem fiber_smooth : Smooth (pullback.snd family residueMap) :=
  MorphismProperty.pullback_snd _ _ family_smooth

private abbrev lineFiber := ArithmeticLineModel.fiberFive
private abbrev lineProjection := pullback.fst (lineMap ℤ) residueMap
private abbrev projection := pullback.fst family residueMap

private abbrev lineInclusion (a : Bool) : ZLine ⟶ X :=
  if a then coprod.inr else coprod.inl

private theorem inclusion_over (a : Bool) : lineInclusion a ≫ family = lineMap ℤ := by
  cases a
  · exact coprod.inl_desc (lineMap ℤ) (lineMap ℤ)
  · exact coprod.inr_desc (lineMap ℤ) (lineMap ℤ)

private theorem right_square :
    IsPullback (pullback.snd family residueMap) projection residueMap family :=
  (IsPullback.of_hasPullback family residueMap).flip

/-- The two maps of affine-line fibers into the literal arithmetic fiber. -/
def fiberInclusion (a : Bool) : lineFiber ⟶ fiber :=
  right_square.lift (pullback.snd (lineMap ℤ) residueMap) (lineProjection ≫ lineInclusion a)
    (by rw [Category.assoc, inclusion_over, pullback.condition])

theorem fiberInclusion_isPullback (a : Bool) :
    IsPullback (fiberInclusion a) lineProjection projection (lineInclusion a) := by
  have h : IsPullback (pullback.snd (lineMap ℤ) residueMap) lineProjection residueMap
      (lineInclusion a ≫ family) := by
    rw [inclusion_over]
    exact (IsPullback.of_hasPullback (lineMap ℤ) residueMap).flip
  exact h.of_right' right_square

instance fiberInclusion_open (a : Bool) : IsOpenImmersion (fiberInclusion a) := by
  have h : IsOpenImmersion (lineInclusion a) := by
    cases a
    · exact inferInstanceAs (IsOpenImmersion (coprod.inl : ZLine ⟶ X))
    · exact inferInstanceAs (IsOpenImmersion (coprod.inr : ZLine ⟶ X))
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (fiberInclusion_isPullback a).flip h

theorem fiberInclusion_range (a : Bool) :
    Set.range (fiberInclusion a) = projection ⁻¹' Set.range (lineInclusion a) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨lineProjection y, ?_⟩
    exact (congrArg (fun f : lineFiber ⟶ X ↦ f y) (fiberInclusion_isPullback a).w).symm
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, -⟩ :=
      Scheme.exists_preimage_of_isPullback (fiberInclusion_isPullback a) x y hy.symm
    exact ⟨z, hz⟩

private theorem fibers_complementary :
    IsCompl (fiberInclusion false).opensRange (fiberInclusion true).opensRange := by
  have h : IsCompl (Set.range (lineInclusion false)) (Set.range (lineInclusion true)) :=
    isCompl_range_inl_inr ZLine ZLine
  have h' : IsCompl (Set.range (fiberInclusion false)) (Set.range (fiberInclusion true)) := by
    rw [fiberInclusion_range, fiberInclusion_range]
    exact h.map (CompleteLatticeHom.setPreimage projection)
  convert! h' using 1
  simp only [isCompl_iff, disjoint_iff, codisjoint_iff, ← TopologicalSpace.Opens.coe_inj]
  rfl

/-- The two components identified in the graph calculation are the
actual components of the fiber at five of the displayed integral family. -/
def fiberIso : fiber ≅ twoLines Five :=
  ((coprodIsCoprod lineFiber lineFiber).coconePointUniqueUpToIso
    (nonempty_isColimit_binaryCofanMk_of_isCompl (fiberInclusion false)
      (fiberInclusion true) fibers_complementary).some).symm ≪≫
    coprod.mapIso fiberFiveIso fiberFiveIso

end
end ManuscriptAudit.Paper2DisconnectedArithmeticFiber

open Lean Elab Command in
run_cmd do
  for name in [``ManuscriptAudit.Paper2DisconnectedArithmeticFiber.family_smooth,
      ``ManuscriptAudit.Paper2DisconnectedArithmeticFiber.family_flat,
      ``ManuscriptAudit.Paper2DisconnectedArithmeticFiber.family_finite_type,
      ``ManuscriptAudit.Paper2DisconnectedArithmeticFiber.fiber_smooth,
      ``ManuscriptAudit.Paper2DisconnectedArithmeticFiber.fiberInclusion_isPullback,
      ``ManuscriptAudit.Paper2DisconnectedArithmeticFiber.fiberInclusion_range,
      ``ManuscriptAudit.Paper2DisconnectedArithmeticFiber.fiberIso] do
    let ax ← collectAxioms name
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    unless ax.all (fun a ↦ allowed.contains a) do
      throwError m!"{name} depends on unexpected axioms {ax}"
    logInfo m!"{name} uses {ax}"
