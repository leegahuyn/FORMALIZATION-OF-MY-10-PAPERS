import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.CuspProperNormalizationHomeomorphism
import PrimalitySheafVerification.ManuscriptAudit.ProetaleDiscreteSchemePullback
import PrimalitySheafVerification.ManuscriptAudit.ProetaleUniversalHomeomorphismHOne

/-! For the actual proper cusp normalization the natural constant
coefficient morphism is already an isomorphism. Its proper native
normalization defect therefore vanishes in every characteristic. -/

namespace ManuscriptAudit.CuspProperNormalizationConstantDefect

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CuspProperCompactification (projectiveCusp)
open CuspProjectiveNormalization (normalizedCusp normalizationMap)
open ProetaleBaseChange (directImage)
open ProetaleInverseImage (inverseImage adjunction constantInverseImageIso)
open ProetaleConstantRestriction (constant)
open ProetaleContinuousDirectImageMaps (functions diagonal)
open ProetaleDiscreteConstant (constantIso)
open ProetaleDiscreteSchemePullback (coefficient_pullback)

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable (K : Type) [Field K] (M : Type) [AddCommGroup M]

private abbrev A := AddCommGrpCat.{1}
private abbrev X := projectiveCusp K
private abbrev Y := normalizedCusp K
private abbrev f := normalizationMap K
private abbrev H := AddCommGrpCat.of (ULift.{1} M)

/-- The canonical coefficient arrow adjoint to the actual constant inverse-image identification. -/
def coefficientArrow :
    constant (X K) M ⟶ (directImage (f K) A).obj (constant (Y K) M) :=
  ((adjunction (f K)).homEquiv _ _) (((constantInverseImageIso (f K)).app (H M)).hom)

section Discrete

variable [mTop : TopologicalSpace M] [mDiscrete : DiscreteTopology M]
  [mGroup : IsTopologicalAddGroup M]

set_option maxHeartbeats 6800000 in
theorem coefficient_formula :
    coefficientArrow K M = (constantIso (X K) M).hom ≫ diagonal M (f K) ≫
      (directImage (f K) A).map (constantIso (Y K) M).inv := by
  let L := inverseImage (f K)
  let R := directImage (f K) A
  let ad := adjunction (f K)
  let LX := constant (X K) M
  let LY := constant (Y K) M
  let U := functions M (X K)
  let V := functions M (Y K)
  let e := constantIso (X K) M
  let e' := constantIso (Y K) M
  let a := ((constantInverseImageIso (f K)).app (H M)).hom
  let d := diagonal M (f K)
  let b := (ad.homEquiv U V).symm d
  have h : L.map e.hom ≫ b = a ≫ e'.hom := coefficient_pullback M (f K)
  apply (ad.homEquiv LX LY).symm.injective
  change (ad.homEquiv LX LY).symm ((ad.homEquiv LX LY) a) =
    (ad.homEquiv LX LY).symm (e.hom ≫ d ≫ R.map e'.inv)
  rw [← Category.assoc e.hom d (R.map e'.inv)]
  rw [Equiv.symm_apply_apply, ad.homEquiv_naturality_right_symm, ad.homEquiv_naturality_left_symm, h,
    Category.assoc, e'.hom_inv_id, Category.comp_id]

include mTop mDiscrete mGroup in
/-- The canonical constant-coefficient normalization morphism is an isomorphism. -/
theorem coefficient_isIso : IsIso (coefficientArrow K M) := by
  letI : IsFinite (f K) := CuspProperNormalizationHomeomorphism.finite K
  letI : UniversallyInjective (f K) := CuspProperNormalizationHomeomorphism.universallyInjective K
  letI : Surjective (f K) := CuspProperNormalizationHomeomorphism.surjective K
  letI : IsIso (diagonal M (f K)) := ProetaleUniversalHomeomorphismHOne.diagonal_isIso (f K) M
  rw [coefficient_formula K M]
  infer_instance

end Discrete

/-- The actual proper normalization defect sheaf is zero for every cyclic coefficient. -/
theorem finite_cokernel_isZero (d : ℕ) :
    IsZero (cokernel (coefficientArrow K (ZMod d))) := by
  letI : TopologicalSpace (ZMod d) := ⊥
  letI : DiscreteTopology (ZMod d) := ⟨rfl⟩
  letI := coefficient_isIso K (ZMod d)
  exact isZero_cokernel_of_epi _

end
end ManuscriptAudit.CuspProperNormalizationConstantDefect

open Lean Elab Command in
run_cmd do
  let n := ``ManuscriptAudit.CuspProperNormalizationConstantDefect.finite_cokernel_isZero
  let ax ← collectAxioms n
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  unless ax.all (fun a ↦ allowed.contains a) do
    throwError m!"{n} depends on unexpected axioms {ax}"
  logInfo m!"{n} uses {ax}"
