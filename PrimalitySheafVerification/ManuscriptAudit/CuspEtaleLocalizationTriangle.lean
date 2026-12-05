import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import PrimalitySheafVerification.ManuscriptAudit.CuspOpenOriginSequence

/-! The derived localization triangle of the punctured cusp and its closed origin. -/

namespace ManuscriptAudit.CuspEtaleLocalizationTriangle

open AlgebraicGeometry CategoryTheory CategoryTheory.Pretriangulated
open SmallEtaleGeometricBaseChange

noncomputable section

universe u

variable (K : Type u) [Field K] [IsSepClosed K]

private abbrev Base := Spec (CommRingCat.of K)
private abbrev Cusp := Spec (CommRingCat.of (CuspPunctured.CuspSubalgebra K))
private abbrev Coefficients (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

local instance (X : Scheme.{u}) : HasDerivedCategory (Coefficients X) :=
  HasDerivedCategory.standard (Coefficients X)

/-- The structural morphism of the affine cusp over its coefficient field. -/
def affineCuspToBase : Cusp K ⟶ Base K :=
  Spec.map (CommRingCat.ofHom (algebraMap K (CuspPunctured.CuspSubalgebra K)))

theorem origin_section : cuspOrigin K ≫ affineCuspToBase K = 𝟙 (Base K) := by
  have h : CommRingCat.ofHom (algebraMap K (CuspPunctured.CuspSubalgebra K)) ≫
      CuspConductorSquare.origin K = 𝟙 (CommRingCat.of K) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change (Polynomial.constantCoeff : Polynomial K →+* K) (Polynomial.C a) = a
    simp
  rw [affineCuspToBase, cuspOrigin, ← Spec.map_comp, h, Spec.map_id]

/-- The actual extension-by-zero and origin sequence, embedded in the derived category. -/
def localizationTriangle {X : Scheme.{u}} (j : Cusp K ⟶ X) [IsOpenImmersion j]
    (π : X ⟶ Base K) (ho : (cuspOrigin K ≫ j) ≫ π = 𝟙 (Base K))
    (M : AddCommGrpCat.{u}) : Triangle (DerivedCategory (Coefficients X)) :=
  (cuspOpenOriginSequence_shortExact K j π ho M).singleTriangle

theorem localizationTriangle_distinguished {X : Scheme.{u}}
    (j : Cusp K ⟶ X) [IsOpenImmersion j]
    (π : X ⟶ Base K) (ho : (cuspOrigin K ≫ j) ≫ π = 𝟙 (Base K))
    (M : AddCommGrpCat.{u}) :
    localizationTriangle K j π ho M ∈ distTriang (DerivedCategory (Coefficients X)) :=
  (cuspOpenOriginSequence_shortExact K j π ho M).singleTriangle_distinguished

/-- The localization triangle on the actual affine cusp small étale site. -/
def affineLocalizationTriangle (M : AddCommGrpCat.{u}) :
    Triangle (DerivedCategory (Coefficients (Cusp K))) :=
  localizationTriangle K (𝟙 (Cusp K)) (affineCuspToBase K)
    (by simpa only [Category.comp_id] using origin_section K) M

theorem affineLocalizationTriangle_distinguished (M : AddCommGrpCat.{u}) :
    affineLocalizationTriangle K M ∈ distTriang (DerivedCategory (Coefficients (Cusp K))) :=
  localizationTriangle_distinguished K (𝟙 (Cusp K)) (affineCuspToBase K)
    (by simpa only [Category.comp_id] using origin_section K) M

end

end ManuscriptAudit.CuspEtaleLocalizationTriangle

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ManuscriptAudit.CuspEtaleLocalizationTriangle.origin_section,
      ``ManuscriptAudit.CuspEtaleLocalizationTriangle.localizationTriangle_distinguished,
      ``ManuscriptAudit.CuspEtaleLocalizationTriangle.affineLocalizationTriangle_distinguished] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"
