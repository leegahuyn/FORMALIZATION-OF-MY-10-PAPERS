import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import PrimalitySheafVerification.ManuscriptAudit.CuspEtaleLocalizationTriangle
import PrimalitySheafVerification.ManuscriptAudit.CuspProperCompactification
import PrimalitySheafVerification.ManuscriptAudit.NestedOpenRationalOriginQuotient

/-! The localization triangle of the complement of the rational singular
origin on the actual proper cusp, on its small étale site. -/

namespace ManuscriptAudit.CuspProperEtaleLocalization

open AlgebraicGeometry CategoryTheory CategoryTheory.Pretriangulated
open CuspEtaleLocalizationTriangle (origin_section)
open CuspProperCompactification (projectiveCusp affineOpen projectiveCuspToBase affineOpen_toBase)
open OpenEtaleExtension (nestedOpenRationalOriginSequence nestedOpenRationalOriginSequence_shortExact)
open SmallEtaleGeometricBaseChange (cuspOrigin)

noncomputable section

universe u

variable (K : Type u) [Field K] [IsSepClosed K]

private abbrev X := projectiveCusp K
private abbrev Coefficients := Sheaf (X K).smallEtaleTopology AddCommGrpCat.{u}

/-- The actual closed rational point on the projective model. -/
abbrev origin : Spec (CommRingCat.of K) ⟶ X K := cuspOrigin K ≫ affineOpen K

theorem origin_closed : IsClosedImmersion (origin K) := by
  apply isClosedImmersion_of_comp_eq_id (projectiveCuspToBase K)
  rw [origin, Category.assoc, affineOpen_toBase]
  exact origin_section K

/-- The open obtained by removing just the rational origin from the proper cusp. -/
def complement : (X K).Opens :=
  letI : IsClosedImmersion (origin K) := origin_closed K
  ⟨(Set.range (origin K))ᶜ, (origin K).isClosedEmbedding.isClosed_range.isOpen_compl⟩

private theorem complement_range :
    Set.range (complement K).ι = (Set.range (origin K))ᶜ := by
  change ((complement K).ι.opensRange : Set (X K)) = (Set.range (origin K))ᶜ
  rw [Scheme.Opens.opensRange_ι]
  rfl

private theorem origin_id_closed : IsClosedImmersion (origin K ≫ 𝟙 (X K)) := by
  simpa only [Category.comp_id] using origin_closed K

/-- The native étale exact sequence with the actual extension by zero and origin terms. -/
def sequence (M : AddCommGrpCat.{u}) : ShortComplex (Coefficients K) :=
  letI := origin_id_closed K
  nestedOpenRationalOriginSequence (complement K).ι (𝟙 (X K)) M (origin K)
    (complement_range K)

theorem sequence_shortExact (M : AddCommGrpCat.{u}) : (sequence K M).ShortExact :=
  letI := origin_id_closed K
  nestedOpenRationalOriginSequence_shortExact (complement K).ι (𝟙 (X K)) M (origin K)
    (complement_range K)

local instance : HasDerivedCategory (Coefficients K) := HasDerivedCategory.standard (Coefficients K)

def triangle (M : AddCommGrpCat.{u}) : Triangle (DerivedCategory (Coefficients K)) :=
  (sequence_shortExact K M).singleTriangle

theorem triangle_distinguished (M : AddCommGrpCat.{u}) :
    triangle K M ∈ distTriang (DerivedCategory (Coefficients K)) :=
  (sequence_shortExact K M).singleTriangle_distinguished

end

end ManuscriptAudit.CuspProperEtaleLocalization

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ManuscriptAudit.CuspProperEtaleLocalization.origin_closed,
      ``ManuscriptAudit.CuspProperEtaleLocalization.sequence_shortExact,
      ``ManuscriptAudit.CuspProperEtaleLocalization.triangle_distinguished] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"
