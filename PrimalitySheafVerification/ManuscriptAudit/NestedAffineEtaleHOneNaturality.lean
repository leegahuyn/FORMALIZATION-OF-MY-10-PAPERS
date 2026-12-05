import Lean.Util.CollectAxioms
import PrimalitySheafVerification.ManuscriptAudit.AffineEtaleTerminalExt
import PrimalitySheafVerification.ManuscriptAudit.NestedAffineEtaleCokernelNaturality
import PrimalitySheafVerification.ManuscriptAudit.ConnectingExtNaturality

/-! The first cohomology restriction on two genuine affine opens is the
actual ambient small étale cohomology presheaf restriction. -/

namespace ManuscriptAudit.NestedAffineEtaleHOneNaturality

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open AffineEtaleTensorOverlap AffineEtaleOpenRestriction AffineEtaleOpenBaseChange
open AffineEtaleCechRestriction AffineEtaleDerivedRestriction AffineEtaleTerminalExt
open NestedAffineEtaleRestriction NestedAffineEtaleCokernelNaturality
open NestedOpenEtaleSectionNaturality OpenAffineEtaleHOneByRepresentatives
open PreservedCokernelComposition EtalePresheafHOneRepresentatives SheafH1Descent

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

attribute [local instance] GeometricSkyscraperCohomology.etaleSiteHasExt
  KummerCohomologySequence.affineSiteHasExt

variable (A S : Type) [CommRing A] [CommRing S] [Algebra A S]

private abbrev X (R : Type) [CommRing R] := Spec (CommRingCat.of R)
private abbrev i := Spec.map (CommRingCat.ofHom (algebraMap A S))
variable [IsOpenImmersion (i A S)]
variable {Y : Scheme.{0}} (j : X A ⟶ Y) [IsOpenImmersion j]

private abbrev C := Sheaf Y.smallEtaleTopology AddCommGrpCat.{0}
private abbrev L := restrictToAffine j
private abbrev R := affineRestriction (i A S)
private abbrev P := restrictToAffine (i A S ≫ j)
private abbrev e := nestedRestrictionIso (i A S) j
private abbrev terminal (B : Type) [CommRing B] :=
  KummerAffineCohomology.affineTerminal_isTerminal (CommRingCat.of B)

local instance : PreservesFiniteLimits (L A j) := (restrictToAffine_exact j).1
local instance : PreservesFiniteLimits (R A S) := (affineRestriction_exact (i A S)).1
local instance : PreservesFiniteLimits (P A S j) := (restrictToAffine_exact (i A S ≫ j)).1
local instance : PreservesFiniteColimits (L A j) := (restrictToAffine_exact j).2
local instance : PreservesFiniteColimits (R A S) := (affineRestriction_exact (i A S)).2
local instance : PreservesFiniteColimits (P A S j) := (restrictToAffine_exact (i A S ≫ j)).2
local instance : (L A j).Additive := (L A j).additive_of_preserves_binary_products
local instance : (R A S).Additive := (R A S).additive_of_preserves_binary_products
local instance : (P A S j).Additive := (P A S j).additive_of_preserves_binary_products

/-- Degree-one affine restriction with the exact comparison to the
ambient sheaf already restricted onto the overlap. -/
def affineNestedHOne (F : C (Y := Y)) :
    Sheaf.H ((L A j).obj F) 1 →+ Sheaf.H ((P A S j).obj F) 1 :=
  ((Ext.mk₀ (restrictionConstant A S)).precomp _ (zero_add 1)).comp
    (((Ext.mk₀ ((e A S j).app F).hom).postcomp _ (add_zero 1)).comp
      ((R A S).mapExtAddHom (constantInteger A) ((L A j).obj F) 1))

private abbrev seq {D : Type*} [Category* D] [Abelian D]
    {F I : D} (f : F ⟶ I) :=
  ShortComplex.mk f (cokernel.π f) (cokernel.condition f)

private theorem short_exact {D : Type*} [Category* D] [Abelian D]
    {F I : D} (f : F ⟶ I) [Mono f] : (seq f).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)
  mono_f := inferInstance
  epi_g := inferInstance

variable {F I : C (Y := Y)} (m : F ⟶ I) [Mono m]

private abbrev induced := inducedCokernelIso (L A j) (R A S) (P A S j) (e A S j) m
private abbrev cokernelComparison :=
  (PreservesCokernel.iso (R A S) ((L A j).map m)).hom ≫ (induced A S j m).hom

private def sequenceComparison :
    (seq ((L A j).map m)).map (R A S) ⟶ seq ((P A S j).map m) where
  τ₁ := ((e A S j).app F).hom
  τ₂ := ((e A S j).app I).hom
  τ₃ := cokernelComparison A S j m
  comm₁₂ := ((e A S j).hom.naturality m).symm
  comm₂₃ := by
    change ((e A S j).app I).hom ≫ cokernel.π ((P A S j).map m) =
      (R A S).map (cokernel.π ((L A j).map m)) ≫ cokernelComparison A S j m
    unfold cokernelComparison
    rw [← Category.assoc, PreservesCokernel.π_iso_hom]
    simp [induced, inducedCokernelIso, cokernel.mapIso]

private abbrev D (B : Type) [CommRing B] :=
  Sheaf (Scheme.AffineEtale.topology (X B)) AddCommGrpCat.{0}

private theorem connecting_formula (B : Type) [CommRing B] {F I : D B}
    (m : F ⟶ I) [Mono m] (x : (cokernel m).obj.obj (op (baseObject B))) :
    connectingSection m (terminal B) x =
      (Ext.mk₀ (sectionHom B (cokernel m) x)).comp (short_exact m).extClass (zero_add 1) :=
  congrArg (fun s : Ext (constantInteger B) (cokernel m) 0 =>
    s.comp (short_exact m).extClass (zero_add 1)) (mk₀_sectionHom B (cokernel m) x).symm

set_option maxHeartbeats 6500000 in
private theorem affineNestedHOne_connectingHom (s : constantInteger A ⟶ cokernel ((L A j).map m)) :
    affineNestedHOne A S j F ((Ext.mk₀ s).comp (short_exact ((L A j).map m)).extClass (zero_add 1)) =
      (Ext.mk₀ (restrictionConstant A S ≫ (R A S).map s ≫ cokernelComparison A S j m)).comp
        (short_exact ((P A S j).map m)).extClass (zero_add 1) :=
  ConnectingExtNaturality.map_connecting (C := D A) (D := D S) (R A S)
    (S := seq ((L A j).map m)) (T := seq ((P A S j).map m))
    (short_exact ((L A j).map m)) (short_exact ((P A S j).map m))
    (sequenceComparison A S j m) (restrictionConstant A S) s

set_option maxHeartbeats 6500000 in
/-- The affine derived map sends an actual connecting representative to
the connecting representative of the actual restricted section. -/
theorem affineNestedHOne_connecting
    (x : (cokernel ((L A j).map m)).obj.obj (op (baseObject A))) :
    affineNestedHOne A S j F (connectingSection ((L A j).map m) (terminal A) x) =
      connectingSection ((P A S j).map m) (terminal S)
        ((induced A S j m).hom.hom.app (op (baseObject S))
          (restrictedCokernelSection A S j m x)) := by
  let a := (L A j).map m
  let b := (P A S j).map m
  let g := cokernelComparison A S j m
  let s := sectionHom A (cokernel a) x
  let z : (cokernel b).obj.obj (op (baseObject S)) :=
    (induced A S j m).hom.hom.app (op (baseObject S)) (restrictedCokernelSection A S j m x)
  have hz := sectionHom_restrict A S g x
  change sectionHom S (cokernel b) z = restrictionConstant A S ≫ (R A S).map s ≫ g at hz
  calc
    _ = affineNestedHOne A S j F ((Ext.mk₀ s).comp (short_exact a).extClass (zero_add 1)) :=
      congrArg (affineNestedHOne A S j F) (connecting_formula A a x)
    _ = (Ext.mk₀ (restrictionConstant A S ≫ (R A S).map s ≫ g)).comp
        (short_exact b).extClass (zero_add 1) := affineNestedHOne_connectingHom A S j m s
    _ = (Ext.mk₀ (sectionHom S (cokernel b) z)).comp (short_exact b).extClass (zero_add 1) :=
      congrArg (fun t : constantInteger S ⟶ cokernel b =>
        (Ext.mk₀ t).comp (short_exact b).extClass (zero_add 1)) hz.symm
    _ = _ := (connecting_formula S b z).symm

variable [Injective I]

/-- Actual ambient degree-one restriction on the small étale site agrees
with derived restriction on the two literal affine bases. -/
theorem affineDegreeOneEquiv_nested (c : F.H' 1 (Scheme.Etale.mk j)) :
    affineNestedHOne A S j F (affineDegreeOneEquiv j m c) =
    affineDegreeOneEquiv (i A S ≫ j) m
      ((F.cohomologyPresheaf 1).map (nestedObjectArrow (i A S) j).op c) := by
  obtain ⟨x, rfl⟩ := connectingAt_surjective m (Scheme.Etale.mk j) c
  rw [connectingAt_natural, affineDegreeOneEquiv_connecting,
    affineDegreeOneEquiv_connecting, affineNestedHOne_connecting, affineCokernelSections_nested]

end

end ManuscriptAudit.NestedAffineEtaleHOneNaturality

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ManuscriptAudit.NestedAffineEtaleHOneNaturality.affineNestedHOne_connecting,
      ``ManuscriptAudit.NestedAffineEtaleHOneNaturality.affineDegreeOneEquiv_nested] do
    let ax ← collectAxioms name
    let bad := ax.filter fun n => !allowed.contains n
    unless bad.isEmpty do
      throwError m!"{name} depends on unexpected axioms {bad}"
    logInfo m!"{name} uses {ax}"
