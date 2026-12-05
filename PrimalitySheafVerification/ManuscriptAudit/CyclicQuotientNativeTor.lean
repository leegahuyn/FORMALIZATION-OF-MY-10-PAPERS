import Lean.Util.CollectAxioms
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.RingTheory.Ideal.Quotient.Basic
import PrimalitySheafVerification.ManuscriptAudit.TwoTermProjectiveResolution

/-!
# Native Tor with the quotient by a regular integer scalar

The two-term resolution of R/(n) is valid whenever multiplication by the
integer scalar n is injective on R. Tensoring that actual resolution shows
that first Tor is the kernel of the same scalar on the first module.
-/

namespace ManuscriptAudit.CyclicQuotientNativeTor

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory

noncomputable section

variable (R : Type) [CommRing R]

private abbrev ringModule := ModuleCat.of R R

private abbrev scalarIdeal (n : ℤ) : Ideal R := Ideal.span ({(n : R)} : Set R)

/-- The actual scalar quotient, regarded as an R-module. -/
abbrev quotientModule (n : ℤ) : ModuleCat.{0} R :=
  ModuleCat.of R (R ⧸ scalarIdeal R n)

private def multiplication (n : ℤ) : ringModule R ⟶ ringModule R :=
  n • 𝟙 (ringModule R)

private def quotient (n : ℤ) : ringModule R ⟶ quotientModule R n :=
  ModuleCat.ofHom (Algebra.linearMap R (R ⧸ scalarIdeal R n))

private theorem multiplication_quotient (n : ℤ) :
    multiplication R n ≫ quotient R n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change Ideal.Quotient.mk (scalarIdeal R n) (n • x) = 0
  rw [zsmul_eq_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨x, rfl⟩)

private theorem presentation_exact (n : ℤ) :
    (ShortComplex.mk (multiplication R n) (quotient R n) (multiplication_quotient R n)).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  change Ideal.Quotient.mk (scalarIdeal R n) x = 0 at hx
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  refine ⟨a, ?_⟩
  change n • a = x
  rw [zsmul_eq_mul]
  exact ha.symm

private def resolution (n : ℤ) (hn : Function.Injective (fun x : R => (n : R) * x)) :
    ProjectiveResolution (quotientModule R n) := by
  letI : Mono (multiplication R n) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    intro a b h
    apply hn
    change n • a = n • b at h
    simpa only [zsmul_eq_mul] using h
  letI : Epi (quotient R n) := (ModuleCat.epi_iff_surjective _).mpr Ideal.Quotient.mk_surjective
  exact TwoTermProjectiveResolution.resolution (multiplication R n) (quotient R n)
    (multiplication_quotient R n) (presentation_exact R n)

private theorem resolution_d_one (n : ℤ) (hn : Function.Injective (fun x : R => (n : R) * x)) :
    (resolution R n hn).complex.d 1 0 = multiplication R n :=
  TwoTermProjectiveResolution.d_one_zero _

private theorem resolution_d_two (n : ℤ) (hn : Function.Injective (fun x : R => (n : R) * x)) :
    (resolution R n hn).complex.d 2 1 = 0 :=
  TwoTermProjectiveResolution.d_two_one _

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

private abbrev tensor (A : ModuleCat.{0} R) := (tensoringLeft (ModuleCat.{0} R)).obj A

private abbrev imageComplex (A : ModuleCat.{0} R) (n : ℤ)
    (hn : Function.Injective (fun x : R => (n : R) * x)) :=
  ((tensor R A).mapHomologicalComplex (ComplexShape.down ℕ)).obj (resolution R n hn).complex

set_option maxHeartbeats 3500000 in
/-- Degree-one native Tor agrees with the kernel in the actual input module. -/
def torOneEquivKernel (A : ModuleCat.{0} R) (n : ℤ)
    (hn : Function.Injective (fun x : R => (n : R) * x)) :
    ((Tor (ModuleCat.{0} R) 1).obj A).obj (quotientModule R n) ≅
      ModuleCat.of R (LinearMap.ker (n • (LinearMap.id : A →ₗ[R] A))) := by
  let T := tensor R A
  let K := imageComplex R A n hn
  let S := K.sc' 2 1 0
  have hf : S.f = 0 := by
    change T.map ((resolution R n hn).complex.d 2 1) = 0
    rw [resolution_d_two, T.map_zero]
  have hg : S.g = n • 𝟙 S.X₂ := by
    let I := ringModule R
    change T.map ((resolution R n hn).complex.d 1 0) = n • 𝟙 (T.obj I)
    rw [resolution_d_one, multiplication, T.map_zsmul]
    exact congrArg (fun a : T.obj I ⟶ T.obj I ↦ n • a) (T.map_id I)
  let eCat : S.X₂ ≅ A := ρ_ A
  let e : S.X₂ ≃ₗ[R] A := eCat.toLinearEquiv
  let D : A →ₗ[R] A := n • LinearMap.id
  let d : A ⟶ A := ModuleCat.ofHom D
  have hd : d = n • 𝟙 A := by
    apply ModuleCat.hom_ext
    simp only [d, ModuleCat.hom_ofHom, ModuleCat.hom_zsmul, ModuleCat.hom_id, D]
  have hComm : S.g ≫ eCat.hom = eCat.hom ≫ d := by
    rw [hg, hd, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      Category.id_comp, Category.comp_id]
  have hAct (x : S.X₂) : e (S.g x) = D (e x) := by
    exact congrArg (fun h : S.X₂ ⟶ A ↦ h x) hComm
  have hKer : (LinearMap.ker S.g.hom).map e.toLinearMap = LinearMap.ker D := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change D (e x) = 0
      rw [← hAct, show S.g x = 0 from hx, map_zero]
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change S.g (e.symm y) = 0
      apply e.injective
      rw [hAct, e.apply_symm_apply, map_zero]
      exact hy
  let iKer := e.ofSubmodules (LinearMap.ker S.g.hom) (LinearMap.ker D) hKer
  let iCycles := S.moduleCatCyclesIso
  let iKernel := iKer.toModuleIso
  let iDerived : (T.leftDerived 1).obj (quotientModule R n) ≅ K.homology 1 :=
    (resolution R n hn).isoLeftDerivedObj T 1
  let iShort : K.homology 1 ≅ S.homology :=
    K.homologyIsoSc' 2 1 0 (by simp) (by simp)
  letI : IsIso S.homologyπ := S.isIso_homologyπ hf
  change (T.leftDerived 1).obj (quotientModule R n) ≅ ModuleCat.of R (LinearMap.ker D)
  let targetWith (m : Module R ↥D.ker) : ModuleCat.{0} R := @ModuleCat.of R _ ↥D.ker D.ker.addCommGroup m
  have hTarget : targetWith D.ker.module = ModuleCat.of R (LinearMap.ker D) :=
    congrArg targetWith (Subsingleton.elim _ _)
  exact iDerived ≪≫ iShort ≪≫ (asIso S.homologyπ).symm ≪≫ iCycles ≪≫ iKernel ≪≫ eqToIso hTarget


/-- The same native projective resolution gives all higher vanishing. -/
theorem higher_quotient_isZero (A : ModuleCat.{0} R) (n : ℤ) (k : ℕ)
    (hn : Function.Injective (fun x : R => (n : R) * x)) :
    IsZero (((Tor (ModuleCat.{0} R) (k + 2)).obj A).obj (quotientModule R n)) := by
  let F := tensor R A
  let P := resolution R n hn
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj F (k + 2))
  erw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact ShortComplex.exact_of_isZero_X₂ _
    (F.map_isZero (TwoTermProjectiveResolution.isZero_X_succ_succ (multiplication R n) k))

end
end ManuscriptAudit.CyclicQuotientNativeTor

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ManuscriptAudit.CyclicQuotientNativeTor.torOneEquivKernel,
      ``ManuscriptAudit.CyclicQuotientNativeTor.higher_quotient_isZero] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter (fun axiomName ↦ !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"
