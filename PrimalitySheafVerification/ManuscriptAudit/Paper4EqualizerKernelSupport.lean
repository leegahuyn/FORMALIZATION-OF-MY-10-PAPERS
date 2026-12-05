import Lean.Util.CollectAxioms
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Spectrum.Prime.Module
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import PrimalitySheafVerification.ManuscriptAudit.Paper4ProgressionDetectionIndex

/-!
# Support of the equalizer kernel and of the common residue fiber

Paper 4, physical pp. 115 and 141, pairs its lcm kernel formula with a gcd
support formula. The latter describes the common residue closed subscheme,
whose defining ideal is the sum. The quotient by the actual kernel has the
lcm zero locus, and the nonzero kernel itself has full module support.
-/

namespace ManuscriptAudit.Paper4EqualizerKernelSupport

open Paper4ProgressionDetectionIndex

noncomputable section

/-- The actual simultaneous reduction homomorphism in the manuscript. -/
def simultaneousReduction (m n : ℕ) : ℤ →+* ZMod m × ZMod n :=
  (Int.castRingHom (ZMod m)).prod (Int.castRingHom (ZMod n))

theorem simultaneousReduction_ker_eq_span_lcm (m n : ℕ) :
    (RingHom.ker (simultaneousReduction m n)) = Ideal.span ({lcm (m : ℤ) (n : ℤ)} : Set ℤ) := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change ((x : ZMod m), (x : ZMod n)) = ((0 : ZMod m), (0 : ZMod n)) ↔ _
  simp only [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd, lcm_dvd_iff]

/-- The kernel ideal as a submodule of ℤ has every prime in its support
when the two moduli are nonzero. -/
theorem simultaneousReduction_kernel_module_support (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    Module.support ℤ ↥((RingHom.ker (simultaneousReduction m n))) = Set.univ := by
  let a : ℤ := lcm (m : ℤ) (n : ℤ)
  have ha : a ≠ 0 := lcm_ne_zero_iff.mpr ⟨Nat.cast_ne_zero.mpr hm, Nat.cast_ne_zero.mpr hn⟩
  have hMember : a ∈ (RingHom.ker (simultaneousReduction m n)) := by
    rw [simultaneousReduction_ker_eq_span_lcm]
    exact Ideal.mem_span_singleton.mpr (dvd_refl _)
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    apply Module.mem_support_iff'.mpr
    refine ⟨⟨a, hMember⟩, ?_⟩
    intro r hr hZero
    have hR : r ≠ 0 := fun h ↦ hr (h.symm ▸ x.asIdeal.zero_mem)
    have hProd := congrArg
      (fun z : ↥(RingHom.ker (simultaneousReduction m n)) => (z : ℤ)) hZero
    change r • a = (0 : ℤ) at hProd
    rw [smul_eq_mul] at hProd
    exact (mul_ne_zero hR ha) hProd

/-- The actual image of the spectrum of a quotient ring. -/
def quotientSpectrumImage (I : Ideal ℤ) : Set (PrimeSpectrum ℤ) :=
  Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I))

private theorem quotientSpectrumImage_eq_zeroLocus (I : Ideal ℤ) :
    quotientSpectrumImage I = PrimeSpectrum.zeroLocus (I : Set ℤ) := by
  unfold quotientSpectrumImage
  rw [PrimeSpectrum.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]

theorem simultaneousReduction_quotient_spectrum (m n : ℕ) :
    quotientSpectrumImage (RingHom.ker (simultaneousReduction m n)) =
      PrimeSpectrum.zeroLocus ({lcm (m : ℤ) (n : ℤ)} : Set ℤ) := by
  rw [quotientSpectrumImage_eq_zeroLocus, simultaneousReduction_ker_eq_span_lcm,
    PrimeSpectrum.zeroLocus_span]

/-- The common residue closed subscheme is cut out by the sum of the two
modulus ideals and therefore has the gcd zero locus. -/
theorem commonResidue_quotient_spectrum (m n : ℕ) :
    quotientSpectrumImage (Ideal.span ({(m : ℤ)} : Set ℤ) ⊔
      Ideal.span ({(n : ℤ)} : Set ℤ)) =
      PrimeSpectrum.zeroLocus ({gcd (m : ℤ) (n : ℤ)} : Set ℤ) := by
  rw [quotientSpectrumImage_eq_zeroLocus, ← Ideal.span_insert, ← span_gcd,
    PrimeSpectrum.zeroLocus_span]

/-- Prime two separates the quotient by the literal equalizer kernel from
the common residue fiber in the manuscript's M=6, N=9 example. It still
separates them after restriction to the actual principal open D(3). -/
theorem printed_six_nine_quotient_supports_differ_on_D_three :
    quotientSpectrumImage (RingHom.ker (simultaneousReduction 6 9)) ∩
        (PrimeSpectrum.basicOpen (3 : ℤ) : Set (PrimeSpectrum ℤ)) ≠
      quotientSpectrumImage (Ideal.span ({(6 : ℤ)} : Set ℤ) ⊔
        Ideal.span ({(9 : ℤ)} : Set ℤ)) ∩
        (PrimeSpectrum.basicOpen (3 : ℤ) : Set (PrimeSpectrum ℤ)) := by
  let x := primePoint (p := 2) (by decide)
  have hLeft : x ∈ quotientSpectrumImage (RingHom.ker (simultaneousReduction 6 9)) := by
    rw [simultaneousReduction_quotient_spectrum, PrimeSpectrum.mem_zeroLocus,
      Set.singleton_subset_iff]
    change lcm (6 : ℤ) 9 ∈ (primePoint (p := 2) (by decide)).asIdeal
    rw [primePoint_asIdeal, Ideal.mem_span_singleton]
    decide
  have hOpen : x ∈ PrimeSpectrum.basicOpen (3 : ℤ) := by
    rw [PrimeSpectrum.mem_basicOpen]
    change (3 : ℤ) ∉ (primePoint (p := 2) (by decide)).asIdeal
    rw [primePoint_asIdeal, Ideal.mem_span_singleton]
    decide
  have hRight : x ∉ quotientSpectrumImage (Ideal.span ({(6 : ℤ)} : Set ℤ) ⊔
      Ideal.span ({(9 : ℤ)} : Set ℤ)) := by
    rw [commonResidue_quotient_spectrum 6 9, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    change gcd (6 : ℤ) 9 ∉ (primePoint (p := 2) (by decide)).asIdeal
    rw [primePoint_asIdeal, Ideal.mem_span_singleton]
    decide
  intro hEq
  have hIn : x ∈ quotientSpectrumImage (RingHom.ker (simultaneousReduction 6 9)) ∩
      (PrimeSpectrum.basicOpen (3 : ℤ) : Set (PrimeSpectrum ℤ)) := ⟨hLeft, hOpen⟩
  rw [hEq] at hIn
  exact hRight hIn.1

end

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``simultaneousReduction_ker_eq_span_lcm, ``simultaneousReduction_kernel_module_support,
      ``simultaneousReduction_quotient_spectrum, ``commonResidue_quotient_spectrum,
      ``printed_six_nine_quotient_supports_differ_on_D_three] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter (fun axiomName ↦ !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"

end ManuscriptAudit.Paper4EqualizerKernelSupport
