import Lean.Util.CollectAxioms
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.NormNum

/-! Paper 2, physical p. 37, Lemma 3.12.
A coprime pair covers the whole spectrum. The map from one of those
opens into the product open over the spectrum exists precisely when
the other element is a unit. -/

namespace ManuscriptAudit.Paper2PrincipalCrtArrows

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

variable {R : Type u} [CommRing R]

private abbrev S := Spec (CommRingCat.of R)
private abbrev D (a : R) : (S (R := R)).Opens := PrimeSpectrum.basicOpen a

private theorem open_eq_top_iff (b : R) : D b = ⊤ ↔ IsUnit b := by
  constructor
  · intro hD
    by_contra hb
    have hSpan : Ideal.span ({b} : Set R) ≠ ⊤ := by
      intro he
      apply hb
      apply isUnit_iff_dvd_one.mpr
      apply Ideal.mem_span_singleton.mp
      rw [he]
      trivial
    obtain ⟨I, hMax, hInc⟩ := Ideal.exists_le_maximal _ hSpan
    let x : PrimeSpectrum R := ⟨I, hMax.isPrime⟩
    have hx : x ∈ D b := by rw [hD]; trivial
    exact ((PrimeSpectrum.mem_basicOpen b x).mp hx)
      (hInc (Ideal.subset_span (Set.mem_singleton b)))
  · intro hb
    obtain ⟨c, hc⟩ := isUnit_iff_dvd_one.mp hb
    apply top_unique
    intro x _
    apply (PrimeSpectrum.mem_basicOpen b x).mpr
    intro h
    apply x.isPrime.ne_top
    apply (Ideal.eq_top_iff_one x.asIdeal).mpr
    rw [hc, mul_comm]
    exact x.asIdeal.mul_mem_left c h

/-- Coprime principal opens cover the actual spectrum. -/
theorem coprime_covers_spectrum {a b : R} (h : IsCoprime a b) : D a ⊔ D b = ⊤ := by
  obtain ⟨s, t, hst⟩ := h
  apply top_unique
  intro x _
  change x ∈ D a ∨ x ∈ D b
  by_cases ha : a ∈ x.asIdeal
  · right
    apply (PrimeSpectrum.mem_basicOpen b x).mpr
    intro hb
    apply x.isPrime.ne_top
    apply (Ideal.eq_top_iff_one x.asIdeal).mpr
    rw [← hst]
    exact x.asIdeal.add_mem (x.asIdeal.mul_mem_left s ha) (x.asIdeal.mul_mem_left t hb)
  · exact Or.inl ((PrimeSpectrum.mem_basicOpen a x).mpr ha)

private theorem le_product_iff {a b : R} (h : IsCoprime a b) :
    D a ≤ D (a * b) ↔ IsUnit b := by
  have hProd : D (a * b) = D a ⊓ D b := PrimeSpectrum.basicOpen_mul a b
  rw [hProd, le_inf_iff]
  constructor
  · rintro ⟨_, hab⟩
    apply (open_eq_top_iff b).mp
    apply top_unique
    rw [← coprime_covers_spectrum h]
    exact sup_le hab le_rfl
  · intro hb
    rw [(open_eq_top_iff b).mpr hb]
    exact ⟨le_rfl, le_top⟩

/-- The first printed arrow exists over the actual base if and only if the
second element is a unit. -/
theorem factors_over_product_iff {a b : R} (h : IsCoprime a b) :
    (∃ f : (D a).toScheme ⟶ (D (a * b)).toScheme,
      f ≫ (D (a * b)).ι = (D a).ι) ↔ IsUnit b := by
  rw [← le_product_iff h]
  constructor
  · rintro ⟨f, hf⟩
    have hRange : Set.range (D a).ι ⊆ Set.range (D (a * b)).ι := by
      rintro _ ⟨x, rfl⟩
      refine ⟨f x, ?_⟩
      have he := congrArg (fun g : (D a).toScheme ⟶ S (R := R) => g x) hf
      simpa only [Scheme.Hom.comp_apply] using he
    apply SetLike.coe_subset_coe.mp
    simpa only [Scheme.Opens.range_ι] using hRange
  · intro hOpen
    exact ⟨(S (R := R)).homOfLE hOpen, (S (R := R)).homOfLE_ι hOpen⟩

/-- The product open is the pullback of the two opens over the original spectrum. -/
def productOpenIsoPullback (a b : R) :
    (D (a * b)).toScheme ≅ pullback (D a).ι (D b).ι :=
  (S (R := R)).isoOfEq (PrimeSpectrum.basicOpen_mul a b) ≪≫
    (isPullback_opens_inf (D a) (D b)).isoPullback

/-- Nonzero principal opens of a domain meet at its generic point. -/
theorem nonzero_basic_opens_meet [IsDomain R] (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x : PrimeSpectrum R, x ∈ PrimeSpectrum.basicOpen a ∧ x ∈ PrimeSpectrum.basicOpen b := by
  let x : PrimeSpectrum R := ⟨⊥, Ideal.bot_prime⟩
  refine ⟨x, (PrimeSpectrum.mem_basicOpen a x).mpr ?_, (PrimeSpectrum.mem_basicOpen b x).mpr ?_⟩
  · change a ∉ (⊥ : Ideal R)
    simpa only [Ideal.mem_bot] using ha
  · change b ∉ (⊥ : Ideal R)
    simpa only [Ideal.mem_bot] using hb

/-- For the literal coprime integers 2 and 3 the proposed arrow into
the product open cannot be formed over Spec ℤ. -/
theorem printed_first_arrow_absent :
    ¬ ∃ f : (D (2 : ℤ)).toScheme ⟶ (D (6 : ℤ)).toScheme,
      f ≫ (D (6 : ℤ)).ι = (D (2 : ℤ)).ι := by
  have h : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have he : (2 : ℤ) * 3 = 6 := by norm_num
  rw [← he, factors_over_product_iff h]
  norm_num [isUnit_iff_dvd_one]

end

end ManuscriptAudit.Paper2PrincipalCrtArrows

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ManuscriptAudit.Paper2PrincipalCrtArrows.coprime_covers_spectrum,
      ``ManuscriptAudit.Paper2PrincipalCrtArrows.factors_over_product_iff,
      ``ManuscriptAudit.Paper2PrincipalCrtArrows.productOpenIsoPullback,
      ``ManuscriptAudit.Paper2PrincipalCrtArrows.nonzero_basic_opens_meet,
      ``ManuscriptAudit.Paper2PrincipalCrtArrows.printed_first_arrow_absent] do
    let dependencies ← collectAxioms name
    let unexpected := dependencies.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError m!"{name} depends on unexpected axioms {unexpected}"
    logInfo m!"{name} uses {dependencies}"
