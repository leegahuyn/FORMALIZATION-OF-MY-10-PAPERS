import Lean.Util.CollectAxioms
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The additive cut-and-paste group of actual reduced separated finite-type
schemes over the base field. A localization defect is represented by its
actual reduced closed complement in this group. -/

namespace ManuscriptAudit.VarietyScissorGroup

open AlgebraicGeometry CategoryTheory

noncomputable section

variable (K : Type) [Field K]

abbrev base := Spec (CommRingCat.of K)

/-- The objects are genuine reduced separated schemes of finite type over K. -/
def Variety :=
  {X : Over (base K) // LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom ∧
    IsSeparated X.hom ∧ AlgebraicGeometry.IsReduced X.left}

private abbrev F := FreeAbelianGroup (Variety K)

private def generators : Set (F K) :=
  {w | (∃ X Y : Variety K, Nonempty (X.val ≅ Y.val) ∧
      w = FreeAbelianGroup.of X - FreeAbelianGroup.of Y) ∨
    (∃ (X Y Z : Variety K) (i : Y.val ⟶ X.val) (j : Z.val ⟶ X.val),
      IsClosedImmersion i.left ∧ IsOpenImmersion j.left ∧
      Set.range j.left = (Set.range i.left)ᶜ ∧
      w = FreeAbelianGroup.of X - (FreeAbelianGroup.of Y + FreeAbelianGroup.of Z))}

private def relations : AddSubgroup (F K) := AddSubgroup.closure (generators K)

abbrev Group := F K ⧸ relations K

def classOf (X : Variety K) : Group K :=
  QuotientAddGroup.mk' (relations K) (FreeAbelianGroup.of X)

private theorem generator_vanishes {w : F K} (hw : w ∈ generators K) :
    QuotientAddGroup.mk' (relations K) w = 0 := by
  change (w : Group K) = 0
  exact (QuotientAddGroup.eq_zero_iff w).mpr (AddSubgroup.subset_closure hw)

theorem class_eq_of_iso {X Y : Variety K} (e : X.val ≅ Y.val) :
    classOf K X = classOf K Y := by
  have h := generator_vanishes K (w := FreeAbelianGroup.of X - FreeAbelianGroup.of Y)
    (Or.inl ⟨X, Y, ⟨e⟩, rfl⟩)
  rw [map_sub] at h
  exact sub_eq_zero.mp h

/-- The class of the actual complement gives the relative defect. -/
theorem class_eq_closed_add_open {X Y Z : Variety K}
    (i : Y.val ⟶ X.val) (j : Z.val ⟶ X.val)
    (hi : IsClosedImmersion i.left) (hj : IsOpenImmersion j.left)
    (h : Set.range j.left = (Set.range i.left)ᶜ) :
    classOf K X = classOf K Y + classOf K Z := by
  have hz := generator_vanishes K
    (w := FreeAbelianGroup.of X - (FreeAbelianGroup.of Y + FreeAbelianGroup.of Z))
    (Or.inr ⟨X, Y, Z, i, j, hi, hj, h, rfl⟩)
  rw [map_sub, map_add] at hz
  exact sub_eq_zero.mp hz

theorem class_sub_open_eq_closed {X Y Z : Variety K}
    (i : Y.val ⟶ X.val) (j : Z.val ⟶ X.val)
    (hi : IsClosedImmersion i.left) (hj : IsOpenImmersion j.left)
    (h : Set.range j.left = (Set.range i.left)ᶜ) :
    classOf K X - classOf K Z = classOf K Y := by
  rw [class_eq_closed_add_open K i j hi hj h, add_sub_cancel_right]

end
end ManuscriptAudit.VarietyScissorGroup

open Lean Elab Command in
run_cmd do
  for name in [``ManuscriptAudit.VarietyScissorGroup.class_eq_of_iso,
      ``ManuscriptAudit.VarietyScissorGroup.class_eq_closed_add_open,
      ``ManuscriptAudit.VarietyScissorGroup.class_sub_open_eq_closed] do
    let ax ← collectAxioms name
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    unless ax.all (fun a ↦ allowed.contains a) do
      throwError m!"{name} depends on unexpected axioms {ax}"
    logInfo m!"{name} uses {ax}"
