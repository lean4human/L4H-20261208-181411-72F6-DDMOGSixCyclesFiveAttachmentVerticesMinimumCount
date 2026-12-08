import Mathlib

open scoped BigOperators

abbrev DDMOGFiveAttachmentSixCycles.Position (p : ℕ) := Fin p × Fin 6

/-- Internal weight is the predecessor label minus the successor label.
The base order added to both offsets cancels. -/
def DDMOGFiveAttachmentSixCycles.weight {p : ℕ}
    (offset : DDMOGFiveAttachmentSixCycles.Position p → ℤ)
    (x : DDMOGFiveAttachmentSixCycles.Position p) : ℤ :=
  offset (x.1, x.2 - 1) - offset (x.1, x.2 + 1)

/-- Each distinct positive magnitude is the label of one attachment vertex. -/
def DDMOGFiveAttachmentSixCycles.attachmentLabels {p : ℕ}
    (offset : DDMOGFiveAttachmentSixCycles.Position p → ℤ) : Finset ℤ :=
  (Finset.univ.image fun x => |DDMOGFiveAttachmentSixCycles.weight offset x|).erase 0

/-- Sum the actual ornament labels of vertices with internal weight a. -/
def DDMOGFiveAttachmentSixCycles.labelSum {p : ℕ} (n : ℕ)
    (offset : DDMOGFiveAttachmentSixCycles.Position p → ℤ) (a : ℤ) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x => DDMOGFiveAttachmentSixCycles.weight offset x = a),
    ((n : ℤ) + offset x)

/-- The unshifted weighted sum is feasible on some base of order n exactly
when there are five active magnitudes, all within the base label range,
and the signed label sums balance at each of them. -/
def DDMOGFiveAttachmentSixCycles.feasibleCounts : Set ℕ :=
  {p | ∃ (n : ℕ) (offset : DDMOGFiveAttachmentSixCycles.Position p → ℤ),
    Set.BijOn offset Set.univ
      (Set.Icc (1 : ℤ) (Fintype.card (DDMOGFiveAttachmentSixCycles.Position p) : ℤ)) ∧
    (DDMOGFiveAttachmentSixCycles.attachmentLabels offset).card = 5 ∧
    ∀ a ∈ DDMOGFiveAttachmentSixCycles.attachmentLabels offset,
      a ≤ (n : ℤ) ∧
        DDMOGFiveAttachmentSixCycles.labelSum n offset a =
          DDMOGFiveAttachmentSixCycles.labelSum n offset (-a)}

/-- Question 1.9 at L = 6 and s = 5, with both attainment and the lower bound. -/
def wishpool_target_prop : Prop :=
  IsLeast DDMOGFiveAttachmentSixCycles.feasibleCounts 4
