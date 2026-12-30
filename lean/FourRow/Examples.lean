import FourRow.Sound3
/-! Sanity check: three such rows do exist, so the four-row lemma is not true for a trivial reason. -/
namespace FourRow
def ex3 (c : Fin 20) : Bool × ZMod 5 := (decide (5 ≤ dig (rep REPS 0) c), (dig (rep REPS 0) c : ZMod 5))
theorem three_rows_exist : Good row1 row2 ∧ Good row1 ex3 ∧ Good row2 ex3 := by
  unfold Good; decide +kernel
end FourRow
