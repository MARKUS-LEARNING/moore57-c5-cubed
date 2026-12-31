import Std

/-! Counting consequences for the N = 108 branch of m27.py.
The inputs are the four line counts, sorted after division by five.
At least one count is zero or four because the order-three line has this property. -/
namespace Moore57.OrbitDegree

theorem profiles108 (a b c d : Nat) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (cap : d ≤ 4) (special : a = 0 ∨ d = 4) (total : a+b+c+d = 10) :
    d = 4 ∧ ((a,b,c) = (0,2,4) ∨ (a,b,c) = (0,3,3) ∨
             (a,b,c) = (1,1,4) ∨ (a,b,c) = (1,2,3) ∨ (a,b,c) = (2,2,2)) := by
  simp only [Prod.mk.injEq]
  omega

/-- If each of 20 orbits supplies at most one pair on a line and its
total is 20, then every orbit supplies exactly one pair on that line. -/
theorem saturated {xs : List Nat} (cap : ∀ x ∈ xs, x ≤ 1) (full : xs.sum = xs.length) :
    ∀ x ∈ xs, x = 1 := by
  have bound (ys : List Nat) (h : ∀ y ∈ ys, y ≤ 1) : ys.sum ≤ ys.length := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.sum_cons, List.length_cons]
      have := h y List.mem_cons_self
      have := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      omega
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := cap x List.mem_cons_self
    have tail : ∀ y ∈ xs, y ≤ 1 := fun y hy => cap y (List.mem_cons_of_mem _ hy)
    have := bound xs tail
    simp only [List.sum_cons, List.length_cons] at full
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · exact ih tail (by omega) a h

/-- Counts of degree two, four and six among the twenty noncentral slots.
A second saturated line prevents any degree-two slot. -/
theorem degrees108 (two four six : Nat) (slots : two+four+six = 20)
    (total : two+2*four+3*six = 50) :
    two ≤ 5 ∧ four + 2*two = 10 ∧ six = 10+two ∧
    (two = 0 → four = 10 ∧ six = 10) := by omega

end Moore57.OrbitDegree
