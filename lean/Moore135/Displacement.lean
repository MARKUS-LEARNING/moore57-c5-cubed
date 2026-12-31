import Moore135.Graph

/-! A fixed-set correction to the displacement bound. -/
namespace Moore57.Ab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- The only possible neighbours in the displacement set are the predecessor
and successor. Any other edge and its translate give a square. -/
private theorem sparse (h : IsMoore adj 57) (g : Equiv.Perm V)
    (pres : ∀ a b, adj a b → adj (g a) (g b))
    (M : Finset V) (moves : ∀ a ∈ M, adj a (g a)) (v : V) (hv : v ∈ M) :
    dg adj M v ≤ 2 := by
  have sub : M.filter (adj v) ⊆ {g v, g.symm v} := by
    intro w hw
    obtain ⟨mw, e⟩ := mem_filter.mp hw
    simp only [mem_insert, mem_singleton]
    by_cases eq : v = g w
    · exact .inr (by rw [eq, g.symm_apply_apply])
    exact .inl (no4 h eq e (h.symm _ _ (moves w mw)) (moves v hv)
      (h.symm _ _ (pres _ _ e)))
  exact (card_le_card sub).trans (by
    by_cases eq : g v = g.symm v <;> simp [eq])

/-- First and second moments of the neighbour counts. -/
private theorem moments (h : IsMoore adj 57) (M : Finset V) :
    let d := fun v => (dg adj M v : ℤ)
    (∑ v, d v) = 57 * M.card ∧
    (∑ v, d v ^ 2) + (∑ v ∈ M, d v) = 56 * M.card + (M.card : ℤ)^2 := by
  let A := Adj ℤ adj
  let d := fun v => (dg adj M v : ℤ)
  have row (v : V) : d v = ∑ w ∈ M, A v w := by
    simp [d, dg, A, Adj, card_filter, -sum_boole]
  have sym (v w : V) : A v w = A w v := by
    simp [A, Adj, show adj v w ↔ adj w v from ⟨h.symm _ _, h.symm _ _⟩]
  have deg (w : V) : ∑ v, A v w = 57 := by
    simp_rw [fun v => sym v w]
    have e := congrArg (fun n : ℕ => (n : ℤ)) (h.deg w)
    simpa [A, Adj, card_filter, -sum_boole] using e
  change (∑ v, d v) = _ ∧ (∑ v, d v ^ 2) + (∑ v ∈ M, d v) = _
  constructor
  · simp_rw [row]
    erw [sum_comm]
    simp [deg, mul_comm]
  have second : (∑ v, d v ^ 2) = ∑ u ∈ M, ∑ w ∈ M, (A * A) u w := by
    calc
      _ = ∑ v, ∑ u ∈ M, ∑ w ∈ M, A u v * A v w := by
        refine sum_congr rfl fun v _ => ?_
        simp_rw [← mul_sum, ← sum_mul, fun u => sym u v]
        rw [row, sq]
      _ = _ := by
        erw [sum_comm]
        exact sum_congr rfl fun u _ => by erw [sum_comm]; simp [Matrix.mul_apply]
  rw [second, show A * A = _ from adj_sq (R := ℤ) h]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, J, Matrix.of_apply, sum_sub_distrib, sum_add_distrib]
  have diag (u : V) (hu : u ∈ M) :
      (∑ w ∈ M, (57 - 1 : ℤ) * (if u = w then 1 else 0)) = 56 := by
    simp [mul_ite, hu]
  simp only [Nat.cast_ofNat, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_congr rfl diag]
  simp_rw [row]
  simp [A]
  ring

/-- Ten fixed vertices force displacement at most 493. This needs no hypothesis
on the order of the automorphism or on the abstract symmetry group. -/
private theorem displacement_le_493 (h : IsMoore adj 57) (size : Fintype.card V = 3250)
    (g : Equiv.Perm V) (pres : ∀ a b, adj a b → adj (g a) (g b))
    (fixed : 10 ≤ (univ.filter fun v => g v = v).card) :
    (univ.filter fun v => adj v (g v)).card ≤ 493 := by
  by_contra! count
  let M := univ.filter fun v => adj v (g v)
  let d := fun v => (dg adj M v : ℤ)
  let n : ℤ := M.card
  have big : 494 ≤ n := by unfold n M; omega
  have moves (a : V) (ha : a ∈ M) : adj a (g a) := (mem_filter.mp ha).2
  have localBound (v : V) :
      (if v ∈ M then (100-n)^2 + 5000 - 2500*d v else 0) +
        (if g v = v then n^2 else 0) ≤ 2500 * d v ^ 2 - (100*n) * d v + n^2 := by
    by_cases fix : g v = v
    · have empty : M.filter (adj v) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro a ha
        obtain ⟨ma, e⟩ := mem_filter.mp ha
        have eg := pres _ _ e
        rw [fix] at eg
        exact h.tri _ _ _ e eg (moves a ma)
      have dv : d v = 0 := by simp [d, dg, empty]
      have out : v ∉ M := by simp [M, fix, h.irr]
      simp [dv, out, fix]
    · by_cases hv : v ∈ M
      · have le : d v ≤ 2 := by unfold d; exact_mod_cast sparse h g pres M moves v hv
        simp only [hv, fix, ite_true, ite_false, add_zero]
        nlinarith [sq_nonneg (d v - 2), mul_nonneg (sub_nonneg.mpr big) (sub_nonneg.mpr le)]
      · simp only [hv, fix, ite_false, add_zero]
        nlinarith [sq_nonneg (50*d v - n)]
  have bound := sum_le_sum (s := univ) (fun v _ => localBound v)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter,
    univ_inter, sum_const, nsmul_eq_mul, card_univ, size] at bound
  obtain ⟨first, second⟩ := moments h M
  change (∑ v, d v) = 57 * n at first
  change (∑ v, d v ^ 2) + (∑ v ∈ M, d v) = 56 * n + n^2 at second
  have fixed' : (10 : ℤ) ≤ (univ.filter fun v => g v = v).card := by exact_mod_cast fixed
  have correction := mul_le_mul_of_nonneg_right fixed' (sq_nonneg n)
  rw [first] at bound
  change n * _ + n * _ - _ + _ ≤ _ at bound
  norm_num only [Nat.cast_ofNat] at bound
  have result : n * (n^2 - 240*n - 125000) ≤ 0 := by
    nlinarith only [bound, second, correction]
  have pos : 0 < n^2 - 240*n - 125000 := by nlinarith
  exact (not_lt_of_ge result) (mul_pos (by omega) pos)

/-- Using the integer gap between nine and ten improves the bound to 490. This needs no hypothesis
on the order of the automorphism or on the abstract symmetry group. -/
theorem displacement_le_490 (h : IsMoore adj 57) (size : Fintype.card V = 3250)
    (g : Equiv.Perm V) (pres : ∀ a b, adj a b → adj (g a) (g b))
    (fixed : 10 ≤ (univ.filter fun v => g v = v).card) :
    (univ.filter fun v => adj v (g v)).card ≤ 490 := by
  have upper := displacement_le_493 h size g pres fixed
  by_contra! count
  let M := univ.filter fun v => adj v (g v)
  let d := fun v => (dg adj M v : ℤ)
  have moves (a : V) (ha : a ∈ M) : adj a (g a) := (mem_filter.mp ha).2
  have localBound (v : V) :
      (if v ∈ M then 58 - d v else 0) + (if g v = v then 90 else 0) ≤
        d v ^ 2 - 19 * d v + 90 := by
    by_cases fix : g v = v
    · have empty : M.filter (adj v) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro a ha
        obtain ⟨ma, e⟩ := mem_filter.mp ha
        have eg := pres _ _ e
        rw [fix] at eg
        exact h.tri _ _ _ e eg (moves a ma)
      have dv : d v = 0 := by simp [d, dg, empty]
      have out : v ∉ M := by simp [M, fix, h.irr]
      simp [dv, out, fix]
    · by_cases hv : v ∈ M
      · have le : d v ≤ 2 := by unfold d; exact_mod_cast sparse h g pres M moves v hv
        simp only [hv, fix, ite_true, ite_false, add_zero]
        nlinarith [sq_nonneg (d v - 2)]
      · simp only [hv, fix, ite_false, add_zero]
        rcases (show d v ≤ 9 ∨ 10 ≤ d v by omega) with lo | hi
        · nlinarith [mul_nonneg (show 0 ≤ 9 - d v by omega) (show 0 ≤ 10 - d v by omega)]
        · nlinarith [mul_nonneg (show 0 ≤ d v - 9 by omega) (show 0 ≤ d v - 10 by omega)]
  have bound := sum_le_sum (s := univ) (fun v _ => localBound v)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter,
    univ_inter, sum_const, nsmul_eq_mul, card_univ, size] at bound
  have cardM : M.card = 491 ∨ M.card = 492 ∨ M.card = 493 := by unfold M; omega
  obtain ⟨first, second⟩ := moments h M
  change (∑ v, d v) = _ at first
  change (∑ v, d v ^ 2) + (∑ v ∈ M, d v) = _ at second
  rcases cardM with e|e|e <;> rw [e] at first second bound <;>
    norm_num at first second bound <;> omega

end Moore57.Ab
