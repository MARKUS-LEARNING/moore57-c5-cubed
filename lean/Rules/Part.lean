import Moore135.Graph
import Mathlib.Algebra.Order.Chebyshev
/-!
# The eigenvalue rule for parts of a degree 57 Moore graph

`x` is any real weight on the 3250 points. If `x` is zero outside a set `S`, then `x ⬝ A x` only uses the joins inside `S`,
so each statement below is a condition on the part `S` alone.
-/
namespace Moore57.Rules
open Moore57.Ab Finset Matrix
variable {W : Type*} [Fintype W] [DecidableEq W] {adj : W → W → Prop} [DecidableRel adj]

/-- the quadratic form of the graph -/
noncomputable def q (adj : W → W → Prop) [DecidableRel adj] (x : W → ℝ) : ℝ := x ⬝ᵥ (Adj ℝ adj *ᵥ x)

theorem adj_symm (h : IsMoore adj 57) : (Adj ℝ adj)ᵀ = Adj ℝ adj := by
  ext u v; simp only [transpose_apply, Adj, of_apply]
  by_cases a : adj u v
  · simp [a, h.symm _ _ a]
  · have : ¬ adj v u := fun b => a (h.symm _ _ b)
    simp [a, this]

theorem sq_norm (h : IsMoore adj 57) (x : W → ℝ) :
    (Adj ℝ adj *ᵥ x) ⬝ᵥ (Adj ℝ adj *ᵥ x) = 56 * (x ⬝ᵥ x) + (∑ i, x i) ^ 2 - q adj x := by
  have e : (Adj ℝ adj *ᵥ x) ⬝ᵥ (Adj ℝ adj *ᵥ x) = x ⬝ᵥ ((Adj ℝ adj * Adj ℝ adj) *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec x, ← mulVec_transpose, adj_symm h]
  have j : x ⬝ᵥ (J ℝ W *ᵥ x) = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, J, ← sum_mul, sq]
  rw [e, adj_sq h, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, j, q]
  norm_num

theorem sum_adj (h : IsMoore adj 57) (x : W → ℝ) : ∑ i, (Adj ℝ adj *ᵥ x) i = 57 * ∑ i, x i := by
  have d : ∀ j, ∑ i, Adj ℝ adj i j = 57 := fun j => by
    have := h.deg j
    calc ∑ i, Adj ℝ adj i j = ∑ i, Adj ℝ adj j i := sum_congr rfl fun i _ => congrFun (congrFun (adj_symm h) j) i
      _ = ((univ.filter (adj j)).card : ℝ) := by simp only [Adj, of_apply, sum_boole]
      _ = 57 := by rw [this]; norm_num
  simp only [mulVec, dotProduct]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun j _ => by rw [← sum_mul, d]

/-- the vector `A x + c x` : its squared length and its sum -/
theorem shift (h : IsMoore adj 57) (x : W → ℝ) (c : ℝ) :
    ∑ i, ((Adj ℝ adj *ᵥ x) i + c * x i) ^ 2 = (56 + c ^ 2) * (x ⬝ᵥ x) + (∑ i, x i) ^ 2 + (2 * c - 1) * q adj x := by
  have a := sq_norm h x
  have : ∑ i, ((Adj ℝ adj *ᵥ x) i + c * x i) ^ 2 =
      (Adj ℝ adj *ᵥ x) ⬝ᵥ (Adj ℝ adj *ᵥ x) + 2 * c * q adj x + c ^ 2 * (x ⬝ᵥ x) := by
    simp only [q, dotProduct, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [this, a]; ring

theorem cauchy (hc : Fintype.card W = 3250) (y : W → ℝ) : (∑ i, y i) ^ 2 ≤ 3250 * ∑ i, y i ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset W)) (f := y)
  rwa [card_univ, hc] at this

/-- **Upper rule.** `x·Ax ≤ 7|x|² + (sum x)²/65`. -/
theorem part_upper (h : IsMoore adj 57) (hc : Fintype.card W = 3250) (x : W → ℝ) :
    65 * q adj x ≤ 455 * (x ⬝ᵥ x) + (∑ i, x i) ^ 2 := by
  have a := shift h x (-7)
  have b := cauchy hc fun i => (Adj ℝ adj *ᵥ x) i + (-7) * x i
  simp only [sum_add_distrib, ← mul_sum, sum_adj h] at b
  rw [a] at b; nlinarith

/-- **Lower rule.** `x·Ax ≥ -8|x|² + (sum x)²/50`. -/
theorem part_lower (h : IsMoore adj 57) (hc : Fintype.card W = 3250) (x : W → ℝ) :
    (∑ i, x i) ^ 2 ≤ 50 * q adj x + 400 * (x ⬝ᵥ x) := by
  have a := shift h x 8
  have b := cauchy hc fun i => (Adj ℝ adj *ᵥ x) i + 8 * x i
  simp only [sum_add_distrib, ← mul_sum, sum_adj h] at b
  rw [a] at b; nlinarith

/-- **Tight case, -8.** If the weights sum to 0 and the lower rule is an equality, then `A x = -8 x` at every point of the graph. -/
theorem tight_lower (h : IsMoore adj 57) (x : W → ℝ) (h0 : ∑ i, x i = 0) (ht : q adj x = -8 * (x ⬝ᵥ x)) (i : W) :
    (Adj ℝ adj *ᵥ x) i = -8 * x i := by
  have a := shift h x 8
  rw [h0, ht] at a
  have z : ∑ i, ((Adj ℝ adj *ᵥ x) i + 8 * x i) ^ 2 = 0 := by rw [a]; ring
  have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 z i (mem_univ i)
  have := pow_eq_zero_iff (two_ne_zero) |>.1 this
  linarith

/-! ## Families of equal-sized parts -/
/-- weight 1 on `F`, 0 elsewhere -/
def ind (F : Finset W) : W → ℝ := fun u => if u ∈ F then 1 else 0
/-- joins from `F` to `K`, counted from `F` -/
noncomputable def e (adj : W → W → Prop) [DecidableRel adj] (F K : Finset W) : ℝ := ind F ⬝ᵥ (Adj ℝ adj *ᵥ ind K)

theorem ind_dot (F K : Finset W) : ind F ⬝ᵥ ind K = ((F ∩ K).card : ℝ) := by
  simp only [dotProduct, ind, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  simp

theorem e_count (F K : Finset W) : e adj F K = ∑ u ∈ F, ((K.filter (adj u)).card : ℝ) := by
  simp only [e, dotProduct, ind, mulVec, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, Adj, of_apply, mul_ite, mul_one, mul_zero]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_boole]

end Moore57.Rules
