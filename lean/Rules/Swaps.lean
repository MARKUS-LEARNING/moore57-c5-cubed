import Rules.Main

/-!
# Two 343-intersections with a common centre

Tyler B. Hughes, *Automorphisms and cocliques in degree-57 Moore graphs*,
edition 8, https://mathdiscoveries.org/results/moore-graph-57 .
His SubgraphRigidity.lean gives the plane and equitable quotient for one pair.
We rederive the rows we need using Rules.Part, then compare two pairs.
-/
namespace Moore57.Rules
open Moore57.Ab Finset Matrix
variable {W : Type*} [Fintype W] [DecidableEq W] {adj : W → W → Prop} [DecidableRel adj]

private theorem eight_out (h : IsMoore adj 57) (hw : Fintype.card W = 3250)
    {C : Finset W} (sz : C.card = 400) (free : ∀ x ∈ C, ∀ y ∈ C, ¬ adj x y)
    (u : W) (hu : u ∉ C) : (C.filter (adj u)).card = 8 := by
  have zero : q adj (ind C) = 0 := by
    change e adj C C = 0
    rw [e_count]
    refine sum_eq_zero fun x hx => ?_
    have a : C.filter (adj x) = ∅ := filter_eq_empty_iff.mpr (free x hx)
    simp [a]
  let f := fun x => (Adj ℝ adj *ᵥ ind C) x + 8 * ind C x
  have s : ∑ x, f x = 26000 := by
    simp only [f, sum_add_distrib, sum_adj h, ← mul_sum, sum_ind, sz]
    norm_num
  have t := shift h (ind C) 8
  rw [ind_dot, inter_self, sum_ind, sz, zero] at t
  change ∑ x, f x ^ 2 = _ at t
  have z : ∑ x, (f x - 8)^2 = 0 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const,
      card_univ, hw, nsmul_eq_mul, s, t]
    norm_num
  have a := (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _).mp z u (mem_univ u)
  simp [f, mulVec_ind, ind, hu, sub_eq_zero] at a
  exact_mod_cast a

/-- The rows needed from Hughes's 343-intersection quotient. -/
private theorem rows (h : IsMoore adj 57) (hw : Fintype.card W = 3250)
    {C B : Finset W} (sc : C.card = 400) (sb : B.card = 400)
    (fc : ∀ x ∈ C, ∀ y ∈ C, ¬ adj x y) (fb : ∀ x ∈ B, ∀ y ∈ B, ¬ adj x y)
    (hit : (C ∩ B).card = 343) :
    (∀ x ∈ C \ B, ((B \ C).filter (adj x)).card = 8) ∧
    (∀ y ∉ C, ((C \ B).filter (adj y)).card = if y ∈ B then 8 else 1) := by
  have left (x : W) (hx : x ∈ C \ B) : ((B \ C).filter (adj x)).card = 8 := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    rw [← eight_out h hw sb fb x b]
    congr 1
    ext y
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun z => ⟨z.1.1,z.2⟩, fun z => ⟨⟨z.1, fun k => fc x a y k z.2⟩,z.2⟩⟩
  have right (y : W) (hy : y ∈ B \ C) : ((C \ B).filter (adj y)).card = 8 := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    rw [← eight_out h hw sc fc y b]
    congr 1
    ext x
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun z => ⟨z.1.1,z.2⟩, fun z => ⟨⟨z.1, fun k => fb y a x k z.2⟩,z.2⟩⟩
  refine ⟨left, ?_⟩
  let P := C \ B
  let Y := B \ C
  have sp : P.card = 57 := by unfold P; rw [card_sdiff, inter_comm, hit, sc]
  have sy : Y.card = 57 := by unfold Y; rw [card_sdiff, hit, sb]
  let z := ind P
  let w := ind Y
  let a := Adj ℝ adj *ᵥ z
  have az : q adj z = 0 := by
    change e adj P P = 0
    rw [e_count]
    refine sum_eq_zero fun x hx => ?_
    have k : P.filter (adj x) = ∅ := filter_eq_empty_iff.mpr fun y hy =>
      fc x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
    simp [k]
  have aw : w ⬝ᵥ a = 456 := by
    change e adj Y P = 456
    rw [e_count, sum_congr rfl (show ∀ y ∈ Y, ((P.filter (adj y)).card : ℝ) = 8 from
      fun y hy => by exact_mod_cast right y hy), sum_const, sy]
    norm_num
  have aa : a ⬝ᵥ a = 6441 := by
    unfold a
    rw [sq_norm h, az]
    norm_num [z, ind_dot, sum_ind, sp]
  let b := (fun _ : W => (1 : ℝ)) - ind C + (7 : ℝ) • w
  have ab : a ⬝ᵥ b = 6441 := by
    have ca : ind C ⬝ᵥ a = 0 := by
      change e adj C P = 0
      rw [e_count]
      refine sum_eq_zero fun x hx => ?_
      have k : P.filter (adj x) = ∅ := filter_eq_empty_iff.mpr fun y hy => fc x hx y (mem_sdiff.mp hy).1
      simp [k]
    rw [dotProduct_comm]
    unfold b
    rw [add_dotProduct, sub_dotProduct, smul_dotProduct, aw, ca]
    norm_num [dotProduct, a, z, sum_adj h, sum_ind, sp]
  have bb : b ⬝ᵥ b = 6441 := by
    have cy : C ∩ Y = ∅ := by ext x; simp [Y]
    have yc : Y ∩ C = ∅ := by rw [inter_comm, cy]
    unfold b w
    simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, ind_dot, inter_self, cy, yc, sy, sc]
    norm_num [dotProduct, hw, sum_ind, sy, sc]
  have diff : (a - b) ⬝ᵥ (a - b) = 0 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm b a, aa, ab, bb]
    norm_num
  intro y hy
  have eq := congrFun (sub_eq_zero.mp (dotProduct_self_eq_zero.mp diff)) y
  simp only [a, z, b, w, Y, mulVec_ind, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at eq
  by_cases k : y ∈ B <;> simp [ind, hy, k, P] at eq ⊢ <;> exact_mod_cast eq


private theorem compare_rows (h : IsMoore adj 57) {C B D : Finset W}
    (fc : ∀ x ∈ C, ∀ y ∈ C, ¬ adj x y) (fd : ∀ x ∈ D, ∀ y ∈ D, ¬ adj x y)
    (l : ∀ x ∈ C \ B, ((B \ C).filter (adj x)).card = 8)
    (r : ∀ y ∉ C, ((C \ B).filter (adj y)).card = if y ∈ B then 8 else 1)
    (s : ∀ y ∉ C, ((C \ D).filter (adj y)).card = if y ∈ D then 8 else 1)
    (x : W) (hx : x ∈ C \ B) (xd : x ∈ D) :
    ((C \ B) ∩ (C \ D)).card ≤ 8 := by
  let K := (C \ B) ∩ (C \ D)
  let T := (B \ C).filter (adj x)
  have chooseLine (p : W) (hp : p ∈ K) : ∃ y ∈ T, adj y p := by
    obtain ⟨a,b⟩ := mem_inter.mp hp
    have ne : x ≠ p := fun e => (mem_sdiff.mp b).2 (e ▸ xd)
    obtain ⟨y, ⟨xy,py⟩, -⟩ := h.uniq x p ne (fc x (mem_sdiff.mp hx).1 p (mem_sdiff.mp a).1)
    have yc : y ∉ C := fun k => fc x (mem_sdiff.mp hx).1 y k xy
    have yb : y ∈ B := by
      by_contra n
      have t := r y yc
      rw [ite_eq_right n] at t
      exact ne (card_le_one.mp t.le _ (mem_filter.mpr ⟨hx, h.symm _ _ xy⟩)
        _ (mem_filter.mpr ⟨a, h.symm _ _ py⟩))
    exact ⟨y, mem_filter.mpr ⟨mem_sdiff.mpr ⟨yb,yc⟩,xy⟩, h.symm _ _ py⟩
  choose! f hf using chooseLine
  rw [← l x hx]
  refine card_le_card_of_injOn f (fun p hp => (hf p hp).1) ?_
  intro p hp q hq e
  have m := mem_filter.mp (hf p hp).1
  have t := s (f p) (mem_sdiff.mp m.1).2
  rw [ite_eq_right (fun k => fd x xd _ k m.2)] at t
  exact card_le_one.mp t.le _ (mem_filter.mpr ⟨(mem_inter.mp hp).2,(hf p hp).2⟩)
    _ (mem_filter.mpr ⟨(mem_inter.mp hq).2, by rw [e]; exact (hf q hq).2⟩)

end Moore57.Rules

namespace Moore57
open Rules Finset

/-- Two distinct 400-cocliques meeting the same 400-coclique in 343 points
meet each other in 295. The two deleted planes share 8 points and the
two sets of added lines share one line. -/
theorem two_swaps {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hw : Fintype.card V = 3250) (reg : G.IsRegularOfDegree 57)
    (diam : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (C B D : Finset V) (sc : C.card = 400) (sb : B.card = 400) (sd : D.card = 400)
    (fc : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) (fb : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (fd : ∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x y)
    (cb : (C ∩ B).card = 343) (cd : (C ∩ D).card = 343) (ne : B ≠ D) :
    ((C \ B) ∩ (C \ D)).card = 8 ∧ ((B \ C) ∩ (D \ C)).card = 1 ∧
    (B ∩ D).card = 295 := by
  have h := isMoore G hw reg diam
  obtain ⟨l,r⟩ := rows h hw sc sb fc fb cb
  obtain ⟨m,s⟩ := rows h hw sc sd fc fd cd
  let P := C \ B
  let Q := C \ D
  let Y := B \ C
  have sy : Y.card = 57 := by unfold Y; rw [card_sdiff, cb, sb]
  have sq : Q.card = 57 := by unfold Q; rw [card_sdiff, inter_comm, cd, sc]
  have cnt := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Q) (t := Y) G.Adj
  change ∑ x ∈ Q, (Y.filter (G.Adj x)).card =
    ∑ y ∈ Y, (Q.filter fun x => G.Adj x y).card at cnt
  have a (x : V) (hx : x ∈ Q) :
      (Y.filter (G.Adj x)).card = if x ∈ P then 8 else 0 := by
    split_ifs with k
    · exact l x k
    have bx : x ∈ B := by
      by_contra t
      exact k (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,t⟩)
    rw [filter_eq_empty_iff.mpr (show ∀ y ∈ Y, ¬ G.Adj x y from
      fun y hy => fb x bx y (mem_sdiff.mp hy).1), card_empty]
  have b (y : V) (hy : y ∈ Y) :
      (Q.filter fun x => G.Adj x y).card = 1 + (if y ∈ D \ C then 7 else 0) := by
    have yc := (mem_sdiff.mp hy).2
    have e : (Q.filter fun x => G.Adj x y) = Q.filter (G.Adj y) := by
      ext x
      simp only [mem_filter]
      exact and_congr_right (fun _ => G.adj_comm x y)
    rw [e, s y yc]
    by_cases k : y ∈ D <;> simp [k,yc]
  rw [sum_congr rfl a, sum_congr rfl b, sum_add_distrib, ← sum_filter, ← sum_filter,
    sum_const, sum_const, sum_const, sy, filter_mem_eq_inter, filter_mem_eq_inter,
    inter_comm Q P] at cnt
  simp only [smul_eq_mul, mul_one] at cnt
  have total : (B ∩ D).card + 114 = 400 + (P ∩ Q).card + (Y ∩ (D \ C)).card := by
    have i : (B ∩ D) ∩ C = C \ (P ∪ Q) := by ext x; simp [P,Q]; tauto
    have j : (B ∩ D) \ C = Y ∩ (D \ C) := by ext x; simp [Y]; tauto
    have k := card_sdiff_add_card_inter (B ∩ D) C
    rw [i,j] at k
    have sub : P ∪ Q ⊆ C := union_subset sdiff_subset sdiff_subset
    have u := card_sdiff_add_card_eq_card sub
    have v := card_union_add_card_inter P Q
    have sp : P.card = 57 := by unfold P; rw [card_sdiff, inter_comm, cb, sc]
    omega
  have small : (P ∩ Q).card ≤ 8 := by
    by_cases e : Q ⊆ P
    · rw [inter_eq_right.mpr e, sq] at cnt total
      exact absurd (eq_of_subset_of_card_le (inter_subset_left (s₁ := B) (s₂ := D)) (by omega) |>.symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega))) ne
    obtain ⟨x,hx,hp⟩ := not_subset.mp e
    rw [inter_comm]
    exact compare_rows h fc fb m s r x hx (by
      by_contra n
      exact hp (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,n⟩))
  change (P ∩ Q).card = 8 ∧ (Y ∩ (D \ C)).card = 1 ∧ _
  omega

end Moore57

namespace Moore57

/-- Arithmetic only. At a point let d be the deficit in its number of planes,
and nᵢ count lines through it with deficit i. The hypotheses are the second
moment and the odd-incidence bound in structure-rules/swaps.md.
Their derivation from the incidence geometry remains on paper. -/
theorem point_deficit_gap (d n₃ n₄ n₅ n₆ n₇ n₈ : ℕ)
    (moment : d * d = 9*d + 3*n₃ + 8*n₄ + 15*n₅ + 24*n₆ + 35*n₇ + 48*n₈)
    (odd : d % 2 = 1 → 57 ≤ d + 5*n₃ + 3*n₅ + n₇) :
    d = 0 ∨ 12 ≤ d := by
  by_cases lo : d ≤ 11
  · interval_cases d <;> norm_num at * <;> omega
  · omega

/-- Numeric end of the global gap argument. The two cases are a line
of deficit two, or all nonzero line deficits at least three. -/
theorem plane_count_gap (m D : ℕ) (total : m + D = 400)
    (cases : 8 * 12 ≤ D + 7 * 2 ∨ 2 * (57 * D) + D ≤ D * D) :
    m ≤ 318 ∨ m = 400 := by
  rcases cases with h | h
  · omega
  · by_cases z : D = 0
    · omega
    · have : 115 ≤ D := by
        apply le_of_mul_le_mul_right _ (show 0 < D by omega)
        omega
      omega

end Moore57
