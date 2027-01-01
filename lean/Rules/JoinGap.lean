import Rules.Part
/-!
# Two disjoint Hoffman-Singleton subgraphs of a degree 57 Moore graph have 0 or at least 4 joins
-/
namespace Moore57.Rules
open Moore57.Ab Finset Matrix
variable {W : Type*} [Fintype W] [DecidableEq W] {adj : W → W → Prop} [DecidableRel adj]

/-- 50 points with inner degree 7 contain the common neighbours of their points. -/
theorem closed_of_fifty (h : IsMoore adj 57) (F : Finset W) (hF : F.card = 50)
    (r : ∀ u ∈ F, (F.filter (adj u)).card = 7) : Closed adj F := by
  intro v hv w hw hne c hc hc'
  have nvw : ¬ adj v w := fun a => h.tri v w c a hc hc'
  let k : W → ℕ := fun w => (F.filter fun z => adj v z ∧ adj z w).card
  let t : W → ℕ := fun w => (if w = v then 7 else 0) + if adj v w ∨ w = v then 0 else 1
  have hsum : ∑ w ∈ F, k w = 49 := by
    simp only [k, card_filter]
    rw [sum_comm]
    have : ∀ z ∈ F, ∑ w ∈ F, (if adj v z ∧ adj z w then 1 else 0) = if adj v z then 7 else 0 := by
      intro z hz
      split_ifs with a
      · simp only [a, true_and]; rw [← r z hz, card_filter]
      · simp [a]
    rw [sum_congr rfl this, ← sum_filter, sum_const, r v hv]; rfl
  have hle : ∀ w ∈ F, k w ≤ t w := by
    intro w _
    by_cases e : w = v
    · subst e
      have : (F.filter fun z => adj w z ∧ adj z w).card ≤ (F.filter (adj w)).card :=
        card_le_card fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1⟩
      rw [r w hv] at this; simpa [k, t] using this
    · by_cases a : adj v w
      · have : (F.filter fun z => adj v z ∧ adj z w) = ∅ := by
          ext z; simp only [mem_filter, notMem_empty, iff_false]
          rintro ⟨-, h1, h2⟩; exact h.tri v w z a h1 (h.symm _ _ h2)
        simp [k, this]
      · have : (F.filter fun z => adj v z ∧ adj z w).card ≤ 1 := card_le_one.2 fun a ha b hb => by
          simp only [mem_filter] at ha hb
          exact no4 h (Ne.symm e) ha.2.1 (h.symm _ _ ha.2.2) hb.2.1 (h.symm _ _ hb.2.2)
        simpa [k, t, e, a] using this
  have htot : ∑ w ∈ F, t w = 49 := by
    have h1 : ∑ w ∈ F, (if adj v w ∨ w = v then 0 else 1) + ∑ w ∈ F, ((if adj v w then 1 else 0) + if w = v then 1 else 0) = 50 := by
      rw [← sum_add_distrib, ← hF, card_eq_sum_ones]
      refine sum_congr rfl fun w _ => ?_
      by_cases e : w = v
      · subst e; simp [h.irr]
      · by_cases a : adj v w <;> simp [e, a]
    rw [sum_add_distrib, ← card_filter, r v hv] at h1
    simp only [t, sum_add_distrib, sum_ite_eq', hv, ite_true] at h1 ⊢
    omega
  have := (sum_eq_sum_iff_of_le hle).1 (hsum.trans htot.symm) w hw
  have k1 : k w = 1 := by rw [this]; simp [t, nvw, Ne.symm hne]
  obtain ⟨z, hz⟩ := card_pos.1 (by rw [show (F.filter fun z => adj v z ∧ adj z w).card = 1 from k1]; exact one_pos)
  simp only [mem_filter] at hz
  rw [no4 h hne hc hc' hz.2.1 (h.symm _ _ hz.2.2)]; exact hz.1

theorem mulVec_ind (K : Finset W) (u : W) : (Adj ℝ adj *ᵥ ind K) u = ((K.filter (adj u)).card : ℝ) := by
  simp only [mulVec, dotProduct, Adj, of_apply, ind, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, sum_boole]

theorem sum_ind (K : Finset W) : ∑ v, ind K v = (K.card : ℝ) := by simp [ind]

/-- Pair count: if every point of `Z` has at least 8 neighbours in `X` and the two sets have the same size, they are empty or have at least 57 points. -/
theorem pair_count (h : IsMoore adj 57) (X Z : Finset W) (hc : X.card = Z.card)
    (h8 : ∀ z ∈ Z, 8 ≤ (X.filter (adj z)).card) : X.card = 0 ∨ 57 ≤ X.card := by
  let a : W → ℕ := fun z => (X.filter (adj z)).card
  have dbl : ∑ z ∈ Z, a z * a z = ∑ p ∈ X, ∑ q ∈ X, (Z.filter fun z => adj z p ∧ adj z q).card := by
    simp only [a, card_filter, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun z _ => ?_
    by_cases h1 : adj z p <;> by_cases h2 : adj z q <;> simp [h1, h2]
  have dg : ∑ z ∈ Z, a z = ∑ p ∈ X, (Z.filter fun z => adj z p).card := by
    simp only [a, card_filter]; rw [sum_comm]
  have up : ∀ p ∈ X, ∑ q ∈ X, (Z.filter fun z => adj z p ∧ adj z q).card + 1 ≤ X.card + (Z.filter fun z => adj z p).card := by
    intro p hp
    rw [← add_sum_erase X _ hp]
    have : ∑ q ∈ X.erase p, (Z.filter fun z => adj z p ∧ adj z q).card ≤ ∑ q ∈ X.erase p, 1 := by
      refine sum_le_sum fun q hq => card_le_one.2 fun b hb c hc => ?_
      simp only [mem_filter] at hb hc
      exact no4 h (ne_of_mem_erase hq).symm (h.symm _ _ hb.2.1) (h.symm _ _ hb.2.2) (h.symm _ _ hc.2.1) (h.symm _ _ hc.2.2)
    rw [sum_const, card_erase_of_mem hp, smul_eq_mul, mul_one] at this
    have pos := card_pos.2 ⟨p, hp⟩
    simp only [and_self]
    omega
  have t := sum_le_sum up
  rw [sum_add_distrib, sum_add_distrib, ← dbl, ← dg, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one] at t
  have low : ∑ z ∈ Z, (56 + a z) ≤ ∑ z ∈ Z, a z * a z := sum_le_sum fun z hz => by
    have := h8 z hz
    change 8 ≤ a z at this
    nlinarith
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← hc] at low
  rcases Nat.eq_zero_or_pos X.card with z | z
  · exact Or.inl z
  · right
    have : X.card * 57 ≤ X.card * X.card := by linarith
    exact Nat.le_of_mul_le_mul_left this z

/-- **0 or at least 4.** `F` and `K` are disjoint sets of 50 points with inner degree 7 (Hoffman-Singleton graphs)
in a Moore graph of degree 57. The number of joins between them is 0 or at least 4. -/
theorem joins_zero_or_four (h : IsMoore adj 57) (F K : Finset W) (hF : F.card = 50) (hK : K.card = 50)
    (hd : Disjoint F K) (rF : ∀ u ∈ F, (F.filter (adj u)).card = 7) (rK : ∀ u ∈ K, (K.filter (adj u)).card = 7) :
    ∑ u ∈ F, (K.filter (adj u)).card = 0 ∨ 4 ≤ ∑ u ∈ F, (K.filter (adj u)).card := by
  have cF := closed_of_fifty h F hF rF
  have cK := closed_of_fifty h K hK rK
  have oF : ∀ u, u ∉ F → (F.filter (adj u)).card ≤ 1 := fun u hu => card_le_one.2 fun a ha b hb => by
    simp only [mem_filter] at ha hb; exact outside h cF hu ha.1 hb.1 ha.2 hb.2
  have oK : ∀ u, u ∉ K → (K.filter (adj u)).card ≤ 1 := fun u hu => card_le_one.2 fun a ha b hb => by
    simp only [mem_filter] at ha hb; exact outside h cK hu ha.1 hb.1 ha.2 hb.2
  set m := ∑ u ∈ F, (K.filter (adj u)).card with hm
  set x : W → ℝ := ind F - ind K with hx
  set y : W → ℝ := fun i => (Adj ℝ adj *ᵥ x) i + (-7) * x i with hy
  have sx : ∑ i, x i = 0 := by simp [hx, sum_ind, hF, hK]
  have yv : ∀ u, y u = ((F.filter (adj u)).card : ℝ) - (K.filter (adj u)).card - 7 * (ind F u - ind K u) := fun u => by
    simp only [hy, hx, mulVec_sub, Pi.sub_apply, mulVec_ind]; ring
  have y3 : ∀ u, y u = 1 ∨ y u = 0 ∨ y u = -1 := by
    intro u
    rw [yv]
    by_cases a : u ∈ F
    · have b : u ∉ K := disjoint_left.1 hd a
      have := oK u b
      rw [rF u a]
      interval_cases (K.filter (adj u)).card <;> simp [ind, a, b]
    · by_cases b : u ∈ K
      · have := oF u a
        rw [rK u b]
        interval_cases (F.filter (adj u)).card <;> simp [ind, a, b]
      · have h1 := oF u a
        have h2 := oK u b
        interval_cases (F.filter (adj u)).card <;> interval_cases (K.filter (adj u)).card <;> simp [ind, a, b]
  -- `y` is stretched by -8
  have ey : ∀ i, (Adj ℝ adj *ᵥ y) i = -8 * y i := by
    intro i
    have e1 : y = Adj ℝ adj *ᵥ x - (7:ℝ) • x := by ext i; simp [hy]; ring
    have e2 : Adj ℝ adj *ᵥ (Adj ℝ adj *ᵥ x) = (56:ℝ) • x + J ℝ W *ᵥ x - Adj ℝ adj *ᵥ x := by
      rw [mulVec_mulVec, adj_sq h, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec]; norm_num
    have e3 : (J ℝ W *ᵥ x) i = 0 := by simp [mulVec, J, dotProduct, sx]
    rw [e1, mulVec_sub, mulVec_smul, e2]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e3]; ring
  let X := univ.filter fun u => y u = 1
  let Z := univ.filter fun u => y u = -1
  have yi : y = ind X - ind Z := by
    ext u
    rcases y3 u with a | a | a <;> simp [ind, X, Z, a] <;> norm_num
  have sy : ∑ i, y i = 0 := by simp only [hy, sum_add_distrib, ← mul_sum, sum_adj h, sx]; ring
  have cc : (X.card : ℝ) = Z.card := by
    rw [yi] at sy; simp only [Pi.sub_apply, sum_sub_distrib, sum_ind] at sy; linarith
  have h8 : ∀ z ∈ Z, 8 ≤ (X.filter (adj z)).card := by
    intro z hz
    have a := ey z
    rw [(mem_filter.1 hz).2, yi, mulVec_sub, Pi.sub_apply, mulVec_ind, mulVec_ind] at a
    have : (8:ℝ) ≤ (X.filter (adj z)).card := by
      have : (0:ℝ) ≤ (Z.filter (adj z)).card := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  have pc := pair_count h X Z (by exact_mod_cast cc) h8
  -- the size of `X` is 15 m
  have size : X.card = 15 * m := by
    have s := shift h x (-7)
    have l : ∑ i, y i ^ 2 = (X.card : ℝ) + Z.card := by
      rw [← sum_ind X, ← sum_ind Z, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rcases y3 u with a | a | a <;> simp [ind, X, Z, a] <;> norm_num
    have a1 : e adj F F = 350 := by rw [e_count, sum_congr rfl fun u hu => by rw [rF u hu]]; simp [hF]; norm_num
    have a2 : e adj K K = 350 := by rw [e_count, sum_congr rfl fun u hu => by rw [rK u hu]]; simp [hK]; norm_num
    have a3 : e adj F K = m := by rw [e_count, hm]; push_cast; rfl
    have a4 : e adj K F = m := by
      rw [← a3]; simp only [e]
      rw [dotProduct_mulVec, ← mulVec_transpose, adj_symm h, dotProduct_comm]
    have b1 : ind F ⬝ᵥ ind K = 0 := by rw [ind_dot, disjoint_iff_inter_eq_empty.1 hd]; simp
    have b2 : ind K ⬝ᵥ ind F = 0 := by rw [dotProduct_comm, b1]
    have b3 : ind F ⬝ᵥ ind F = 50 := by rw [ind_dot, inter_self, hF]; norm_num
    have b4 : ind K ⬝ᵥ ind K = 50 := by rw [ind_dot, inter_self, hK]; norm_num
    have n : x ⬝ᵥ x = 100 := by simp only [hx, sub_dotProduct, dotProduct_sub, b1, b2, b3, b4]; norm_num
    have qx : q adj x = 700 - 2 * m := by
      simp only [e] at a1 a2 a3 a4
      simp only [q, hx, mulVec_sub, sub_dotProduct, dotProduct_sub, a1, a2, a3, a4]; ring
    rw [sx, n, qx] at s
    change ∑ i, y i ^ 2 = _ at s
    rw [l, ← cc] at s
    have : (X.card : ℝ) = 15 * m := by linarith
    exact_mod_cast this
  omega

end Moore57.Rules
