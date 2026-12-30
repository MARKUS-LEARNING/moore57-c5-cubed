import Moore.CaseD
/-! # Case E: no plane fixes a point -/
set_option linter.all false
set_option linter.deprecated false
namespace Moore57
open Finset

theorem sum_T (g : T → ℤ) (hg : ∀ j, ∀ c : ZMod 5, c ≠ 0 → g (c • pt j) = g (pt j)) :
    ∑ x, g x = g 0 + 4 * ∑ j, g (pt j) := by
  have := sum_sub sub_univ g hg
  simpa using this

attribute [local irreducible] line plane
section
variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {s : T → V → V}
variable (S : Sys adj s)
include S

/-- elements moving `v` to a neighbour agree up to sign, modulo the stabiliser of `v` -/
theorem steps {v : V} {x y : T} (hx : adj (s x v) v) (hy : adj (s y v) v) : x + y ∈ St s v ∨ x - y ∈ St s v := by
  by_cases h : s (x+y) v = v
  · exact Or.inl ((mem_St _ _).2 h)
  · right
    have h1 := S.moore.symm _ _ hx
    have h2 := S.moore.symm _ _ hy
    have h3 : adj (s (x+y) v) (s x v) := by rw [S.act.add, S.act.adj_iff]; exact hy
    have h4 : adj (s (x+y) v) (s y v) := by rw [add_comm, S.act.add, S.act.adj_iff]; exact hx
    have := no4 S.moore (Ne.symm h) h1 h3 h2 h4
    rw [mem_St, sub_eq_neg_add, S.act.add, this, act_inv S.act]

theorem steps_card (v : V) : (univ.filter fun x => adj (s x v) v).card ≤ 2 * (St s v).card := by
  by_cases h : ∃ x, adj (s x v) v
  · obtain ⟨x, hx⟩ := h
    have : (univ.filter fun x => adj (s x v) v) ⊆ ((St s v).image fun z => x + z) ∪ ((St s v).image fun z => z - x) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      rw [mem_union, mem_image, mem_image]
      rcases steps S hx hy with h | h
      · right; exact ⟨x+y, h, by abel⟩
      · left; exact ⟨-(x-y), (sub_St S.act v).neg h, by abel⟩
    calc _ ≤ _ := card_le_card this
      _ ≤ _ := card_union_le _ _
      _ ≤ (St s v).card + (St s v).card := add_le_add card_image_le card_image_le
      _ = _ := by ring
  · push Not at h
    rw [filter_false_of_mem (fun x _ => h x)]; simp

theorem sum_Mv (B : Finset V) (k : ℕ) (hB : ∀ v ∈ B, (St s v).card = k) : ∑ x : T, (Mv adj s x ∩ B).card ≤ 2 * k * B.card := by
  have : ∀ x, (Mv adj s x ∩ B).card = ∑ v ∈ B, if adj (s x v) v then 1 else 0 := by
    intro x; rw [← card_filter]; congr 1; ext v; simp [Mv, and_comm]
  simp only [this]
  rw [sum_comm]
  calc _ ≤ ∑ v ∈ B, 2 * k := sum_le_sum fun v hv => by
        rw [← card_filter, ← hB v hv]; exact steps_card S v
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- the points with stabiliser `line j` form a graph of degree 7, on which the total of a₁ is 500 -/
theorem sum_EL_500 {j} (h : (EL s j).card = 50) : ∑ x : T, (Mv adj s x ∩ EL s j).card = 500 := by
  have hle := sum_Mv S (EL s j) 5 (fun v hv => by rw [mem_EL.1 hv, card_line])
  rw [h] at hle
  have hFE : Fx s (line j) = EL s j := (eq_of_subset_of_card_le (EL_sub_Fx S j) (by rw [Fx_of_EL S h, h])).symm
  let W := {v : V // v ∈ EL s j}
  let adj' : W → W → Prop := fun u v => adj u.1 v.1
  have hinv : ∀ x, ∀ v ∈ EL s j, s x v ∈ EL s j := fun x v hv => by rw [mem_EL, St_act S.act]; exact mem_EL.1 hv
  let s' : T → W → W := fun x v => ⟨s x v.1, hinv x v.1 v.2⟩
  have hc : ∀ (p : V → Prop) [DecidablePred p], (univ.filter fun v : W => p v.1).card = ((EL s j).filter p).card := by
    intro p _
    refine card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv; exact mem_filter.2 ⟨v.2, (mem_filter.1 hv).2⟩
    · intro a _ b _ e; exact Subtype.ext e
    · intro v hv; exact ⟨⟨v, (mem_filter.1 hv).1⟩, by simpa using (mem_filter.1 hv).2, rfl⟩
  have hm : IsMoore adj' 7 := by
    refine ⟨fun u v h => S.moore.symm _ _ h, fun u h => S.moore.irr _ h, fun u => ?_, fun u v c h1 h2 => S.moore.tri _ _ _ h1 h2, ?_⟩
    · have hu : u.1 ∈ Fx s (line j) := by rw [hFE]; exact u.2
      obtain ⟨d, hd, h1, h2⟩ := Fx_line_size S j ⟨u.1, hu⟩
      have h3 := h2 u.1 hu
      rw [hFE, h] at h1
      have : d = 7 := by rcases hd with rfl | rfl <;> omega
      rw [← this, ← h3, hFE]; exact hc (adj u.1)
    · intro u v hne hna
      obtain ⟨c, ⟨h1, h2⟩, h3⟩ := S.moore.uniq u.1 v.1 (fun e => hne (Subtype.ext e)) hna
      have : c ∈ EL s j := by
        rw [← hFE]
        exact closed_Fx S.moore S.act _ u.1 (by rw [hFE]; exact u.2) v.1 (by rw [hFE]; exact v.2) (fun e => hne (Subtype.ext e)) c h1 h2
      exact ⟨⟨c, this⟩, ⟨h1, h2⟩, fun c' h4 h5 => Subtype.ext (h3 c'.1 h4 h5)⟩
  have ha : IsAct adj' s' := ⟨fun v => Subtype.ext (S.act.zero _), fun x y v => Subtype.ext (S.act.add _ _ _), fun x u v => S.act.adj_iff _ _ _⟩
  have hW : Fintype.card W = 7*7+1 := by rw [Fintype.card_coe, h]
  have hd := trace_dvd hm ha 2 (by norm_num) (by norm_num) hW univ (mem_univ _) (fun _ _ _ => by simp)
  have e1 : ∀ x, a1 adj' s' x = (Mv adj s x ∩ EL s j).card := by
    intro x
    have := hc (fun v => adj (s x v) v)
    rw [a1, show (Mv adj s x ∩ EL s j) = (EL s j).filter fun v => adj (s x v) v from by ext v; simp [Mv, and_comm], ← this]
  have e0 : ∀ x, a0 s' x = if x ∈ line j then 50 else 0 := by
    intro x
    have h1 : a0 s' x = ((EL s j).filter fun v => s x v = v).card := by
      rw [← hc (fun v => s x v = v), a0]; congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    rw [h1]
    split_ifs with hx
    · rw [filter_true_of_mem, h]
      intro v hv; exact (mem_St _ _).1 (by rw [mem_EL.1 hv]; exact hx)
    · rw [filter_false_of_mem, card_empty]
      intro v hv e; exact hx (by rw [← mem_EL.1 hv]; exact (mem_St _ _).2 e)
  have e2 : ∑ x : T, (if x ∈ line j then (50:ℤ) else 0) = 250 := by
    rw [← sum_filter, sum_const, show (univ.filter fun x => x ∈ line j) = line j by ext x; simp, card_line]; norm_num
  have e3 : ∑ x : T, ((a1 adj' s' x : ℤ) + (1+(2:ℕ)) * a0 s' x - ((7:ℕ)+1+(2:ℕ)))
      = ((∑ x : T, (Mv adj s x ∩ EL s j).card : ℕ) : ℤ) + 750 - 1250 := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    simp only [e1, e0]
    push_cast
    rw [e2, sum_const, card_T]; norm_num
  rw [e3, card_T] at hd
  generalize ∑ x : T, (Mv adj s x ∩ EL s j).card = X at *
  omega

set_option maxHeartbeats 2000000 in
/-- **Case E** is impossible. -/
theorem case_E' (h0 : ∀ i, (EP s i).card = 0) : False := by
  have hF : ∀ j, (Fx s (line j)).card = (EL s j).card := by
    intro j; rw [Fx_split S j, sum_eq_zero fun i _ => h0 i, add_zero]
  have hEL : ∀ j, (EL s j).card = 0 ∨ (EL s j).card = 50 := by
    intro j; have := Fx_card S j; rw [hF] at this; have := EL_div' S j; omega
  let H := univ.filter fun j => (EL s j).card = 50
  have mH : ∀ j, j ∈ H ↔ (EL s j).card = 50 := fun j => by simp [H]
  have hELH : ∀ j, (EL s j).card = if j ∈ H then 50 else 0 := by
    intro j; by_cases h : j ∈ H
    · rw [if_pos h]; exact (mH j).1 h
    · rw [if_neg h]; exact (hEL j).resolve_right fun e => h ((mH j).2 e)
  have htot := total S
  rw [sum_eq_zero fun i _ => h0 i, add_zero, sum_congr rfl fun j _ => hELH j, sum_ite_mem, univ_inter, sum_const, smul_eq_mul] at htot
  have hdiv := Fr_div S
  have h20 : 0 < H.card → 2500 ≤ (Fr s).card := by
    intro h; obtain ⟨j, hj⟩ := card_pos.1 h
    have := Nb_line S ((mH j).1 hj) (Subset.refl _)
    rw [(mH j).1 hj] at this
    have h2 : Nb adj (EL s j) (Fr s) ⊆ Fr s := filter_subset _ _
    have := card_le_card h2; omega
  -- the two contributions
  let A : T → ℕ := fun x => (Mv adj s x ∩ Fr s).card
  let L : T → ℕ := fun x => ∑ j, (Mv adj s x ∩ EL s j).card
  have hAL : ∀ x, a1 adj s x = A x + L x := by
    intro x
    have hz : ∑ i, (Mv adj s x ∩ EP s i).card = 0 := by
      refine sum_eq_zero fun i _ => ?_
      have := card_le_card (inter_subset_right : Mv adj s x ∩ EP s i ⊆ EP s i); rw [h0] at this; exact Nat.le_zero.1 this
    have hp := partition S (Mv adj s x)
    rw [hz, add_zero] at hp
    exact hp
  have hA125 : ∀ x, 125 ∣ A x := fun x => free_div S _ (Mv_inv S x)
  have hAsum : ∑ x, A x ≤ 2 * (Fr s).card := by
    have := sum_Mv S (Fr s) 1 (fun v hv => by rw [mem_Fr.1 hv, card_singleton]); simpa using this
  have hLsum : ∑ x, L x = 500 * H.card := by
    simp only [L]; rw [sum_comm]
    have : ∀ j, ∑ x : T, (Mv adj s x ∩ EL s j).card = if j ∈ H then 500 else 0 := by
      intro j; split_ifs with h
      · exact sum_EL_500 S ((mH j).1 h)
      · refine sum_eq_zero fun x _ => ?_
        have := card_le_card (inter_subset_right : Mv adj s x ∩ EL s j ⊆ EL s j)
        rw [hELH, if_neg h] at this; omega
    rw [sum_congr rfl fun j _ => this j, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm]
  have ha1 : ∀ j, ∃ g : ℕ, a1 adj s (pt j) = (if j ∈ H then 25 else 50) + 75 * g := by
    intro j
    have := a1_mod S j
    rw [hF, hELH] at this
    refine ⟨a1 adj s (pt j) / 75, ?_⟩
    split_ifs at * <;> push_cast at this <;> omega
  -- every element outside the lines of `H` is moved by a free orbit or by two graphs
  have hlow : (250:ℤ) * (4 * (31 - H.card)) ≤ 2 * ∑ x, (A x : ℤ) + 5 * ∑ x, (L x : ℤ) := by
    let g : T → ℤ := fun x => if x ≠ 0 ∧ a0 s x = 0 then 250 else 0
    have h1 : ∑ x, g x ≤ ∑ x, (2 * (A x : ℤ) + 5 * L x) := by
      refine sum_le_sum fun x _ => ?_
      simp only [g]; split_ifs with h
      · obtain ⟨j, c, hc, rfl⟩ := on_line h.1
        have h2 : j ∉ H := by
          intro hj; have := h.2; rw [a0_smul S j c hc, hF, hELH, if_pos hj] at this; omega
        obtain ⟨g, hg⟩ := ha1 j
        rw [if_neg h2, ← a1_smul S j c hc, hAL] at hg
        have := hA125 (c • pt j)
        omega
      · positivity
    have h2 : ∑ x, g x = 250 * (4 * (31 - H.card)) := by
      rw [sum_T]
      · have h3 : ∀ j, g (pt j) = 250 - 250 * (if j ∈ H then 1 else 0) := by
          intro j; simp only [g, a0_pt S, hF, hELH]
          by_cases hj : j ∈ H <;> simp [hj, pt_ne]
        rw [sum_congr rfl fun j _ => h3 j, sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter]
        simp [g]; ring
      · intro j c hc
        simp only [g, a0_smul S j c hc, a0_pt S]
        have : c • pt j ≠ 0 := smul_ne_zero hc (pt_ne j)
        simp [this, pt_ne]
    rw [← h2, mul_sum, mul_sum, ← sum_add_distrib]; exact h1
  have hAz : ∑ x, (A x : ℤ) ≤ 2 * (Fr s).card := by exact_mod_cast hAsum
  have hLz : ∑ x, (L x : ℤ) = 500 * H.card := by exact_mod_cast hLsum
  have hHcases : H.card = 0 ∨ H.card = 5 ∨ H.card = 10 ∨ H.card = 15 := by omega
  rcases hHcases with h | h | h | h
  · rw [h] at htot hLz hlow; push_cast at *; omega
  · rw [h] at htot hLz hlow; push_cast at *; omega
  · -- k = 2
    choose g hg using ha1
    have hAdiv : 125 ∣ ∑ x, A x := dvd_sum fun x _ => hA125 x
    have hsum : ∑ x, (a1 adj s x : ℤ) = 4 * ∑ j, (a1 adj s (pt j) : ℤ) := by
      rw [sum_T (fun x => (a1 adj s x : ℤ)) (fun j c hc => by simp only [a1_smul S j c hc]), a1_zero S]; simp
    have hsum' : ∑ x, a1 adj s x = 4 * ∑ j, a1 adj s (pt j) := by exact_mod_cast hsum
    simp only [hAL] at hsum'
    rw [sum_add_distrib, hLsum] at hsum'
    simp only [← hAL] at hsum'
    have hterm : ∀ j, ((a1 adj s (pt j) : ℤ) + 8 * (Fx s (line j)).card - 65) = 15 * ((if j ∈ H then 24 else -1) + 5 * (g j : ℤ)) := by
      intro j; rw [hg, hF, hELH]; split_ifs <;> push_cast <;> ring
    have htr : ∀ {Q : Finset T}, Sub Q → (Q.card : ℤ) ∣ 1729 + ∑ j ∈ univ.filter (fun j => pt j ∈ Q),
        4 * ((if j ∈ H then 24 else -1) + 5 * (g j : ℤ)) := by
      intro Q hQ
      have := trace_sub S hQ
      rw [sum_congr rfl fun j _ => hterm j, ← mul_sum] at this
      rw [← mul_sum]
      have e : ∀ X : ℤ, 25935 + 4 * (15 * X) = 15 * (1729 + 4 * X) := by intro X; ring
      rw [e] at this; push_cast at this
      exact (mul_dvd_mul_iff_left (by norm_num : (15:ℤ) ≠ 0)).1 this
    have hS : ∑ j, 2 * ((if j ∈ H then 25 else 50) + 75 * g j) = 2 * ∑ j, a1 adj s (pt j) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [hg]
    refine case_E2 H h g ((∑ x, A x) / 250) ?_ ?_ ?_ ?_
    · rw [h] at htot; omega
    · intro i
      have := htr (sub_plane i)
      rw [card_plane] at this
      simp only [pt_mem_plane] at this
      exact_mod_cast this
    · have := htr sub_univ
      rw [card_T] at this
      simpa using this
    · rw [hS]
      have h7 : (4:ℕ) * ∑ j, a1 adj s (pt j) = 4 * (∑ j, (if j ∈ H then 25 else 50) + 75 * ∑ j, g j) := by
        rw [sum_congr rfl fun j _ => hg j, sum_add_distrib, mul_sum]
      have h8 : ∑ j : Fin 31, (if j ∈ H then 25 else 50) = 1300 := by
        have : ∀ j : Fin 31, (if j ∈ H then 25 else 50) + 25 * (if j ∈ H then 1 else 0) = 50 := by
          intro j; split_ifs <;> norm_num
        have t := Finset.sum_congr (rfl : (univ : Finset (Fin 31)) = univ) fun j _ => this j
        rw [sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter] at t; simp [h] at t; omega
      rw [h8] at h7
      rw [h] at hsum'
      omega
  · -- k = 3
    refine case_E3 H h fun i => ?_
    by_contra hc
    refine four_lines' S (h0 i) (H.filter fun j => inc j i) (fun j hj => ?_) (by unfold deg at hc; omega)
    rw [mem_filter] at hj
    exact ⟨(inc_symm _ _).1 hj.2, (mH j).1 hj.1⟩

/-- there is no such system -/
theorem no_sys : False := by
  by_cases hD : ∃ i, (EP s i).card = 50
  · obtain ⟨i, hi⟩ := hD; exact case_D' S hi
  · push Not at hD
    rcases planes_card (PP s) (PP_deg S hD) with h | h | h | h
    · refine case_E' S fun i => ?_
      rcases EP_card S i with h1 | h1 | h1
      · exact h1
      · have : i ∈ PP s := by simp [PP, h1]
        rw [card_eq_zero.1 h] at this; exact absurd this (notMem_empty _)
      · exact absurd h1 (hD i)
    · exact case_A' S hD h
    · exact case_C' S hD h
    · exact case_B' S hD h
end
end Moore57
