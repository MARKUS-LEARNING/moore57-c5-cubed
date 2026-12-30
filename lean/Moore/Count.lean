import Moore.Fix
/-! # Counting points by stabiliser; cases A and B -/
set_option linter.all false
set_option linter.deprecated false
namespace Moore57
open Finset

theorem plane_inj {i i' : Fin 31} (h : plane i = plane i') : i = i' := by
  have key : ∀ i i', (∀ j, inc i j ↔ inc i' j) → i = i' := by decide +kernel
  exact key i i' fun j => by rw [← pt_mem_plane, ← pt_mem_plane, h]
theorem line_inj' {j j' : Fin 31} (h : line j = line j') : j = j' :=
  line_inj _ _ (by rw [← h]; exact pt_mem_line j)
theorem line_ne_plane (j i) : line j ≠ plane i := by
  intro h; have := card_line j; rw [h, card_plane] at this; omega
theorem line_ne_zero (j) : line j ≠ {0} := by
  intro h; have := card_line j; rw [h, card_singleton] at this; omega
theorem plane_ne_zero (i) : plane i ≠ {0} := by
  intro h; have := card_plane i; rw [h, card_singleton] at this; omega
theorem pt_mem_line_iff (j j') : pt j ∈ line j' ↔ j = j' := ⟨line_inj _ _, by rintro rfl; exact pt_mem_line j⟩

theorem sum_line (j : Fin 31) (g : T → ℤ) (hg : ∀ c : ZMod 5, c ≠ 0 → g (c • pt j) = g (pt j)) :
    ∑ x ∈ (line j).erase 0, g x = 4 * g (pt j) := by
  rw [sum_congr rfl (g := fun _ => g (pt j))]
  · rw [sum_const, card_erase_of_mem (sub_line j).zero, card_line]; simp
  · intro x hx
    rw [mem_erase] at hx
    obtain ⟨c, rfl⟩ := (mem_filter.1 hx.2).2
    exact hg c (by rintro rfl; exact hx.1 (zero_smul _ _))

/-- summing a function of lines over a subgroup -/
theorem sum_sub {Q : Finset T} (hQ : Sub Q) (g : T → ℤ) (hg : ∀ j, ∀ c : ZMod 5, c ≠ 0 → g (c • pt j) = g (pt j)) :
    ∑ x ∈ Q, g x = g 0 + 4 * ∑ j ∈ univ.filter (fun j => pt j ∈ Q), g (pt j) := by
  rw [← add_sum_erase _ _ hQ.zero, mul_sum]
  congr 1
  have : Q.erase 0 = (univ.filter fun j => pt j ∈ Q).biUnion fun j => (line j).erase 0 := by
    ext x
    simp only [mem_biUnion, mem_erase, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h0, hx⟩
      obtain ⟨j, h1, h2⟩ := on_line' hQ h0 hx
      exact ⟨j, h2, h0, h1⟩
    · rintro ⟨j, h1, h0, h2⟩; exact ⟨h0, (line_sub hQ j).2 h1 h2⟩
  rw [this, sum_biUnion]
  · exact sum_congr rfl fun j _ => sum_line j g (hg j)
  · intro j _ j' _ hne
    rw [Function.onFun, disjoint_left]
    intro x h1 h2
    rw [mem_erase] at h1 h2
    obtain ⟨l, -, h4⟩ := on_line' (sub_inter (sub_line j) (sub_line j')) h1.1 (mem_inter.2 ⟨h1.2, h2.2⟩)
    rw [mem_inter] at h4
    exact hne (by rw [← line_inj _ _ h4.1, line_inj _ _ h4.2])

attribute [local irreducible] line plane

section
variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {s : T → V → V}

/-- points moved by every nonzero element -/
def Fr (s : T → V → V) : Finset V := univ.filter fun v => St s v = {0}
/-- points with stabiliser exactly the line `j` -/
def EL (s : T → V → V) (j : Fin 31) : Finset V := univ.filter fun v => St s v = line j
/-- points with stabiliser exactly the plane `i` -/
def EP (s : T → V → V) (i : Fin 31) : Finset V := univ.filter fun v => St s v = plane i
/-- points that `x` moves to a neighbour -/
def Mv (adj : V → V → Prop) [DecidableRel adj] (s : T → V → V) (x : T) : Finset V := univ.filter fun v => adj (s x v) v

theorem mem_Fr {v : V} : v ∈ Fr s ↔ St s v = {0} := by simp [Fr]
theorem mem_EL {j} {v : V} : v ∈ EL s j ↔ St s v = line j := by simp [EL]
theorem mem_EP {i} {v : V} : v ∈ EP s i ↔ St s v = plane i := by simp [EP]

variable (S : Sys adj s)
include S

theorem partition (B : Finset V) : B.card = (B ∩ Fr s).card + ∑ j, (B ∩ EL s j).card + ∑ i, (B ∩ EP s i).card := by
  have e : ∀ v, (1:ℕ) = (if St s v = {0} then 1 else 0) + ∑ j, (if St s v = line j then 1 else 0)
      + ∑ i, (if St s v = plane i then 1 else 0) := by
    intro v
    rcases sub_class (sub_St S.act v) with e | ⟨j, e⟩ | ⟨i, e⟩ | e
    · simp only [e, if_true]
      simp [(line_ne_zero _).symm, (plane_ne_zero _).symm]
    · simp only [e, line_ne_zero, line_ne_plane, if_false, sum_const_zero, zero_add, add_zero]
      rw [sum_eq_single j]
      · simp
      · intro j' _ h; rw [if_neg]; intro h'; exact h (line_inj' h').symm
      · simp
    · simp only [e, plane_ne_zero, (line_ne_plane _ _).symm, if_false, sum_const_zero, zero_add]
      rw [sum_eq_single i]
      · simp
      · intro j' _ h; rw [if_neg]; intro h'; exact h (plane_inj h').symm
      · simp
    · exact absurd e (no_fixed S v)
  rw [card_eq_sum_ones, sum_congr rfl fun v _ => e v, sum_add_distrib, sum_add_distrib, sum_comm, sum_comm (t := univ)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · · rw [← card_filter]; congr 1; ext v; simp [mem_Fr]
  · · refine sum_congr rfl fun j _ => ?_
      rw [← card_filter]; congr 1; ext v; simp [mem_EL]
  · refine sum_congr rfl fun j _ => ?_
    rw [← card_filter]; congr 1; ext v; simp [mem_EP]

theorem EP_eq (i) : EP s i = Fx s (plane i) := by
  ext v; rw [mem_EP, mem_Fx]
  constructor
  · intro h; rw [h]
  · intro h
    rcases sub_class (sub_St S.act v) with e | ⟨j, e⟩ | ⟨i', e⟩ | e
    · have := card_le_card h; rw [e, card_plane, card_singleton] at this; omega
    · have := card_le_card h; rw [e, card_plane, card_line] at this; omega
    · rw [e] at h ⊢; exact (eq_of_subset_of_card_le h (by rw [card_plane, card_plane])).symm
    · exact absurd e (no_fixed S v)

theorem EP_card (i) : (EP s i).card = 0 ∨ (EP s i).card = 5 ∨ (EP s i).card = 50 := by
  rw [EP_eq S]
  by_cases h : (Fx s (plane i)).Nonempty
  · obtain ⟨d, rfl | rfl, h, -⟩ := Fx_plane_size S i h <;> rw [h] <;> simp
  · left; rw [not_nonempty_iff_eq_empty.1 h]; rfl
theorem Fx_card (j) : (Fx s (line j)).card = 0 ∨ (Fx s (line j)).card = 5 ∨ (Fx s (line j)).card = 50 := by
  by_cases h : (Fx s (line j)).Nonempty
  · obtain ⟨d, rfl | rfl, h, -⟩ := Fx_line_size S j h <;> rw [h] <;> simp
  · left; rw [not_nonempty_iff_eq_empty.1 h]; rfl

theorem Fx_split (j) : (Fx s (line j)).card = (EL s j).card + ∑ i ∈ univ.filter (fun i => inc i j), (EP s i).card := by
  rw [partition S (Fx s (line j))]
  have h0 : Fx s (line j) ∩ Fr s = ∅ := by
    ext v; rw [mem_inter, mem_Fx, mem_Fr]; simp only [notMem_empty, iff_false]
    rintro ⟨h1, h2⟩; rw [h2] at h1; have := card_le_card h1; rw [card_line, card_singleton] at this; omega
  rw [h0, card_empty, zero_add, sum_filter]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_eq_single j]
    · congr 1; ext v; rw [mem_inter, mem_Fx, mem_EL]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h], h⟩⟩
    · intro j' _ hne
      rw [card_eq_zero]; ext v; rw [mem_inter, mem_Fx, mem_EL]; simp only [notMem_empty, iff_false]
      rintro ⟨h1, h2⟩; rw [h2] at h1; exact hne (line_inj _ _ (h1 (pt_mem_line j))).symm
    · simp
  · refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · congr 1; ext v; rw [mem_inter, mem_Fx, mem_EP]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact (line_sub_plane _ _).2 hi, h⟩⟩
    · rw [card_eq_zero]; ext v; rw [mem_inter, mem_Fx, mem_EP]; simp only [notMem_empty, iff_false]
      rintro ⟨h1, h2⟩; rw [h2] at h1; exact hi ((line_sub_plane _ _).1 h1)

theorem total : 3250 = (Fr s).card + ∑ j, (EL s j).card + ∑ i, (EP s i).card := by
  have := partition S univ
  simpa [S.card] using this

theorem free_orb {v : V} (hv : v ∈ Fr s) : (orb s univ v).card = 125 := by
  have := card_orb S.act sub_univ v
  rw [univ_inter, card_T, mem_Fr.1 hv, card_singleton, mul_one] at this; exact this
theorem EL_orb {j} {v : V} (hv : v ∈ EL s j) : (orb s univ v).card = 25 := by
  have := card_orb S.act sub_univ v
  rw [univ_inter, card_T, mem_EL.1 hv, card_line] at this; omega
theorem EP_orb {i} {v : V} (hv : v ∈ EP s i) : (orb s univ v).card = 5 := by
  have := card_orb S.act sub_univ v
  rw [univ_inter, card_T, mem_EP.1 hv, card_plane] at this; omega

theorem free_div (B : Finset V) (hB : ∀ v ∈ B, ∀ x, s x v ∈ B) : 125 ∣ (B ∩ Fr s).card := by
  rw [card_orbits S.act sub_univ (B ∩ Fr s) ?_ 125 ?_]
  · exact dvd_mul_left _ _
  · intro v hv x _; rw [mem_inter, mem_Fr] at *; rw [St_act S.act]; exact ⟨hB v hv.1 x, hv.2⟩
  · intro v hv; exact free_orb S (mem_inter.1 hv).2
theorem EL_div (B : Finset V) (hB : ∀ v ∈ B, ∀ x, s x v ∈ B) (j) : 25 ∣ (B ∩ EL s j).card := by
  rw [card_orbits S.act sub_univ (B ∩ EL s j) ?_ 25 ?_]
  · exact dvd_mul_left _ _
  · intro v hv x _; rw [mem_inter, mem_EL] at *; rw [St_act S.act]; exact ⟨hB v hv.1 x, hv.2⟩
  · intro v hv; exact EL_orb S (mem_inter.1 hv).2
theorem Fr_div : 125 ∣ (Fr s).card := by simpa using free_div S univ (fun _ _ _ => mem_univ _)
theorem EL_div' (j) : 25 ∣ (EL s j).card := by simpa using EL_div S univ (fun _ _ _ => mem_univ _) j

theorem Mv_inv (x : T) : ∀ v ∈ Mv adj s x, ∀ y, s y v ∈ Mv adj s x := by
  intro v hv y
  simp only [Mv, mem_filter, mem_univ, true_and] at *
  rw [act_comm S.act, S.act.adj_iff]; exact hv

/-! ## Values of a₀ and a₁ -/
theorem a0_zero : a0 s 0 = 3250 := by
  rw [← S.card, a0, ← card_univ]; congr 1; ext v; simp [S.act.zero]
theorem a1_zero : a1 adj s 0 = 0 := by
  rw [a1, card_eq_zero]; ext v; simp [S.act.zero, S.moore.irr]
theorem a0_smul (j) (c : ZMod 5) (hc : c ≠ 0) : a0 s (c • pt j) = (Fx s (line j)).card := by
  rw [a0]; congr 1; ext v
  simp only [mem_filter, mem_univ, true_and]
  rw [mem_Fx, line_sub (sub_St S.act v), ← mem_St]
  constructor
  · intro h
    have := (sub_St S.act v).smul c⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  · exact (sub_St S.act v).smul c
theorem a0_pt (j) : a0 s (pt j) = (Fx s (line j)).card := by
  have := a0_smul S j 1 one_ne_zero; rwa [one_smul] at this
theorem a1_smul (j) (c : ZMod 5) (hc : c ≠ 0) : a1 adj s (c • pt j) = a1 adj s (pt j) := by
  have h2 : a1 adj s ((2:ZMod 5) • pt j) = a1 adj s (pt j) := by
    rw [two_smul]; exact a1_double S.moore S.act S.card _
  have h4 : a1 adj s ((4:ZMod 5) • pt j) = a1 adj s (pt j) := by
    have := a1_double S.moore S.act S.card ((2:ZMod 5) • pt j)
    rw [← add_smul, h2] at this
    rw [show (4:ZMod 5) = 2 + 2 by decide]; exact this
  have h3 : a1 adj s ((3:ZMod 5) • pt j) = a1 adj s (pt j) := by
    have := a1_double S.moore S.act S.card ((4:ZMod 5) • pt j)
    rw [← add_smul, h4] at this
    rw [show (3:ZMod 5) = 4 + 4 by decide]; exact this
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by revert c; decide
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hc
  · rw [one_smul]
  · exact h2
  · exact h3
  · exact h4

theorem trace_sub {Q : Finset T} (hQ : Sub Q) : ((15 * Q.card : ℕ) : ℤ) ∣
    25935 + 4 * ∑ j ∈ univ.filter (fun j => pt j ∈ Q), ((a1 adj s (pt j) : ℤ) + 8 * (Fx s (line j)).card - 65) := by
  have := trace_dvd S.moore S.act 7 (by norm_num) (by norm_num) S.card Q hQ.zero (fun x hx y => hQ.iff hx y)
  rw [sum_sub hQ] at this
  · rw [a0_zero S, a1_zero S] at this
    simp only [a0_pt S] at this
    push_cast at this ⊢
    rw [mul_comm] at this; exact this
  · intro j c hc
    simp only [a1_smul S j c hc, a0_smul S j c hc, a0_pt S]

theorem a1_mod (j) : (75:ℤ) ∣ 25935 + 4 * ((a1 adj s (pt j) : ℤ) + 8 * (Fx s (line j)).card - 65) := by
  have := trace_sub S (sub_line j)
  have e : (univ.filter fun j' => pt j' ∈ line j) = {j} := by
    ext j'; simp [pt_mem_line_iff]
  rw [e, sum_singleton, card_line] at this
  exact_mod_cast this

/-! ## The set of planes fixing a pentagon, when no plane fixes 50 points -/
def PP (s : T → V → V) : Finset (Fin 31) := univ.filter fun i => (EP s i).card = 5

theorem line_types (hD : ∀ i, (EP s i).card ≠ 50) (j) :
    (deg (PP s) j = 0 ∧ ((EL s j).card = 0 ∧ (Fx s (line j)).card = 0 ∨ (EL s j).card = 50 ∧ (Fx s (line j)).card = 50)) ∨
    (deg (PP s) j = 1 ∧ (EL s j).card = 0 ∧ (Fx s (line j)).card = 5) ∨
    (deg (PP s) j = 5 ∧ (EL s j).card = 25 ∧ (Fx s (line j)).card = 50) := by
  have h1 := Fx_split S j
  have h2 : ∑ i ∈ univ.filter (fun i => inc i j), (EP s i).card = 5 * deg (PP s) j := by
    rw [deg, PP, filter_filter, card_filter, mul_sum, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rcases EP_card S i with e | e | e
    · simp [e]
    · by_cases hi : inc i j <;> simp [e, hi]
    · exact absurd e (hD i)
  have h3 : deg (PP s) j ≤ 6 := by
    rw [← six j]; refine card_le_card ?_
    intro i hi; rw [mem_filter] at *; exact ⟨mem_univ _, (inc_symm _ _).1 hi.2⟩
  have h4 := EL_div' S j
  have h5 := Fx_card S j
  rw [h2] at h1
  omega

theorem PP_deg (hD : ∀ i, (EP s i).card ≠ 50) (j) : deg (PP s) j = 0 ∨ deg (PP s) j = 1 ∨ deg (PP s) j = 5 := by
  rcases line_types S hD j with h | h | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr h.1)

theorem sum_EP (hD : ∀ i, (EP s i).card ≠ 50) : ∑ i, (EP s i).card = 5 * (PP s).card := by
  rw [PP, card_filter, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases EP_card S i with e | e | e
  · simp [e]
  · simp [e]
  · exact absurd e (hD i)

/-- **Case A** is impossible. -/
theorem case_A' (hD : ∀ i, (EP s i).card ≠ 50) (h1 : (PP s).card = 1) : False := by
  obtain ⟨i, hi⟩ := card_eq_one.1 h1
  obtain ⟨j, hj⟩ := card_pos.1 (show 0 < (univ.filter fun j => inc i j).card by rw [six]; norm_num)
  have hj : inc i j := by simpa using hj
  have hdeg : deg (PP s) j = 1 := by rw [hi, deg, filter_singleton, if_pos hj, card_singleton]
  have hF : (Fx s (line j)).card = 5 := by
    rcases line_types S hD j with h | h | h
    · omega
    · exact h.2.2
    · omega
  have hm := a1_mod S j
  rw [hF] at hm
  have hp := partition S (Mv adj s (pt j))
  have e0 : ∀ i', ((Mv adj s (pt j)) ∩ EP s i').card = 0 := by
    intro i'
    by_cases e : i' = i
    · subst e
      rw [card_eq_zero]; ext v; rw [mem_inter, mem_EP]; simp only [notMem_empty, iff_false]
      rintro ⟨h2, h3⟩
      have : s (pt j) v = v := (mem_St _ _).1 (by rw [h3]; exact (pt_mem_plane _ _).2 hj)
      simp only [Mv, mem_filter, mem_univ, true_and, this] at h2
      exact S.moore.irr _ h2
    · have : i' ∉ PP s := by rw [hi]; simpa using e
      have h0 : (EP s i').card = 0 := by
        rcases EP_card S i' with h | h | h
        · exact h
        · exact absurd (by simp [PP, h]) this
        · exact absurd h (hD i')
      have := card_le_card (inter_subset_right : (Mv adj s (pt j)) ∩ EP s i' ⊆ EP s i'); omega
  simp only [e0, sum_const_zero, add_zero] at hp
  have hd1 : 25 ∣ (Mv adj s (pt j) ∩ Fr s).card := Dvd.dvd.trans (by norm_num) (free_div S _ (Mv_inv S _))
  have hd2 : 25 ∣ ∑ j', (Mv adj s (pt j) ∩ EL s j').card := dvd_sum fun j' _ => EL_div S _ (Mv_inv S _) j'
  have ha : a1 adj s (pt j) = (Mv adj s (pt j)).card := rfl
  rw [ha] at hm
  omega

/-! ## Free neighbours -/
/-- the points of `B` having a neighbour in `A` -/
def Nb (adj : V → V → Prop) [DecidableRel adj] (A B : Finset V) : Finset V := B.filter fun w => ∃ u ∈ A, adj u w

/-- the points of `A` are joined to disjoint sets, if `A` lies in a closed set missing `B` -/
theorem Nb_card {F A B : Finset V} (hF : Closed adj F) (hA : A ⊆ F) (hB : Disjoint B F) (k : ℕ)
    (hk : ∀ u ∈ A, (B.filter (adj u)).card = k) : (Nb adj A B).card = A.card * k := by
  have : Nb adj A B = A.biUnion fun u => B.filter (adj u) := by
    ext w; simp only [Nb, mem_filter, mem_biUnion]
    constructor
    · rintro ⟨h1, u, h2, h3⟩; exact ⟨u, h2, h1, h3⟩
    · rintro ⟨u, h2, h1, h3⟩; exact ⟨h1, u, h2, h3⟩
  rw [this, card_biUnion, sum_const_nat hk]
  intro u hu v hv hne
  change Disjoint _ _
  rw [disjoint_left]; intro w h1 h2
  rw [mem_filter] at h1 h2
  exact hne (outside S.moore hF (disjoint_left.1 hB h1.1) (hA hu) (hA hv) (S.moore.symm _ _ h1.2) (S.moore.symm _ _ h2.2))

theorem nbr_filter (B : Finset V) (u : V) : (univ.filter (adj u)) ∩ B = B.filter (adj u) := by
  ext w; simp [and_comm]

/-- a point with stabiliser a line that fixes 50 points has 50 free neighbours -/
theorem free_nbr_line {j} {u : V} (hu : u ∈ EL s j) (h50 : (Fx s (line j)).card = 50) : ((Fr s).filter (adj u)).card = 50 := by
  have huF : u ∈ Fx s (line j) := mem_Fx.2 (by rw [mem_EL.1 hu])
  obtain ⟨d, hd, h1, h2⟩ := Fx_line_size S j ⟨u, huF⟩
  have hd7 : d = 7 := by rcases hd with rfl | rfl <;> omega
  have h3 := h2 u huF
  have h4 := S.moore.deg u
  have h5 : univ.filter (adj u) = (Fx s (line j)).filter (adj u) ∪ (Fr s).filter (adj u) := by
    ext w; simp only [mem_filter, mem_univ, true_and, mem_union, mem_Fx, mem_Fr]
    constructor
    · intro h
      rcases comparable S h with e | e
      · rw [mem_EL.1 hu] at e; exact Or.inl ⟨e, h⟩
      · rw [mem_EL.1 hu] at e
        by_cases h0 : St s w = {0}
        · exact Or.inr ⟨h0, h⟩
        · left; refine ⟨?_, h⟩
          rcases sub_class (sub_St S.act w) with e' | ⟨j', e'⟩ | ⟨i, e'⟩ | e'
          · exact absurd e' h0
          · have e2 := e
            rw [e'] at e2
            rw [e', eq_of_subset_of_card_le e2 (by rw [card_line, card_line])]
          · rw [e'] at e; have := card_le_card e; rw [card_line, card_plane] at this; omega
          · exact absurd e' (no_fixed S w)
    · rintro (h | h) <;> exact h.2
  rw [h5, card_union_of_disjoint] at h4
  · unfold dg at h3; omega
  · rw [disjoint_left]; intro w h6 h7
    rw [mem_filter, mem_Fx] at h6; rw [mem_filter, mem_Fr] at h7
    rw [h7.1] at h6; have := card_le_card h6.1; rw [card_line, card_singleton] at this; omega

/-- free neighbours of a point whose stabiliser is a plane, all lines of which fix 50 points -/
theorem free_nbr_plane {i} {u : V} (hu : u ∈ EP s i) (h50 : ∀ j, inc i j → (Fx s (line j)).card = 50) (d : ℕ)
    (hd : (EP s i).card = d*d+1) : ((Fr s).filter (adj u)).card + d + 6 * (7 - d) = 57 := by
  have hu' := mem_EP.1 hu
  have huF : u ∈ Fx s (plane i) := by rw [← EP_eq S]; exact hu
  obtain ⟨d', hd', h1, h2⟩ := Fx_plane_size S i ⟨u, huF⟩
  rw [← EP_eq S, hd] at h1
  have hdd : d' = d := by nlinarith [h1, Nat.lt_trichotomy d d', sq_nonneg ((d:ℤ) - d')]
  subst hdd
  have h3 : ((EP s i).filter (adj u)).card = d' := by rw [EP_eq S]; exact h2 u huF
  have hp := partition S (univ.filter (adj u))
  simp only [nbr_filter S] at hp
  rw [S.moore.deg] at hp
  have e1 : ∀ i', i' ≠ i → ((EP s i').filter (adj u)).card = 0 := by
    intro i' hne
    rw [card_eq_zero]; ext w; rw [mem_filter, mem_EP]; simp only [notMem_empty, iff_false]
    rintro ⟨h4, h5⟩
    rcases comparable S h5 with e | e <;> rw [hu', h4] at e
    · exact hne (plane_inj (eq_of_subset_of_card_le e (by rw [card_plane, card_plane])).symm)
    · exact hne (plane_inj (eq_of_subset_of_card_le e (by rw [card_plane, card_plane])))
  rw [sum_eq_single i (fun i' _ h => e1 i' h) (by simp), h3] at hp
  have e2 : ∀ j, ((EL s j).filter (adj u)).card = if inc i j then 7 - d' else 0 := by
    intro j
    split_ifs with hj
    · have hF : u ∈ Fx s (line j) := mem_Fx.2 (by rw [hu']; exact (line_sub_plane _ _).2 hj)
      obtain ⟨d2, hd2, h6, h7⟩ := Fx_line_size S j ⟨u, hF⟩
      have : d2 = 7 := by have := h50 j hj; rcases hd2 with rfl | rfl <;> omega
      subst this
      have h8 := h7 u hF
      have h9 : (Fx s (line j)).filter (adj u) = (EL s j).filter (adj u) ∪ (EP s i).filter (adj u) := by
        ext w; simp only [mem_filter, mem_union, mem_Fx, mem_EL, mem_EP]
        constructor
        · rintro ⟨h10, h11⟩
          rcases comparable S h11 with e | e <;> rw [hu'] at e
          · right; refine ⟨?_, h11⟩
            have : w ∈ EP s i := by rw [EP_eq S, mem_Fx]; exact e
            exact mem_EP.1 this
          · rcases sub_class (sub_St S.act w) with e' | ⟨j', e'⟩ | ⟨i', e'⟩ | e'
            · rw [e'] at h10; have := card_le_card h10; rw [card_line, card_singleton] at this; omega
            · left; rw [e'] at h10 ⊢
              exact ⟨(eq_of_subset_of_card_le h10 (by rw [card_line, card_line])).symm, h11⟩
            · right; rw [e'] at e ⊢
              exact ⟨eq_of_subset_of_card_le e (by rw [card_plane, card_plane]), h11⟩
            · exact absurd e' (no_fixed S w)
        · rintro (⟨h10, h11⟩ | ⟨h10, h11⟩)
          · exact ⟨by rw [h10], h11⟩
          · exact ⟨by rw [h10]; exact (line_sub_plane _ _).2 hj, h11⟩
      unfold dg at h8
      rw [h9, card_union_of_disjoint] at h8
      · omega
      · rw [disjoint_left]; intro w h10 h11
        rw [mem_filter, mem_EL] at h10; rw [mem_filter, mem_EP] at h11
        exact line_ne_plane j i (by rw [← h10.1, h11.1])
    · rw [card_eq_zero]; ext w; rw [mem_filter, mem_EL]; simp only [notMem_empty, iff_false]
      rintro ⟨h4, h5⟩
      rcases comparable S h5 with e | e <;> rw [hu', h4] at e
      · have := card_le_card e; rw [card_line, card_plane] at this; omega
      · exact hj ((line_sub_plane _ _).1 e)
  rw [sum_congr rfl fun j _ => e2 j, ← sum_filter, sum_const, six, smul_eq_mul] at hp
  omega

theorem Fr_disj {Q : Finset T} {x : T} (hx : x ∈ Q) (h0 : x ≠ 0) : Disjoint (Fr s) (Fx s Q) := by
  rw [disjoint_left]; intro v h1 h2
  rw [mem_Fr] at h1; rw [mem_Fx, h1] at h2
  exact h0 (mem_singleton.1 (h2 hx))

/-- **Case B** is impossible. -/
theorem case_B' (hD : ∀ i, (EP s i).card ≠ 50) (h25 : (PP s).card = 25) : False := by
  obtain ⟨j0, h1, h2⟩ := planes_25 (PP s) (PP_deg S hD) h25
  have hEL : ∀ j, j ≠ j0 → (EL s j).card = 25 ∧ (Fx s (line j)).card = 50 := by
    intro j hj
    have := h2 j hj
    rcases line_types S hD j with h | h | h <;> omega
  have htot := total S
  rw [sum_EP S hD, h25, ← add_sum_erase _ _ (mem_univ j0),
    sum_congr rfl fun j hj => (hEL j (ne_of_mem_erase hj)).1, sum_const, card_erase_of_mem (mem_univ _)] at htot
  simp only [card_univ, Fintype.card_fin, smul_eq_mul] at htot
  have hN : ∀ i ∈ PP s, (Nb adj (EP s i) (Fr s)).card = 125 := by
    intro i hi
    have h5 : (EP s i).card = 5 := by simpa [PP] using hi
    have hl : ∀ j, inc i j → (Fx s (line j)).card = 50 := fun j hj => (hEL j (by rintro rfl; exact h1 i hi hj)).2
    obtain ⟨j, hj⟩ := card_pos.1 (show 0 < (univ.filter fun j => inc i j).card by rw [six]; norm_num)
    have hj : inc i j := by simpa using hj
    rw [Nb_card S (closed_Fx S.moore S.act (plane i)) (by rw [EP_eq S]) (Fr_disj S ((pt_mem_plane _ _).2 hj) (pt_ne j)) 25, h5]
    intro u hu
    have := free_nbr_plane S hu hl 2 (by rw [h5]); omega
  have hdis : ∀ i ∈ PP s, ∀ i' ∈ PP s, i ≠ i' → Disjoint (Nb adj (EP s i) (Fr s)) (Nb adj (EP s i') (Fr s)) := by
    intro i _ i' _ hne
    rw [disjoint_left]; intro w h3 h4
    simp only [Nb, mem_filter] at h3 h4
    obtain ⟨hw, u, hu, hw1⟩ := h3
    obtain ⟨-, u', hu', hw2⟩ := h4
    obtain ⟨j, h5, h6⟩ := common_line hne
    have := outside S.moore (closed_Fx S.moore S.act (line j))
      (disjoint_left.1 (Fr_disj S (pt_mem_line j) (pt_ne j)) hw)
      (mem_Fx.2 (by rw [mem_EP.1 hu]; exact (line_sub_plane _ _).2 h5))
      (mem_Fx.2 (by rw [mem_EP.1 hu']; exact (line_sub_plane _ _).2 h6)) (S.moore.symm _ _ hw1) (S.moore.symm _ _ hw2)
    subst this
    exact hne (plane_inj (by rw [← mem_EP.1 hu, mem_EP.1 hu']))
  have hle : ((PP s).biUnion fun i => Nb adj (EP s i) (Fr s)).card ≤ (Fr s).card := by
    refine card_le_card ?_
    intro w hw; obtain ⟨i, -, hw⟩ := mem_biUnion.1 hw; exact (mem_filter.1 hw).1
  rw [card_biUnion hdis, sum_congr rfl hN, sum_const, h25] at hle
  simp only [smul_eq_mul] at hle
  omega
end
end Moore57
