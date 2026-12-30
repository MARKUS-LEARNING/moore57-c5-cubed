import Moore.Count
import FourRow.Main
/-! # From the graph to the four-row lemma; case C -/
set_option linter.all false
set_option linter.deprecated false
namespace Moore57
open Finset

theorem plane_split {i j j' : Fin 31} (h1 : inc i j) (h2 : inc i j') (hne : j ≠ j') {x : T} (hx : x ∈ plane i) :
    ∃ p ∈ line j, ∃ q ∈ line j', x = p + q := by
  by_cases h0 : x = 0
  · exact ⟨0, (sub_line j).zero, 0, (sub_line j').zero, by rw [h0, add_zero]⟩
  obtain ⟨l, hl, hli⟩ := on_line' (sub_plane i) h0 hx
  obtain ⟨a, b, e⟩ := span_aux i j h1 j' h2 hne l ((pt_mem_plane _ _).1 hli)
  simp only [line, mem_filter, mem_univ, true_and] at hl
  obtain ⟨c, rfl⟩ := hl
  refine ⟨(c*a) • pt j, (sub_line j).smul _ (pt_mem_line j), (c*b) • pt j', (sub_line j').smul _ (pt_mem_line j'), ?_⟩
  rw [e, smul_add, smul_smul, smul_smul]

theorem mem_plane {i : Fin 31} {x : T} : x ∈ plane i ↔ dot (pt i) x = 0 := by simp [plane]
theorem dot_neg (a x : T) : dot a (-x) = - dot a x := by
  have := dot_smul a x (-1); simpa using this

attribute [local irreducible] line plane

section
variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {s : T → V → V}
variable (S : Sys adj s)
include S

/-- two points with unrelated stabilisers have a free common neighbour -/
theorem common_free {u u' : V} (h1 : ¬ St s u ⊆ St s u') (h2 : ¬ St s u' ⊆ St s u)
    (h3 : ∀ x ∈ St s u, x ∈ St s u' → x = 0) (h4 : ∀ c, St s u ⊆ St s c → St s u' ⊆ St s c → False) :
    ∃ w ∈ Fr s, adj u w ∧ adj u' w := by
  have hna : ¬ adj u u' := fun h => (comparable S h).elim h1 h2
  have hne : u ≠ u' := by rintro rfl; exact h1 (Subset.refl _)
  obtain ⟨c, ⟨hc1, hc2⟩, -⟩ := S.moore.uniq u u' hne hna
  refine ⟨c, ?_, hc1, hc2⟩
  rw [mem_Fr]
  have key : St s c ⊆ St s u ∧ St s c ⊆ St s u' := by
    rcases comparable S hc1 with a | a <;> rcases comparable S hc2 with b | b
    · exact absurd (h4 c a b) id
    · exact absurd (a.trans b) h1
    · exact absurd (b.trans a) h2
    · exact ⟨a, b⟩
  ext x; rw [mem_singleton]
  exact ⟨fun hx => h3 x (key.1 hx) (key.2 hx), by rintro rfl; exact (sub_St S.act c).zero⟩

theorem lines_common {i j j'} (hK : (EP s i).card = 0) (h1 : inc i j) (h2 : inc i j') (hne : j ≠ j') {u u' : V}
    (hu : u ∈ EL s j) (hu' : u' ∈ EL s j') : ∃ w ∈ Fr s, adj u w ∧ adj u' w := by
  rw [mem_EL] at hu hu'
  apply common_free S
  · rw [hu, hu']; intro h; exact hne (line_inj _ _ (h (pt_mem_line j)))
  · rw [hu, hu']; intro h; exact hne (line_inj _ _ (h (pt_mem_line j'))).symm
  · rw [hu, hu']; intro x hx hx'
    by_contra h0
    obtain ⟨l, -, h4⟩ := on_line' (sub_inter (sub_line j) (sub_line j')) h0 (mem_inter.2 ⟨hx, hx'⟩)
    rw [mem_inter] at h4
    exact hne (by rw [← line_inj _ _ h4.1, line_inj _ _ h4.2])
  · rw [hu, hu']; intro c h3 h4
    have := span_plane (sub_St S.act c) h1 h2 hne (h3 (pt_mem_line j)) (h4 (pt_mem_line j'))
    have : c ∈ EP s i := by rw [EP_eq S, mem_Fx]; exact this
    rw [card_eq_zero.1 hK] at this; exact notMem_empty _ this

/-- if all points of `A` and `A'` have free common neighbours, there are `|A||A'|` of these -/
theorem pair_count {F F' A A' : Finset V} (hF : Closed adj F) (hF' : Closed adj F') (hA : A ⊆ F) (hA' : A' ⊆ F')
    (hd : Disjoint (Fr s) F) (hd' : Disjoint (Fr s) F') (hne : ∀ u ∈ A, ∀ u' ∈ A', u ≠ u')
    (h : ∀ u ∈ A, ∀ u' ∈ A', ∃ w ∈ Fr s, adj u w ∧ adj u' w) :
    (Nb adj A (Fr s) ∩ Nb adj A' (Fr s)).card = A.card * A'.card := by
  rw [← card_product]
  symm
  refine card_bij (fun p hp => (h p.1 (mem_product.1 hp).1 p.2 (mem_product.1 hp).2).choose) ?_ ?_ ?_
  · intro p hp
    have := (h p.1 (mem_product.1 hp).1 p.2 (mem_product.1 hp).2).choose_spec
    simp only [Nb, mem_inter, mem_filter]
    exact ⟨⟨this.1, p.1, (mem_product.1 hp).1, this.2.1⟩, ⟨this.1, p.2, (mem_product.1 hp).2, this.2.2⟩⟩
  · intro p hp q hq e
    have h1 := (h p.1 (mem_product.1 hp).1 p.2 (mem_product.1 hp).2).choose_spec
    have h2 := (h q.1 (mem_product.1 hq).1 q.2 (mem_product.1 hq).2).choose_spec
    rw [← e] at h2
    rw [mem_product] at hp hq
    ext
    · exact outside S.moore hF (disjoint_left.1 hd h1.1) (hA hp.1) (hA hq.1) (S.moore.symm _ _ h1.2.1) (S.moore.symm _ _ h2.2.1)
    · exact outside S.moore hF' (disjoint_left.1 hd' h1.1) (hA' hp.2) (hA' hq.2) (S.moore.symm _ _ h1.2.2) (S.moore.symm _ _ h2.2.2)
  · intro w hw
    simp only [Nb, mem_inter, mem_filter] at hw
    obtain ⟨⟨h1, u, hu, h2⟩, -, u', hu', h3⟩ := hw
    refine ⟨(u, u'), mem_product.2 ⟨hu, hu'⟩, ?_⟩
    have := (h u hu u' hu').choose_spec
    exact no4 S.moore (hne u hu u' hu') this.2.1 this.2.2 h2 h3

theorem EL_sub_Fx (j) : EL s j ⊆ Fx s (line j) := fun v hv => mem_Fx.2 (by rw [mem_EL.1 hv])
theorem Fx_of_EL {j} (h : (EL s j).card = 50) : (Fx s (line j)).card = 50 := by
  have := card_le_card (EL_sub_Fx S j); have := Fx_card S j; omega

theorem Fr_disj_line (j) : Disjoint (Fr s) (Fx s (line j)) := Fr_disj S (pt_mem_line j) (pt_ne j)

theorem Nb_line {j} (h : (EL s j).card = 50) {A : Finset V} (hA : A ⊆ EL s j) : (Nb adj A (Fr s)).card = A.card * 50 :=
  Nb_card S (closed_Fx S.moore S.act (line j)) (hA.trans (EL_sub_Fx S j)) (Fr_disj_line S j) 50
    fun u hu => free_nbr_line S (hA hu) (Fx_of_EL S h)

/-- 50 points with stabiliser `line j` form two orbits -/
theorem two_orbits {j} (h : (EL s j).card = 50) : ∃ b : Bool → V, (∀ a, b a ∈ EL s j) ∧
    (∀ v ∈ EL s j, ∃ a, v ∈ orb s univ (b a)) ∧ Disjoint (orb s univ (b false)) (orb s univ (b true)) := by
  obtain ⟨b0, h0⟩ := card_pos.1 (show 0 < (EL s j).card by omega)
  have hsub : ∀ b ∈ EL s j, orb s univ b ⊆ EL s j := by
    intro b hb w hw; obtain ⟨x, -, rfl⟩ := mem_image.1 hw
    rw [mem_EL] at *; rw [St_act S.act]; exact hb
  obtain ⟨b1, h1⟩ := card_pos.1 (show 0 < (EL s j \ orb s univ b0).card by
    have := le_card_sdiff (orb s univ b0) (EL s j); rw [EL_orb S h0] at this; omega)
  rw [mem_sdiff] at h1
  have hd : Disjoint (orb s univ b0) (orb s univ b1) := by
    rw [disjoint_left]; intro a ha hb
    apply h1.2
    rw [← orb_eq S.act sub_univ ha, orb_eq S.act sub_univ hb]; exact self_mem_orb S.act sub_univ b1
  have hu : orb s univ b0 ∪ orb s univ b1 = EL s j := by
    refine eq_of_subset_of_card_le (union_subset (hsub _ h0) (hsub _ h1.1)) ?_
    rw [card_union_of_disjoint hd, EL_orb S h0, EL_orb S h1.1, h]
  refine ⟨fun a => if a then b1 else b0, ?_, ?_, ?_⟩
  · intro a; cases a
    · simpa using h0
    · simpa using h1.1
  · intro v hv; rw [← hu, mem_union] at hv
    rcases hv with hv | hv
    · exact ⟨false, by simpa using hv⟩
    · exact ⟨true, by simpa using hv⟩
  · simpa using hd

/-- **Four lines.** A plane that fixes nothing cannot contain four lines each being the stabiliser of 50 points. -/
theorem four_lines {i : Fin 31} (hK : (EP s i).card = 0) (js : Fin 4 → Fin 31) (hinj : Function.Injective js)
    (hinc : ∀ k, inc i (js k)) (h50 : ∀ k, (EL s (js k)).card = 50) : False := by
  let N := Nb adj (EL s (js 0)) (Fr s)
  have hNc : ∀ k, (Nb adj (EL s (js k)) (Fr s)).card = 2500 := fun k => by
    rw [Nb_line S (h50 k) (Subset.refl _), h50 k]
  have hNsub : ∀ k, N ⊆ Nb adj (EL s (js k)) (Fr s) := by
    intro k
    by_cases hk : k = 0
    · subst hk; exact Subset.refl _
    have hne : js 0 ≠ js k := fun e => hk (hinj e).symm
    have := pair_count S (closed_Fx S.moore S.act _) (closed_Fx S.moore S.act _) (EL_sub_Fx S (js 0)) (EL_sub_Fx S (js k))
      (Fr_disj_line S _) (Fr_disj_line S _)
      (fun u hu u' hu' e => hne (line_inj' (by rw [← mem_EL.1 hu, ← mem_EL.1 hu', e])))
      (fun u hu u' hu' => lines_common S hK (hinc 0) (hinc k) hne hu hu')
    rw [h50, h50] at this
    have e := eq_of_subset_of_card_le (inter_subset_left : N ∩ Nb adj (EL s (js k)) (Fr s) ⊆ N) (by
      rw [this]; exact (hNc 0).le)
    rw [← e]; exact inter_subset_right
  -- the 20 columns
  have hNinv : ∀ v ∈ N, ∀ x ∈ (univ : Finset T), s x v ∈ N := by
    intro v hv x _
    simp only [N, Nb, mem_filter] at *
    obtain ⟨h1, u, hu, h2⟩ := hv
    exact ⟨by rw [mem_Fr, St_act S.act]; exact mem_Fr.1 h1, s x u, by rw [mem_EL, St_act S.act]; exact mem_EL.1 hu,
      (S.act.adj_iff x _ _).2 h2⟩
  have hcol := card_orbits S.act sub_univ N hNinv 125 (fun v hv => free_orb S (mem_filter.1 hv).1)
  rw [hNc 0] at hcol
  have hcol : (N.image (orb s univ)).card = 20 := by omega
  let e := (N.image (orb s univ)).equivFinOfCardEq hcol
  have hrep : ∀ c : Fin 20, ∃ w ∈ N, orb s univ w = (e.symm c).1 := fun c => mem_image.1 (e.symm c).2
  choose w hwN hwo using hrep
  have hwinj : ∀ c c', w c' ∈ orb s univ (w c) → c = c' := by
    intro c c' h
    have := orb_eq S.act sub_univ h
    rw [hwo, hwo] at this
    exact (e.symm.injective (Subtype.ext this)).symm
  choose b hb1 hb2 hb3 using fun k => two_orbits S (h50 k)
  have hentry : ∀ k c, ∃ (a : Bool) (g : T), adj (s g (b k a)) (w c) := by
    intro k c
    obtain ⟨-, u, hu, h1⟩ := mem_filter.1 (hNsub k (hwN c))
    obtain ⟨a, ha⟩ := hb2 k u hu
    obtain ⟨g, -, rfl⟩ := mem_image.1 ha
    exact ⟨a, g, h1⟩
  choose a g hag using hentry
  refine FourRow.four_row (fun k c => (a k c, dot (pt i) (g k c))) ?_
  intro k k' hkk c c' heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨e1, e2, e3⟩ := heq
  have hne : js k ≠ js k' := fun e => (ne_of_lt hkk) (hinj e)
  have hx : (g k c' - g k c) - (g k' c' - g k' c) ∈ plane i := by
    rw [mem_plane]; simp only [sub_eq_add_neg, dot_add, dot_neg, neg_add, neg_neg]
    linear_combination e3
  obtain ⟨p, hp, q, hq, hpq⟩ := plane_split (hinc k) (hinc k') hne hx
  have h1 := hag k c
  have h2 := hag k' c
  have h3 := hag k c'
  have h4 := hag k' c'
  rw [← e1] at h3; rw [← e2] at h4
  let t := (g k c' - g k c) - p
  have ht : t = (g k' c' - g k' c) + q := by
    simp only [t]; rw [sub_eq_iff_eq_add] at hpq ⊢; rw [hpq]; abel
  have m1 : s t (s (g k c) (b k (a k c))) = s (g k c') (b k (a k c)) := by
    rw [← S.act.add]
    have : t + g k c = g k c' + -p := by simp only [t]; abel
    rw [this, S.act.add]; congr 1
    have := hb1 k (a k c)
    exact (mem_St _ _).1 (by rw [mem_EL.1 this]; exact (sub_line _).neg hp)
  have m2 : s t (s (g k' c) (b k' (a k' c))) = s (g k' c') (b k' (a k' c)) := by
    rw [← S.act.add]
    have : t + g k' c = g k' c' + q := by rw [ht]; abel
    rw [this, S.act.add]; congr 1
    have := hb1 k' (a k' c)
    exact (mem_St _ _).1 (by rw [mem_EL.1 this]; exact hq)
  have n1 := (S.act.adj_iff t _ _).2 h1
  have n2 := (S.act.adj_iff t _ _).2 h2
  rw [m1] at n1; rw [m2] at n2
  have hdiff : s (g k c') (b k (a k c)) ≠ s (g k' c') (b k' (a k' c)) := by
    intro e
    have := congrArg (St s) e
    rw [St_act S.act, St_act S.act, mem_EL.1 (hb1 _ _), mem_EL.1 (hb1 _ _)] at this
    exact hne (line_inj' this)
  have := no4 S.moore hdiff n1 n2 h3 h4
  apply hwinj
  rw [← this]; exact mem_image.2 ⟨t, mem_univ _, rfl⟩

theorem four_lines' {i : Fin 31} (hK : (EP s i).card = 0) (H : Finset (Fin 31)) (hH : ∀ j ∈ H, inc i j ∧ (EL s j).card = 50)
    (h4 : 4 ≤ H.card) : False := by
  obtain ⟨H', hs, hc⟩ := exists_subset_card_eq h4
  let e := (H'.equivFinOfCardEq hc).symm
  exact four_lines S hK (fun k => (e k).1) (fun a b h => e.injective (Subtype.ext h))
    (fun k => (hH _ (hs (e k).2)).1) (fun k => (hH _ (hs (e k).2)).2)

/-- **Case C** is impossible. -/
theorem case_C' (hD : ∀ i, (EP s i).card ≠ 50) (h5 : (PP s).card = 5) : False := by
  obtain ⟨j0, h1, h2⟩ := planes_five (PP s) (PP_deg S hD) h5
  have hj0 : deg (PP s) j0 = 5 := by
    rw [← h5, deg]; congr 1; exact filter_true_of_mem h1
  have hEL0 : (EL s j0).card = 25 := by rcases line_types S hD j0 with h | h | h <;> omega
  let H := univ.filter fun j => (EL s j).card = 50
  have hEL : ∀ j, j ≠ j0 → (EL s j).card = if (EL s j).card = 50 then 50 else 0 := by
    intro j hj
    have := h2 j hj
    rcases line_types S hD j with h | h | h <;> split_ifs <;> omega
  have hsum : ∑ j, (EL s j).card = 25 + 50 * H.card := by
    have : ∀ j, (EL s j).card = (if j = j0 then 25 else 0) + 50 * (if (EL s j).card = 50 then 1 else 0) := by
      intro j
      by_cases hj : j = j0
      · subst hj; simp [hEL0]
      · have := hEL j hj; simp only [hj, if_false, zero_add]; split_ifs at * <;> omega
    rw [sum_congr rfl fun j _ => this j, sum_add_distrib, ← mul_sum, ← card_filter]; simp [H]
  have htot := total S
  rw [sum_EP S hD, h5, hsum] at htot
  have hdiv := Fr_div S
  have hh : 4 ≤ H.card := by omega
  -- the sixth plane
  have h6 : ((univ.filter fun i => inc i j0) \ PP s).card = 1 := by
    have : PP s ⊆ univ.filter fun i => inc i j0 := fun i hi => by simpa using h1 i hi
    rw [card_sdiff_of_subset this, h5]
    have : (univ.filter fun i => inc i j0) = univ.filter fun i => inc j0 i := by
      ext i; simp [inc_symm i j0]
    rw [this, six]
  obtain ⟨K, hK⟩ := card_eq_one.1 h6
  have hKm : ∀ i, inc i j0 → i ∉ PP s → i = K := by
    intro i h3 h4
    have : i ∈ (univ.filter fun i => inc i j0) \ PP s := by rw [mem_sdiff]; exact ⟨by simpa using h3, h4⟩
    rw [hK] at this; exact mem_singleton.1 this
  have hKP : K ∉ PP s := by
    have : K ∈ (univ.filter fun i => inc i j0) \ PP s := by rw [hK]; exact mem_singleton_self _
    exact (mem_sdiff.1 this).2
  have hK0 : (EP s K).card = 0 := by
    rcases EP_card S K with h | h | h
    · exact h
    · exact absurd (by simp [PP, h]) hKP
    · exact absurd h (hD K)
  refine four_lines' S hK0 H ?_ hh
  intro j hj
  have hj : (EL s j).card = 50 := by simpa [H] using hj
  refine ⟨?_, hj⟩
  have hne : j ≠ j0 := by rintro rfl; omega
  obtain ⟨i, h3, h4⟩ := common_plane hne
  have : i ∉ PP s := by
    intro hi
    have h7 : deg (PP s) j = 0 := by rcases line_types S hD j with h | h | h <;> omega
    rw [deg, card_eq_zero] at h7
    have : i ∈ (PP s).filter fun i => inc i j := mem_filter.2 ⟨hi, h3⟩
    rw [h7] at this; exact notMem_empty _ this
  rw [← hKm i h4 this]; exact h3
end
end Moore57
