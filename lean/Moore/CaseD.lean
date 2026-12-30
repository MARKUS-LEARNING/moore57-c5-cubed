import Moore.Four
/-! # Case D: some plane fixes 50 points -/
set_option linter.all false
set_option linter.deprecated false
namespace Moore57
open Finset
attribute [local irreducible] line plane
section
variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {s : T → V → V}

/-- inclusion–exclusion for "in none or in all of three sets" -/
theorem incl_excl (N P1 P2 P3 : Finset V) (h1 : P1 ⊆ N) (h2 : P2 ⊆ N) (h3 : P3 ⊆ N) :
    (N.filter fun w => (w ∈ P1 ∧ w ∈ P2 ∧ w ∈ P3) ∨ (w ∉ P1 ∧ w ∉ P2 ∧ w ∉ P3)).card + P1.card + P2.card + P3.card
      = N.card + (P1 ∩ P2).card + (P1 ∩ P3).card + (P2 ∩ P3).card := by
  have e : ∀ P : Finset V, P ⊆ N → P.card = ∑ w ∈ N, if w ∈ P then 1 else 0 := by
    intro P hP; rw [← card_filter]; congr 1; ext w; rw [mem_filter]; exact ⟨fun h => ⟨hP h, h⟩, fun h => h.2⟩
  rw [e P1 h1, e P2 h2, e P3 h3, e (P1 ∩ P2) (inter_subset_left.trans h1), e (P1 ∩ P3) (inter_subset_left.trans h1),
    e (P2 ∩ P3) (inter_subset_left.trans h2), card_filter, card_eq_sum_ones N]
  simp only [← sum_add_distrib, mem_inter]
  refine sum_congr rfl fun w _ => ?_
  by_cases a : w ∈ P1 <;> by_cases b : w ∈ P2 <;> by_cases c : w ∈ P3 <;> simp [a, b, c]

variable (S : Sys adj s)
include S

theorem case_D' {i : Fin 31} (h50 : (EP s i).card = 50) : False := by
  -- lines in the plane `i` fix the same 50 points; other planes fix nothing
  have hin : ∀ j, inc i j → (EL s j).card = 0 ∧ (Fx s (line j)).card = 50 ∧ ∀ i', i' ≠ i → inc i' j → (EP s i').card = 0 := by
    intro j hj
    have h1 := Fx_split S j
    have h2 := Fx_card S j
    have hi : i ∈ univ.filter fun i => inc i j := by simpa using hj
    rw [← add_sum_erase _ _ hi, h50] at h1
    refine ⟨by omega, by omega, fun i' hne hi' => ?_⟩
    have : ∑ x ∈ (univ.filter fun i => inc i j).erase i, (EP s x).card = 0 := by omega
    exact sum_eq_zero_iff.1 this i' (mem_erase.2 ⟨hne, by simpa using hi'⟩)
  have hEP : ∀ i', i' ≠ i → (EP s i').card = 0 := by
    intro i' hne
    obtain ⟨j, h1, h2⟩ := common_line hne
    exact (hin j h2).2.2 i' hne h1
  have hEL : ∀ j, (EL s j).card = 50 * if (EL s j).card = 50 then 1 else 0 := by
    intro j
    by_cases hj : inc i j
    · rw [(hin j hj).1]; simp
    · have h1 := Fx_split S j
      rw [sum_eq_zero fun i' hi' => hEP i' (by rintro rfl; exact hj (mem_filter.1 hi').2)] at h1
      have h2 := Fx_card S j
      have h3 := EL_div' S j
      split_ifs <;> omega
  let H := univ.filter fun j => (EL s j).card = 50
  have htot := total S
  rw [sum_eq_single i (fun i' _ h => hEP i' h) (by simp), h50, sum_congr rfl fun j _ => hEL j, ← mul_sum, ← card_filter] at htot
  have hdiv := Fr_div S
  have hh : 2 < H.card := by
    change 2 < (univ.filter fun j => (EL s j).card = 50).card; omega
  obtain ⟨j1, j2, j3, m1, m2, m3, n12, n13, n23⟩ := two_lt_card_iff.1 hh
  have mH : ∀ j ∈ H, (EL s j).card = 50 := fun j hj => by simpa [H] using hj
  have hni : ∀ j ∈ H, ¬ inc i j := by
    intro j hj h; have := mH j hj; rw [(hin j h).1] at this; omega
  -- Y and its free neighbours
  have hil : ∃ j, inc i j := by
    obtain ⟨j, hj⟩ := card_pos.1 (show 0 < (univ.filter fun j => inc i j).card by rw [six]; norm_num)
    exact ⟨j, by simpa using hj⟩
  obtain ⟨l, hl⟩ := hil
  have hFY : Disjoint (Fr s) (Fx s (plane i)) := Fr_disj S ((pt_mem_plane _ _).2 hl) (pt_ne l)
  have hYF : EP s i ⊆ Fx s (plane i) := by rw [EP_eq S]
  have hdegY : ∀ u ∈ EP s i, ((Fr s).filter (adj u)).card = 50 := by
    intro u hu; have := free_nbr_plane S hu (fun j hj => (hin j hj).2.1) 7 (by rw [h50]); omega
  let N := Nb adj (EP s i) (Fr s)
  have hN : N.card = 2500 := by
    rw [Nb_card S (closed_Fx S.moore S.act _) hYF hFY 50 hdegY, h50]
  have hcf : ∀ j ∈ H, ∀ u ∈ EP s i, ∀ u' ∈ EL s j, ∃ w ∈ Fr s, adj u w ∧ adj u' w := by
    intro j hj u hu u' hu'
    rw [mem_EP] at hu; rw [mem_EL] at hu'
    have hnj : pt j ∉ plane i := fun h => hni j hj ((pt_mem_plane _ _).1 h)
    apply common_free S
    · rw [hu, hu']; intro h; have := card_le_card h; rw [card_line, card_plane] at this; omega
    · rw [hu, hu']; intro h; exact hnj (h (pt_mem_line j))
    · rw [hu, hu']; intro x h1 h2
      by_contra h0
      obtain ⟨j', -, h4⟩ := on_line' (sub_inter (sub_plane i) (sub_line j)) h0 (mem_inter.2 ⟨h1, h2⟩)
      rw [mem_inter] at h4
      rw [line_inj _ _ h4.2] at h4; exact hnj h4.1
    · rw [hu, hu']; intro c h1 h2
      exact no_fixed S c (plane_out (sub_St S.act c) h1 (h2 (pt_mem_line j)) hnj)
  have hneY : ∀ j, ∀ u ∈ EP s i, ∀ u' ∈ EL s j, u ≠ u' := by
    intro j u hu u' hu' e
    exact line_ne_plane j i (by rw [← mem_EL.1 hu', ← mem_EP.1 hu, e])
  have hpY : ∀ j ∈ H, ∀ A ⊆ EP s i, ∀ A' ⊆ EL s j, (Nb adj A (Fr s) ∩ Nb adj A' (Fr s)).card = A.card * A'.card := by
    intro j hj A hA A' hA'
    exact pair_count S (closed_Fx S.moore S.act _) (closed_Fx S.moore S.act _) (hA.trans hYF) (hA'.trans (EL_sub_Fx S j))
      hFY (Fr_disj_line S j) (fun u hu u' hu' => hneY j u (hA hu) u' (hA' hu')) (fun u hu u' hu' => hcf j hj u (hA hu) u' (hA' hu'))
  have hNj : ∀ j ∈ H, Nb adj (EL s j) (Fr s) = N := by
    intro j hj
    have h1 := hpY j hj _ (Subset.refl _) _ (Subset.refl _)
    rw [h50, mH j hj] at h1
    have h2 : (Nb adj (EL s j) (Fr s)).card = 2500 := by rw [Nb_line S (mH j hj) (Subset.refl _), mH j hj]
    rw [← eq_of_subset_of_card_le (inter_subset_left : N ∩ Nb adj (EL s j) (Fr s) ⊆ N) (by rw [h1, hN])]
    exact (eq_of_subset_of_card_le inter_subset_right (by rw [h1, h2])).symm
  -- the two sides of each line
  have hsides : ∀ j ∈ H, ∃ O : Finset V, O ⊆ EL s j ∧ O.card = 25 ∧ ∀ v ∈ O, ∀ x, s x v ∈ O := by
    intro j hj
    obtain ⟨b, h1, -, -⟩ := two_orbits S (mH j hj)
    refine ⟨orb s univ (b true), ?_, EL_orb S (h1 true), ?_⟩
    · intro w hw; obtain ⟨x, -, rfl⟩ := mem_image.1 hw
      rw [mem_EL, St_act S.act]; exact mem_EL.1 (h1 true)
    · intro v hv x
      rw [← orb_eq S.act sub_univ hv]; exact mem_image.2 ⟨x, mem_univ _, rfl⟩
  have hP : ∀ j ∈ H, ∀ O ⊆ EL s j, Nb adj O (Fr s) ⊆ N := by
    intro j hj O hO w hw
    rw [← hNj j hj]
    simp only [Nb, mem_filter] at *
    obtain ⟨h1, u, hu, h2⟩ := hw; exact ⟨h1, u, hO hu, h2⟩
  have hPP : ∀ j ∈ H, ∀ j' ∈ H, j ≠ j' → ∀ O ⊆ EL s j, ∀ O' ⊆ EL s j', O.card = 25 → O'.card = 25 →
      (Nb adj O (Fr s) ∩ Nb adj O' (Fr s)).card = 625 := by
    intro j hj j' hj' hne O hO O' hO' c c'
    obtain ⟨K, h1, h2⟩ := common_plane hne
    have hK : (EP s K).card = 0 := hEP K (by rintro rfl; exact hni j hj h1)
    rw [pair_count S (closed_Fx S.moore S.act _) (closed_Fx S.moore S.act _) (hO.trans (EL_sub_Fx S j)) (hO'.trans (EL_sub_Fx S j'))
      (Fr_disj_line S j) (Fr_disj_line S j')
      (fun u hu u' hu' e => hne (line_inj' (by rw [← mem_EL.1 (hO hu), ← mem_EL.1 (hO' hu'), e])))
      (fun u hu u' hu' => lines_common S hK h1 h2 hne (hO hu) (hO' hu')), c, c']
  obtain ⟨O1, a1, b1, c1⟩ := hsides j1 m1
  obtain ⟨O2, a2, b2, c2⟩ := hsides j2 m2
  obtain ⟨O3, a3, b3, c3⟩ := hsides j3 m3
  have hie := incl_excl N _ _ _ (hP j1 m1 O1 a1) (hP j2 m2 O2 a2) (hP j3 m3 O3 a3)
  rw [hPP j1 m1 j2 m2 n12 O1 a1 O2 a2 b1 b2, hPP j1 m1 j3 m3 n13 O1 a1 O3 a3 b1 b3, hPP j2 m2 j3 m3 n23 O2 a2 O3 a3 b2 b3,
    Nb_line S (mH _ m1) a1, Nb_line S (mH _ m2) a2, Nb_line S (mH _ m3) a3, b1, b2, b3, hN] at hie
  -- the free neighbours of `u` on one side of `j` form one orbit of the plane
  have hside : ∀ j ∈ H, ∀ O ⊆ EL s j, O.card = 25 → (∀ v ∈ O, ∀ x, s x v ∈ O) → ∀ u ∈ EP s i, ∀ w ∈ Fr s, ∀ w' ∈ Fr s,
      adj u w → adj u w' → w ∈ Nb adj O (Fr s) → (w' ∈ Nb adj O (Fr s) ↔ w' ∈ orb s (plane i) w) := by
    intro j hj O hO hc hinv u hu w hw w' hw' h1 h2 h3
    have hB := hpY j hj {u} (singleton_subset_iff.2 hu) O hO
    rw [card_singleton, one_mul, hc] at hB
    have hsub : orb s (plane i) w ⊆ Nb adj {u} (Fr s) ∩ Nb adj O (Fr s) := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      have hzF : s x w ∈ Fr s := by rw [mem_Fr, St_act S.act]; exact mem_Fr.1 hw
      simp only [Nb, mem_inter, mem_filter, mem_singleton] at h3 ⊢
      obtain ⟨-, v, hv, h4⟩ := h3
      exact ⟨⟨hzF, u, rfl, nbr_inv S (by rw [mem_EP.1 hu]; exact hx) h1⟩, hzF, s x v, hinv v hv x, (S.act.adj_iff x _ _).2 h4⟩
    have hco := card_orb S.act (sub_plane i) w
    have : plane i ∩ St s w = {0} := by
      rw [mem_Fr.1 hw]; ext x; rw [mem_inter, mem_singleton]
      exact ⟨fun h => h.2, by rintro rfl; exact ⟨(sub_plane i).zero, rfl⟩⟩
    rw [this, card_singleton, mul_one, card_plane] at hco
    have heq := eq_of_subset_of_card_le hsub (by rw [hB, hco])
    rw [heq, mem_inter]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    simp only [Nb, mem_filter, mem_singleton]; exact ⟨hw', u, rfl, h2⟩
  have hside' : ∀ j ∈ H, ∀ O ⊆ EL s j, O.card = 25 → (∀ v ∈ O, ∀ x, s x v ∈ O) → ∀ u ∈ EP s i, ∀ w ∈ Fr s, ∀ w' ∈ Fr s,
      adj u w → adj u w' → w ∉ Nb adj O (Fr s) → (w' ∉ Nb adj O (Fr s) ↔ w' ∈ orb s (plane i) w) := by
    intro j hj O hO hc hinv u hu w hw w' hw' h1 h2 h3
    -- use the other side
    let O' := EL s j \ O
    have hO' : O' ⊆ EL s j := sdiff_subset
    have hc' : O'.card = 25 := by rw [card_sdiff_of_subset hO, mH j hj, hc]
    have hinv' : ∀ v ∈ O', ∀ x, s x v ∈ O' := by
      intro v hv x
      rw [mem_sdiff] at *
      refine ⟨by rw [mem_EL, St_act S.act]; exact mem_EL.1 hv.1, fun h => hv.2 ?_⟩
      have := hinv _ h (-x); rwa [act_inv S.act] at this
    have hor : ∀ z ∈ Fr s, adj u z → (z ∉ Nb adj O (Fr s) ↔ z ∈ Nb adj O' (Fr s)) := by
      intro z hz h4
      have hzN : z ∈ Nb adj (EL s j) (Fr s) := by
        rw [hNj j hj]; exact mem_filter.2 ⟨hz, u, hu, h4⟩
      obtain ⟨-, v, hv, h5⟩ := mem_filter.1 hzN
      constructor
      · intro h; refine mem_filter.2 ⟨hz, v, mem_sdiff.2 ⟨hv, fun h6 => h (mem_filter.2 ⟨hz, v, h6, h5⟩)⟩, h5⟩
      · intro h h6
        obtain ⟨-, v1, hv1, h7⟩ := mem_filter.1 h
        obtain ⟨-, v2, hv2, h8⟩ := mem_filter.1 h6
        have := outside S.moore (closed_Fx S.moore S.act _) (disjoint_left.1 (Fr_disj_line S j) hz)
          (EL_sub_Fx S j (hO' hv1)) (EL_sub_Fx S j (hO hv2)) (S.moore.symm _ _ h7) (S.moore.symm _ _ h8)
        subst this; exact (mem_sdiff.1 hv1).2 hv2
    rw [hor w' hw' h2]
    exact hside j hj O' hO' hc' hinv' u hu w hw w' hw' h1 h2 ((hor w hw h1).1 h3)
  -- the set of points with equal signs is a union of neighbourhoods of points of Y
  let Z := N.filter fun w => (w ∈ Nb adj O1 (Fr s) ∧ w ∈ Nb adj O2 (Fr s) ∧ w ∈ Nb adj O3 (Fr s)) ∨
    (w ∉ Nb adj O1 (Fr s) ∧ w ∉ Nb adj O2 (Fr s) ∧ w ∉ Nb adj O3 (Fr s))
  have hZ : Z.card = 625 := by
    change (N.filter _).card = 625; omega
  let A := (EP s i).filter fun u => ∀ w ∈ Fr s, adj u w → w ∈ Z
  have hAZ : Nb adj A (Fr s) = Z := by
    ext w; constructor
    · intro hw; obtain ⟨h1, u, hu, h2⟩ := mem_filter.1 hw; exact (mem_filter.1 hu).2 w h1 h2
    · intro hw
      obtain ⟨hwN, hwZ⟩ := mem_filter.1 hw
      obtain ⟨hwF, u, hu, h1⟩ := mem_filter.1 hwN
      refine mem_filter.2 ⟨hwF, u, mem_filter.2 ⟨hu, fun w' hw' h2 => mem_filter.2 ⟨mem_filter.2 ⟨hw', u, hu, h2⟩, ?_⟩⟩, h1⟩
      by_cases hq : w' ∈ orb s (plane i) w
      · rcases hwZ with ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩
        · left
          exact ⟨(hside j1 m1 O1 a1 b1 c1 u hu w hwF w' hw' h1 h2 z1).2 hq, (hside j2 m2 O2 a2 b2 c2 u hu w hwF w' hw' h1 h2 z2).2 hq,
            (hside j3 m3 O3 a3 b3 c3 u hu w hwF w' hw' h1 h2 z3).2 hq⟩
        · right
          exact ⟨(hside' j1 m1 O1 a1 b1 c1 u hu w hwF w' hw' h1 h2 z1).2 hq, (hside' j2 m2 O2 a2 b2 c2 u hu w hwF w' hw' h1 h2 z2).2 hq,
            (hside' j3 m3 O3 a3 b3 c3 u hu w hwF w' hw' h1 h2 z3).2 hq⟩
      · rcases hwZ with ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩
        · right
          exact ⟨fun h => hq ((hside j1 m1 O1 a1 b1 c1 u hu w hwF w' hw' h1 h2 z1).1 h), fun h => hq ((hside j2 m2 O2 a2 b2 c2 u hu w hwF w' hw' h1 h2 z2).1 h),
            fun h => hq ((hside j3 m3 O3 a3 b3 c3 u hu w hwF w' hw' h1 h2 z3).1 h)⟩
        · left
          refine ⟨?_, ?_, ?_⟩ <;> by_contra h
          · exact hq ((hside' j1 m1 O1 a1 b1 c1 u hu w hwF w' hw' h1 h2 z1).1 h)
          · exact hq ((hside' j2 m2 O2 a2 b2 c2 u hu w hwF w' hw' h1 h2 z2).1 h)
          · exact hq ((hside' j3 m3 O3 a3 b3 c3 u hu w hwF w' hw' h1 h2 z3).1 h)
  have hAc := Nb_card S (closed_Fx S.moore S.act (plane i)) ((filter_subset _ _).trans hYF : A ⊆ _) hFY 50
    (fun u hu => hdegY u (mem_filter.1 hu).1)
  rw [hAZ, hZ] at hAc
  omega
end
end Moore57
