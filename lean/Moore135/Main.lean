import Moore135.Fixed
import Mathlib.Algebra.Order.Chebyshev
/-! # No commutative group of order 135 acts on a degree 57 Moore graph -/
namespace Moore57.Ab
open Finset

section
variable {T : Type*} [AddCommGroup T] [Fintype T] [DecidableEq T] {V : Type*} [Fintype V] [DecidableEq V]
  {adj : V → V → Prop} [DecidableRel adj] {s : T → V → V}

/-- points moved to a neighbour by `g` -/
def Mv (adj : V → V → Prop) [DecidableRel adj] (s : T → V → V) (g : T) : Finset V := univ.filter fun v => adj (s g v) v
theorem mem_Mv {g : T} {v : V} : v ∈ Mv adj s g ↔ adj (s g v) v := by simp [Mv]

variable (S : Sys adj s)
include S

theorem all135 (g : T) : 135 • g = 0 := by rw [← S.ord, card_nsmul_eq_zero]

/-- at most 500 points are moved to a neighbour -/
theorem a1_le (g : T) : a1 adj s g ≤ 500 := by
  let M := Mv adj s g
  let d : V → ℤ := fun v => ((M.filter (adj v)).card : ℤ)
  let e : V → ℤ := fun v => if v ∈ M then 1 else 0
  have ha : a1 adj s g = M.card := rfl
  have hd : ∀ v, d v = ∑ w ∈ M, if adj v w then 1 else 0 := by
    intro v; simp only [d, card_filter]; push_cast; rfl
  have hsym : ∀ u v, adj u v ↔ adj v u := fun u v => ⟨S.moore.symm _ _, S.moore.symm _ _⟩
  have s1 : ∑ v, d v = 57 * M.card := by
    simp only [hd]; rw [sum_comm]
    have : ∀ w ∈ M, ∑ v, (if adj v w then (1:ℤ) else 0) = 57 := by
      intro w _
      simp only [hsym _ w]
      have := S.moore.deg w
      rw [card_filter] at this; exact_mod_cast this
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring
  have hin : ∀ v ∈ M, d v ≤ 2 := by
    intro v hv
    have : M.filter (adj v) ⊆ {s g v, s (-g) v} := by
      intro u hu
      rw [mem_filter] at hu
      rw [mem_insert, mem_singleton]
      by_contra hne
      push Not at hne
      have hgv := mem_Mv.1 hv
      have hgu := mem_Mv.1 hu.1
      -- v and g u are common neighbours of u and g v
      have h1 : v = s g u := by
        refine no4 S.moore hne.1 (S.moore.symm _ _ hu.2) hgv (S.moore.symm _ _ hgu) ?_
        exact (S.act.adj_iff g v u).2 hu.2
      apply hne.2
      rw [h1, act_inv S.act]
    have h2 := (card_le_card this).trans card_le_two
    simp only [d]; exact_mod_cast h2
  have s2 : ∑ v, d v * d v = 57 * M.card + (M.card * M.card - M.card) - ∑ v ∈ M, d v := by
    have : ∀ v, d v * d v = ∑ u ∈ M, ∑ w ∈ M, if adj u v ∧ adj w v then (1:ℤ) else 0 := by
      intro v; rw [hd, sum_mul_sum]
      refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
      by_cases h1 : adj v u <;> by_cases h2 : adj v w <;> simp [h1, h2, hsym _ v]
    rw [sum_congr rfl fun v _ => this v, sum_comm]
    have inner : ∀ u ∈ M, ∑ v, ∑ w ∈ M, (if adj u v ∧ adj w v then (1:ℤ) else 0) = 57 + (M.card - 1) - d u := by
      intro u hu
      rw [sum_comm]
      have : ∀ w ∈ M, ∑ v, (if adj u v ∧ adj w v then (1:ℤ) else 0) = (if w = u then 56 else 0) + 1 - (if adj u w then 1 else 0) := by
        intro w _
        by_cases e : w = u
        · subst e
          have := S.moore.deg w
          rw [card_filter] at this
          simp only [and_self, if_true, S.moore.irr w, if_false]
          have h2 : (∑ v, if adj w v then (1:ℤ) else 0) = 57 := by exact_mod_cast this
          rw [h2]; norm_num
        · by_cases a : adj u w
          · simp only [e, a, if_true, if_false]
            rw [sum_eq_zero]; · norm_num
            intro v _; rw [if_neg]; rintro ⟨h1, h2⟩; exact S.moore.tri u w v a h1 h2
          · obtain ⟨c, hc, hu'⟩ := S.moore.uniq u w (Ne.symm e) a
            simp only [e, a, if_false]
            rw [sum_eq_single c]
            · rw [if_pos hc]; norm_num
            · intro b _ hb; rw [if_neg]; rintro ⟨h1, h2⟩; exact hb (hu' b h1 h2)
            · simp
      rw [sum_congr rfl this, sum_sub_distrib, sum_add_distrib, sum_ite_eq' M u, if_pos hu, ← hd]
      simp; ring
    rw [sum_congr rfl inner, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  let E : ℤ := ∑ v ∈ M, d v
  have hE : E ≤ 2 * M.card := by
    have := sum_le_sum hin
    rw [sum_const, nsmul_eq_mul] at this; simp only [E]; linarith
  let f : V → ℤ := fun v => d v + 8 * e v
  have t0 : ∑ v, e v = M.card := by simp [e]
  have t1 : ∑ v, f v = 65 * M.card := by
    simp only [f, sum_add_distrib, ← mul_sum, s1, t0]; ring
  have t2 : ∑ v, f v ^ 2 = M.card * M.card + 120 * M.card + 15 * E := by
    have : ∀ v, f v ^ 2 = d v * d v + 16 * (if v ∈ M then d v else 0) + 64 * e v := by
      intro v; simp only [f, e]; split_ifs <;> ring
    rw [sum_congr rfl fun v _ => this v, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, t0, s2, sum_ite_mem, univ_inter]
    simp only [E]; ring
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := f)
  rw [t1, t2, card_univ, S.card] at cs
  rw [ha]
  push_cast at cs
  have hM : (0:ℤ) ≤ M.card := by positivity
  by_contra hlt
  have hlt : (501:ℤ) ≤ M.card := by exact_mod_cast (by omega : 501 ≤ M.card)
  nlinarith

omit S in
/-- sum over the multiples of `g` when `n g = 0` and no smaller multiple vanishes -/
theorem cyc (S : Sys adj s) {n : ℕ} (hn : 0 < n) {g : T} (hg : n • g = 0) (hi : ∀ i, 0 < i → i < n → i • g ≠ 0) :
    ((n * 15 : ℕ) : ℤ) ∣ ∑ i ∈ range n, ((a1 adj s (i • g) : ℤ) + 8 * a0 s (i • g) - 65) := by
  have inj : Set.InjOn (fun i : ℕ => i • g) (range n) := by
    have aux : ∀ i j : ℕ, i < j → j < n → i • g ≠ j • g := by
      intro i j hij hj e
      apply hi (j - i) (by omega) (by omega)
      have : j • g = i • g + (j - i) • g := by rw [← add_nsmul]; congr 1; omega
      rw [this] at e; simpa using e
    intro i hi' j hj' e
    simp only [coe_range, Set.mem_Iio] at hi' hj'
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (aux i j h hj')
    · exact h
    · exact absurd e.symm (aux j i h hi')
  have red : ∀ m : ℕ, (m % n) • g = m • g := by
    intro m
    conv_rhs => rw [← Nat.mod_add_div m n, add_nsmul, mul_comm, mul_nsmul', hg, smul_zero, add_zero]
  have mem : ∀ m : ℕ, m • g ∈ (range n).image (fun i : ℕ => i • g) := fun m =>
    mem_image.2 ⟨m % n, mem_range.2 (Nat.mod_lt _ hn), red m⟩
  have key := trace_dvd S.moore S.act 7 (by norm_num) (by norm_num) (by rw [S.card]) ((range n).image (fun i : ℕ => i • g))
    (by simpa using mem 0) (by
      intro x hx z
      obtain ⟨i, hi', rfl⟩ := mem_image.1 hx
      constructor
      · intro h
        obtain ⟨j, hj, e⟩ := mem_image.1 h
        have : z = (j + (n * i - i)) • g := by
          have e1 : (j + (n*i - i)) • g + i • g = j • g := by
            rw [← add_nsmul]
            have : j + (n*i - i) + i = j + i * n := by
              have : i ≤ n * i := Nat.le_mul_of_pos_left i hn
              rw [mul_comm i n]; omega
            rw [this, add_nsmul, mul_nsmul', hg, smul_zero, add_zero]
          have e' : j • g = i • g + z := e
          rw [e', add_comm] at e1
          exact (add_left_cancel e1).symm
        rw [this]; exact mem _
      · intro h
        obtain ⟨j, hj, rfl⟩ := mem_image.1 h
        change i • g + j • g ∈ _
        rw [← add_nsmul]; exact mem _)
  rw [card_image_of_injOn inj, card_range, sum_image inj] at key
  push_cast at key ⊢
  norm_num at key ⊢
  exact key

theorem ex_order (p : ℕ) [hp : Fact p.Prime] (h : p ∣ 135) : ∃ x : T, x ≠ 0 ∧ p • x = 0 := by
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p (G := T) (by rw [S.ord]; exact h)
  refine ⟨x, ?_, by rw [← hx]; exact addOrderOf_nsmul_eq_zero x⟩
  rintro rfl; rw [addOrderOf_zero] at hx; exact hp.out.one_lt.ne hx

/-- only elements with `27 g = 0` can fix a point -/
theorem no_fix {g : T} (hg : 27 • g ≠ 0) (v : V) : s g v ≠ v := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨y, hy0, hy⟩ := ex_order S 3 (by norm_num)
  intro h
  refine free5 S hg ?_ hy0 hy v (fix_nsmul S.act h 27)
  rw [← mul_nsmul']; exact all135 S g

/-- the facts about the Petersen graph `F` fixed by the order 27 part -/
theorem petersen : ∃ F : Finset V, F.card = 10 ∧ (∀ g : T, ∀ v ∈ F, s g v ∈ F) ∧ (∀ g : T, 27 • g = 0 → ∀ v ∈ F, s g v = v) ∧
    (∀ g : T, g ≠ 0 → ∀ v, v ∉ F → s g v ≠ v) ∧ (univ.filter fun g : T => 27 • g = 0).card = 27 ∧
    (univ.filter fun g : T => 5 • g = 0).card = 5 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨y, hy0, hy⟩ := ex_order S 3 (by norm_num)
  obtain ⟨x, hx0, hx⟩ := ex_order S 5 (by norm_num)
  have hF := (Fx3 S hy0 hy).1
  have hinv : ∀ g : T, ∀ v ∈ Fx s y, s g v ∈ Fx s y := fun g v hv => Fx_inv S.act y g hv
  have hU : Sub (univ : Finset T) := ⟨mem_univ _, fun _ _ _ _ => mem_univ _⟩
  -- orbits on F have 5 points
  have fr5 : ∀ (B : Finset V), (∀ v ∈ B, s x v ∈ B) → B.card % 5 = 0 := by
    intro B hB
    rw [← fixed_mod S.act hx B hB, filter_eq_empty_iff.2 fun v _ => free5 S hx0 hx hy0 hy v]; rfl
  have osize : ∀ f ∈ Fx s y, (orb s univ f).card = 5 := by
    intro f hf
    have h1 := card_orb S.act hU f
    rw [card_univ, S.ord] at h1
    have h2 : (orb s univ f).card ≤ 10 := by
      rw [← hF]; apply card_le_card
      intro v hv; obtain ⟨g, -, rfl⟩ := mem_image.1 hv; exact hinv g f hf
    have h3 := fr5 (orb s univ f) (by
      intro v hv; obtain ⟨g, -, rfl⟩ := mem_image.1 hv
      exact mem_image.2 ⟨x+g, mem_univ _, S.act.add _ _ _⟩)
    generalize (orb s univ f).card = o at *
    interval_cases o <;> omega
  have hK : ∀ g : T, 27 • g = 0 → ∀ f ∈ Fx s y, s g f = f := by
    intro g hg f hf
    have h1 := fixed_modn (p := 3) (n := 3) S.act (by norm_num; exact hg) (orb s univ f) (by
      intro v hv; obtain ⟨h, -, rfl⟩ := mem_image.1 hv
      exact mem_image.2 ⟨g+h, mem_univ _, S.act.add _ _ _⟩)
    rw [osize f hf] at h1
    have : (filter (fun v => s g v = v) (orb s univ f)).Nonempty := by rw [← card_pos]; omega
    obtain ⟨v, hv⟩ := this
    obtain ⟨hv, e⟩ := mem_filter.1 hv
    obtain ⟨h, -, rfl⟩ := mem_image.1 hv
    rw [act_comm S.act] at e; exact act_inj S.act h e
  obtain ⟨f, hf⟩ : (Fx s y).Nonempty := by rw [← card_pos]; omega
  refine ⟨Fx s y, hF, hinv, hK, ?_, ?_, ?_⟩
  · intro g hg v hv h
    have h27 : 27 • g = 0 := by by_contra h'; exact no_fix S h' v h
    have : ∃ z : T, z ≠ 0 ∧ 3 • z = 0 ∧ s z v = v := by
      by_cases h3 : 3 • g = 0
      · exact ⟨g, hg, h3, h⟩
      by_cases h9 : 9 • g = 0
      · exact ⟨3 • g, h3, by rw [← mul_nsmul']; exact h9, fix_nsmul S.act h 3⟩
      · exact ⟨9 • g, h9, by rw [← mul_nsmul']; exact h27, fix_nsmul S.act h 9⟩
    obtain ⟨z, hz0, hz, hzv⟩ := this
    have e : Fx s y = Fx s z := by
      apply eq_of_subset_of_card_le
      · intro u hu; rw [mem_Fx]
        refine hK z ?_ u hu
        have : 27 • z = 9 • (3 • z) := by rw [← mul_nsmul']
        rw [this, hz, smul_zero]
      · rw [(Fx3 S hz0 hz).1, hF]
    exact hv (e ▸ mem_Fx.2 hzv)
  · have h1 := card_orb S.act hU f
    rw [osize f hf, card_univ, S.ord] at h1
    have h2 : (univ ∩ St s f) = univ.filter fun g : T => 27 • g = 0 := by
      ext g; simp only [mem_inter, mem_univ, true_and, mem_St, mem_filter]
      exact ⟨fun h => by by_contra h'; exact no_fix S h' f h, fun h => hK g h f hf⟩
    rw [h2] at h1; omega
  · have hL : Sub (univ.filter fun g : T => 5 • g = 0) :=
      ⟨by simp, fun a ha b hb => by simp only [mem_filter, mem_univ, true_and] at *; rw [smul_add, ha, hb, add_zero]⟩
    have h1 := card_orb S.act hL f
    have h2 : (univ.filter fun g : T => 5 • g = 0) ∩ St s f = {0} := by
      ext g; simp only [mem_inter, mem_filter, mem_univ, true_and, mem_St, mem_singleton]
      refine ⟨fun h => ?_, fun h => by rw [h]; exact ⟨smul_zero _, S.act.zero f⟩⟩
      by_contra h0; exact free5 S h0 h.1 hy0 hy f h.2
    rw [h2, card_singleton, mul_one] at h1
    have h3 : (orb s (univ.filter fun g : T => 5 • g = 0) f).card ≤ 5 := by
      rw [← osize f hf]; exact card_le_card (image_subset_image (subset_univ _))
    have h4 := fr5 (orb s (univ.filter fun g : T => 5 • g = 0) f) (by
      intro v hv; obtain ⟨g, hg, rfl⟩ := mem_image.1 hv
      exact mem_image.2 ⟨x+g, hL.add x (by simp [hx]) g hg, S.act.add _ _ _⟩)
    have h5 := card_pos.2 ⟨f, self_mem_orb S.act hL f⟩
    omega

theorem a1_neg (g : T) : a1 adj s (-g) = a1 adj s g := by
  refine card_bij (fun v _ => s (-g) v) ?_ (fun u _ v _ e => act_inj S.act _ e) ?_
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at *
    rw [act_inv' S.act]; exact S.moore.symm _ _ hv
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at *
    exact ⟨s g v, by rw [act_inv S.act]; exact S.moore.symm _ _ hv, act_inv S.act _ _⟩

theorem dbl {g : T} (hg : 15 • g = 0) : a1 adj s (2 • g) = a1 adj s g := by
  refine a1_double S.moore S.act S.card g ?_
  have : (3257:ℕ) • g = 2 • g + 217 • (15 • g) := by rw [← mul_nsmul', ← add_nsmul]
  rw [this, hg, smul_zero, add_zero]

theorem gal (g : T) : a1 adj s (31 • g) = a1 adj s g := by
  refine a1_galois S.moore S.act S.card g ?_
  have : (3271:ℕ) • g = 31 • g + 24 • (135 • g) := by rw [← mul_nsmul', ← add_nsmul]
  rw [this, all135 S, smul_zero, add_zero]

/-- **No commutative group of order 135 acts faithfully on a Moore graph of degree 57.** -/
theorem no_sys : False := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨F, hF, hinv, hK, hfree, hK27, hL5⟩ := petersen S
  let c : T → ℕ := fun g => (F.filter fun v => adj (s g v) v).card
  let n : T → ℕ := fun g => (Fᶜ.filter fun v => adj (s g v) v).card
  have hsplit : ∀ g, a1 adj s g = c g + n g := by
    intro g
    simp only [c, n, a1]
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union, union_compl]
  have hU : Sub (univ : Finset T) := ⟨mem_univ _, fun _ _ _ _ => mem_univ _⟩
  have hn : ∀ g, 135 ∣ n g := by
    intro g
    have := card_orbits S.act hU (Fᶜ.filter fun v => adj (s g v) v) (by
      intro v hv h _
      rw [mem_filter, mem_compl] at *
      refine ⟨fun h' => hv.1 ?_, ?_⟩
      · have := hinv (-h) _ h'; rwa [act_inv S.act] at this
      · rw [act_comm S.act, S.act.adj_iff]; exact hv.2) 135 (by
      intro v hv
      rw [mem_filter, mem_compl] at hv
      have h1 := card_orb S.act hU v
      have h2 : univ ∩ St s v = {0} := by
        ext g; simp only [mem_inter, mem_univ, true_and, mem_St, mem_singleton]
        exact ⟨fun h => by by_contra h0; exact hfree g h0 v hv.1 h, fun h => by rw [h, S.act.zero]⟩
      rw [h2, card_singleton, mul_one, card_univ, S.ord] at h1; exact h1)
    rw [show n g = _ from this]; exact dvd_mul_left _ _
  have hcK : ∀ g h : T, 27 • h = 0 → c (g + h) = c g := by
    intro g h hh
    simp only [c]; congr 1
    refine filter_congr fun v hv => ?_
    rw [S.act.add, hK h hh v hv]
  have hc10 : ∀ g, c g ≤ 10 := fun g => hF ▸ card_filter_le _ _
  have h500 := a1_le S
  have hc0 : ∀ g : T, 27 • g = 0 → c g = 0 := by
    intro g hg
    simp only [c]; rw [card_eq_zero, filter_eq_empty_iff]
    intro v hv; rw [hK g hg v hv]; exact S.moore.irr v
  have a0z : ∀ g : T, 27 • g ≠ 0 → a0 s g = 0 := by
    intro g hg; rw [a0, card_eq_zero, filter_eq_empty_iff]; intro v _; exact no_fix S hg v
  have a00 : a0 s (0:T) = 3250 := by rw [a0, filter_true_of_mem fun v _ => S.act.zero v, card_univ, S.card]
  have a10 : a1 adj s (0:T) = 0 := a1_three S (by simp)
  have a0K : ∀ g : T, 27 • g = 0 → g ≠ 0 → a0 s g = 10 := by
    intro g hg h0; rw [← hF, a0]; congr 1; ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => by by_contra h'; exact hfree g h0 v h' h, fun h => hK g hg v h⟩
  -- order 5
  have h27of5 : ∀ g : T, 5 • g = 0 → g ≠ 0 → 27 • g ≠ 0 := by
    intro g h5 h0 h
    apply h0
    have : g = 11 • (5 • g) - 2 • (27 • g) := by abel
    rw [this, h5, h]; simp
  have ord5 : ∀ g : T, 5 • g = 0 → g ≠ 0 → c g = 5 ∧ n g = 270 := by
    intro g h5 h0
    have h15 : 15 • g = 0 := by
      have : 15 • g = 3 • (5 • g) := by rw [← mul_nsmul']
      rw [this, h5, smul_zero]
    have ne : ∀ i, 0 < i → i < 5 → i • g ≠ 0 := by
      intro i h1 h2 h
      apply h0
      interval_cases i
      · simpa using h
      · have : g = 5 • g - 2 • (2 • g) := by abel
        rw [this, h5, h]; simp
      · have : g = 2 • (3 • g) - 5 • g := by abel
        rw [this, h5, h]; simp
      · have : g = 5 • g - 4 • g := by abel
        rw [this, h5, h]; simp
    have z : ∀ i, 0 < i → i < 5 → a0 s (i • g) = 0 := by
      intro i h1 h2
      refine a0z _ (h27of5 _ ?_ (ne i h1 h2))
      rw [← mul_nsmul', mul_comm, mul_nsmul', h5, smul_zero]
    have e2 := dbl S h15
    have e4 : a1 adj s (4 • g) = a1 adj s g := by
      have := dbl S (g := 2 • g) (by rw [← mul_nsmul', mul_comm, mul_nsmul', h15, smul_zero])
      rw [← mul_nsmul'] at this; exact this.trans e2
    have e3 : a1 adj s (3 • g) = a1 adj s g := by
      have : (3 • g : T) = -(2 • g : T) + (5 • g : T) := by abel
      rw [this, h5, add_zero, a1_neg S, e2]
    have key := cyc S (n := 5) (by norm_num) h5 ne
    simp only [sum_range_succ, range_zero, sum_empty, zero_smul, one_smul] at key
    have z1 := z 1 (by norm_num) (by norm_num)
    rw [one_smul] at z1
    rw [a00, a10, z 2 (by norm_num) (by norm_num), z 3 (by norm_num) (by norm_num), z 4 (by norm_num) (by norm_num), z1, e2, e3, e4] at key
    have h1 := hsplit g
    have h2 := hn g
    have h3 := h500 g
    have h4 := hc10 g
    have h6 : c g % 5 = 0 := by
      have := fixed_mod S.act h5 (F.filter fun v => adj (s g v) v) (by
        intro v hv; rw [mem_filter] at *
        exact ⟨hinv g v hv.1, (S.act.adj_iff g _ _).2 hv.2⟩)
      rw [filter_eq_empty_iff.2 fun v _ => no_fix S (h27of5 g h5 h0) v] at this
      exact this.symm
    push_cast at key
    omega
  have hc5 : ∀ g : T, 27 • g ≠ 0 → c g = 5 := by
    intro g hg
    have h1 : (81 • g) + (55 • g) = g + 135 • g := by abel
    have h2 : 27 • (55 • g) = 11 • (135 • g) := by abel
    have h3 : c g = c (81 • g) := by
      rw [← hcK (81 • g) (55 • g) (by rw [h2, all135 S, smul_zero]), h1, all135 S, add_zero]
    rw [h3]
    refine (ord5 _ ?_ ?_).1
    · have : 5 • (81 • g) = 3 • (135 • g) := by abel
      rw [this, all135 S, smul_zero]
    · intro h
      apply hg
      have : 27 • g = 2 • (81 • g) - 135 • g := by abel
      rw [this, h, all135 S]; simp
  -- order 15
  have ord15 : ∀ g : T, 15 • g = 0 → 5 • g ≠ 0 → 3 • g ≠ 0 → n g = 0 := by
    intro g h15 h5 h3
    have hmul : ∀ i : ℕ, 15 • (i • g) = 0 := by
      intro i; rw [← mul_nsmul', mul_comm, mul_nsmul', h15, smul_zero]
    have dd : ∀ i : ℕ, a1 adj s ((2*i) • g) = a1 adj s (i • g) := by
      intro i; rw [mul_nsmul']; exact dbl S (hmul i)
    have nn : ∀ i ≤ 15, a1 adj s ((15 - i) • g) = a1 adj s (i • g) := by
      intro i hi
      have : (15 - i) • g = -(i • g) := by
        rw [eq_neg_iff_add_eq_zero, ← add_nsmul, Nat.sub_add_cancel hi, h15]
      rw [this, a1_neg S]
    have o5 : ∀ i : ℕ, 5 • (i • g) = 0 → i • g ≠ 0 → a1 adj s (i • g) = 275 ∧ a0 s (i • g) = 0 := by
      intro i h h0
      have := ord5 _ h h0
      exact ⟨by rw [hsplit, this.1, this.2], a0z _ (h27of5 _ h h0)⟩
    have h6 : 6 • g ≠ 0 := by
      intro h; apply h3
      have : 3 • g = 3 • (6 • g) - 15 • g := by abel
      rw [this, h, h15]; simp
    have h9 : 9 • g ≠ 0 := by
      intro h; apply h3
      have : 3 • g = 2 • (9 • g) - 15 • g := by abel
      rw [this, h, h15]; simp
    have h12 : 12 • g ≠ 0 := by
      intro h; apply h3
      have : 3 • g = 15 • g - 12 • g := by abel
      rw [this, h, h15]; simp
    have h10 : 10 • g ≠ 0 := by
      intro h; apply h5
      have : 5 • g = 15 • g - 10 • g := by abel
      rw [this, h, h15]; simp
    have m5 : ∀ j : ℕ, 5 • ((3*j) • g) = 0 := by
      intro j
      have : 5 • ((3*j) • g) = j • (15 • g) := by rw [← mul_nsmul', ← mul_nsmul']; congr 1; ring
      rw [this, h15, smul_zero]
    have b3 := o5 3 (m5 1) h3
    have b6 := o5 6 (m5 2) h6
    have b9 := o5 9 (m5 3) h9
    have b12 := o5 12 (m5 4) h12
    have m3 : ∀ j : ℕ, 3 • ((5*j) • g) = 0 := by
      intro j
      have : 3 • ((5*j) • g) = j • (15 • g) := by rw [← mul_nsmul', ← mul_nsmul']; congr 1; ring
      rw [this, h15, smul_zero]
    have m27 : ∀ z : T, 3 • z = 0 → 27 • z = 0 := by
      intro z h
      have : 27 • z = 9 • (3 • z) := by rw [← mul_nsmul']
      rw [this, h, smul_zero]
    have c5 : a1 adj s (5 • g) = 0 ∧ a0 s (5 • g) = 10 := ⟨a1_three S (m3 1), a0K _ (m27 _ (m3 1)) h5⟩
    have c10 : a1 adj s (10 • g) = 0 ∧ a0 s (10 • g) = 10 := ⟨a1_three S (m3 2), a0K _ (m27 _ (m3 2)) h10⟩
    -- the generators
    have g27 : ∀ i j : ℕ, (27 * i * j) % 15 = 3 → 27 • (i • g) ≠ 0 := by
      intro i j hij h
      apply h3
      have e1 : (27 * i * j) • g = 0 := by
        have : (27*i*j) • g = j • (27 • (i • g)) := by rw [← mul_nsmul', ← mul_nsmul']; congr 1; ring
        rw [this, h, smul_zero]
      have e2 : (27*i*j) • g = 3 • g + ((27*i*j)/15) • (15 • g) := by
        rw [← mul_nsmul', ← add_nsmul]; congr 1; omega
      rw [e2, h15, smul_zero, add_zero] at e1; exact e1
    have z1 := a0z _ (g27 1 4 (by norm_num))
    have z2 := a0z _ (g27 2 2 (by norm_num))
    have z4 := a0z _ (g27 4 1 (by norm_num))
    have z7 := a0z _ (g27 7 2 (by norm_num))
    have z8 := a0z _ (g27 8 3 (by norm_num))
    have z11 := a0z _ (g27 11 4 (by norm_num))
    have z13 := a0z _ (g27 13 3 (by norm_num))
    have z14 := a0z _ (g27 14 1 (by norm_num))
    have d1 := dd 1
    have d2 := dd 2
    have d4 := dd 4
    have n1 := nn 1 (by norm_num)
    have n2 := nn 2 (by norm_num)
    have n4 := nn 4 (by norm_num)
    have n8 := nn 8 (by norm_num)
    have ne : ∀ i, 0 < i → i < 15 → i • g ≠ 0 := by
      intro i h1 h2 h
      by_cases hi : i % 5 = 0
      · obtain rfl | rfl : i = 5 ∨ i = 10 := by omega
        · exact h5 h
        · exact h10 h
      by_cases hi3 : i % 3 = 0
      · obtain rfl | rfl | rfl | rfl : i = 3 ∨ i = 6 ∨ i = 9 ∨ i = 12 := by omega
        · exact h3 h
        · exact h6 h
        · exact h9 h
        · exact h12 h
      · have hf : 27 • (i • g) = 0 := by rw [h, smul_zero]
        interval_cases i <;> first
          | exact g27 1 4 (by norm_num) hf
          | exact g27 2 2 (by norm_num) hf
          | exact g27 4 1 (by norm_num) hf
          | exact g27 7 2 (by norm_num) hf
          | exact g27 8 3 (by norm_num) hf
          | exact g27 11 4 (by norm_num) hf
          | exact g27 13 3 (by norm_num) hf
          | exact g27 14 1 (by norm_num) hf
          | omega
    have key := cyc S (n := 15) (by norm_num) h15 ne
    simp only [sum_range_succ, range_zero, sum_empty, zero_smul] at key
    norm_num only at d1 d2 d4 n1 n2 n4 n8
    rw [a00, a10, z1, z2, z4, z7, z8, z11, z13, z14, b3.1, b3.2, b6.1, b6.2, b9.1, b9.2, b12.1, b12.2, c5.1, c5.2, c10.1, c10.2] at key
    have h1 := hsplit g
    have hg27 : 27 • g ≠ 0 := by have := g27 1 4 (by norm_num); rwa [one_smul] at this
    rw [hc5 g hg27] at h1
    have h2 := hn g
    have h3 := h500 g
    rw [one_smul] at key d1 n1
    push_cast at key
    omega
  -- the total
  have tot := trace_dvd S.moore S.act 7 (by norm_num) (by norm_num) (by rw [S.card]) (univ : Finset T) (mem_univ _) (fun _ _ _ => by simp)
  have t1 : ∑ g : T, c g = 540 := by
    rw [← sum_filter_add_sum_filter_not univ (fun g : T => 27 • g = 0),
      sum_congr rfl fun g hg => hc0 g (mem_filter.1 hg).2, sum_congr rfl fun g hg => hc5 g (mem_filter.1 hg).2, sum_const, sum_const]
    have := card_filter_add_card_filter_not (s := (univ : Finset T)) (fun g => 27 • g = 0)
    rw [hK27, card_univ, S.ord] at this
    have h : (univ.filter fun g : T => ¬ 27 • g = 0).card = 108 := by omega
    rw [h]; norm_num
  have t0 : ∑ g : T, a0 s g = 3510 := by
    rw [← sum_filter_add_sum_filter_not univ (fun g : T => 27 • g = 0),
      sum_congr rfl fun g hg => a0z g (mem_filter.1 hg).2, sum_const, smul_zero, add_zero]
    have hm : (0:T) ∈ univ.filter fun g : T => 27 • g = 0 := by simp
    rw [← add_sum_erase _ _ hm, a00, sum_congr rfl fun g hg => a0K g (mem_filter.1 (mem_erase.1 hg).2).2 (mem_erase.1 hg).1,
      sum_const, card_erase_of_mem hm, hK27]
    norm_num
  have t2 : (∑ g : T, n g) % 405 = 0 := by
    rw [card_univ, S.ord] at tot
    have e : ∑ g : T, ((a1 adj s g : ℤ) + (1 + (7:ℕ)) * a0 s g - ((57:ℕ) + 1 + (7:ℕ)))
        = ((∑ g : T, c g : ℕ) : ℤ) + ((∑ g : T, n g : ℕ) : ℤ) + 8 * ((∑ g : T, a0 s g : ℕ) : ℤ) - 65 * 135 := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hsplit, sum_const, card_univ, S.ord]
      push_cast
      simp only [sum_add_distrib]
      norm_num
    rw [e, t1, t0] at tot
    norm_num at tot
    rw [← Nat.cast_sum] at tot
    omega
  -- split by `15 g = 0`
  rw [← sum_filter_add_sum_filter_not univ (fun g : T => 15 • g = 0)] at t2
  have r1 : ∑ g ∈ univ.filter (fun g : T => 15 • g = 0), n g = 1080 := by
    have hsub : (univ.filter fun g : T => 5 • g = 0).erase 0 ⊆ univ.filter fun g : T => 15 • g = 0 := by
      intro g hg
      simp only [mem_erase, mem_filter, mem_univ, true_and] at *
      have : 15 • g = 3 • (5 • g) := by rw [← mul_nsmul']
      rw [this, hg.2, smul_zero]
    rw [← sum_subset hsub, sum_congr rfl fun g hg => (ord5 g (mem_filter.1 (mem_erase.1 hg).2).2 (mem_erase.1 hg).1).2,
      sum_const, card_erase_of_mem (by simp), hL5]
    · norm_num
    · intro g hg hg'
      simp only [mem_erase, mem_filter, mem_univ, true_and, not_and] at *
      by_cases h3 : 3 • g = 0
      · have := a1_three S h3; have := hsplit g; omega
      · refine ord15 g hg (fun h5 => hg' ?_ h5) h3
        rintro rfl; exact h3 (smul_zero _)
  have r2 : 405 ∣ ∑ g ∈ univ.filter (fun g : T => ¬ 15 • g = 0), n g := by
    rw [← sum_fiberwise_of_maps_to (g := n) (t := (univ.filter (fun g : T => ¬ 15 • g = 0)).image n) (fun g hg => mem_image_of_mem _ hg)]
    refine dvd_sum fun m hm => ?_
    rw [sum_congr rfl fun g hg => (mem_filter.1 hg).2, sum_const, smul_eq_mul]
    obtain ⟨g, -, rfl⟩ := mem_image.1 hm
    have h3 : 3 ∣ ((univ.filter (fun g : T => ¬ 15 • g = 0)).filter fun h => n h = n g).card := by
      have it : ∀ (k : ℕ) (v : T), (fun h : T => 31 • h)^[k] v = (31^k) • v := by
        intro k; induction k with
        | zero => intro v; simp
        | succ k ih => intro v; rw [Function.iterate_succ_apply', ih, ← mul_nsmul', pow_succ']
      have := fixed_set (p := 3) (n := 2) (fun h : T => 31 • h) ((univ.filter (fun g : T => ¬ 15 • g = 0)).filter fun h => n h = n g) (by
        intro h hh
        simp only [mem_filter, mem_univ, true_and] at *
        constructor
        · intro h0; apply hh.1
          have : 15 • h = 10 • (15 • (31 • h)) - 34 • (135 • h) + 3 • (15 • h) - 3 • (15 • h) - 3 • (15 • h) + 3 • (15 • h) + (15 • h - 60 • h + 60 • h) - 15 • h + (15 • h - 10 • (15 • (31 • h)) + 34 • (135 • h)) := by abel
          have e : 15 • h = 15 • (31 • h) - (3 • (135 • h) + 45 • h) := by abel
          have e' : 3 • (15 • (31 • h)) = 10 • (135 • h) + 45 • h := by abel
          rw [h0, all135 S, smul_zero, smul_zero, zero_add] at e'
          rw [e, h0, all135 S, ← e']; simp
        · have a := hsplit h
          have b := hsplit (31 • h)
          have c1 : c (31 • h) = c h := by
            have : 31 • h = h + 30 • h := by abel
            rw [this, hcK]
            have : 27 • (30 • h) = 6 • (135 • h) := by abel
            rw [this, all135 S, smul_zero]
          have := gal S h
          rw [← hh.2]; omega) (by
        intro h _
        rw [it]
        have e : (31^(3^2) : ℕ) = 1 + (31^9/135) * 135 := by norm_num
        rw [e, add_nsmul, mul_nsmul', all135 S, smul_zero, add_zero, one_smul])
      rw [filter_eq_empty_iff.2] at this
      · exact Nat.dvd_of_mod_eq_zero this.symm
      · intro h hh e
        apply (mem_filter.1 (mem_filter.1 hh).1).2
        have e1 : 30 • h = 0 := by
          have : 31 • h = h + 30 • h := by abel
          rw [this] at e; simpa using e
        have : 15 • h = 135 • h - 4 • (30 • h) := by abel
        rw [this, all135 S, e1]; simp
    have := mul_dvd_mul h3 (hn g)
    exact this
  omega
end
end Ab
open Finset

/-- **Main theorem for order 135.** No injective homomorphism from a commutative group of order 135 to the symmetry
group of a strongly regular graph with parameters (3250, 57, 0, 1). -/
theorem no_comm_135 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 3250 57 0 1) {A : Type*} [CommGroup A] (hA : Nat.card A = 135) (φ : A →* (G ≃g G)) :
    ¬ Function.Injective φ := by
  classical
  intro hφ
  haveI : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  haveI : Fintype A := Fintype.ofFinite A
  have hcn : ∀ u v, Fintype.card (G.commonNeighbors u v) = (univ.filter fun a => G.Adj u a ∧ G.Adj v a).card := by
    intro u v; rw [Fintype.card_subtype]; congr 1
  have hm : Ab.IsMoore G.Adj 57 := by
    refine ⟨fun u v h => h.symm, fun u => G.loopless.irrefl u, fun u => ?_, fun u v c h1 h2 h3 => ?_, fun u v hne hna => ?_⟩
    · rw [← hG.regular u, ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w; simp
    · have := hG.of_adj u v h1
      rw [hcn, card_eq_zero] at this
      have hc : c ∈ univ.filter fun a => G.Adj u a ∧ G.Adj v a := by simp [h2, h3]
      rw [this] at hc; exact notMem_empty _ hc
    · have := hG.of_not_adj hne hna
      rw [hcn, card_eq_one] at this
      obtain ⟨c, hc⟩ := this
      have hm : ∀ a, (G.Adj u a ∧ G.Adj v a) ↔ a = c := by
        intro a
        have : a ∈ (univ.filter fun a => G.Adj u a ∧ G.Adj v a) ↔ a ∈ ({c} : Finset V) := by rw [hc]
        simpa using this
      exact ⟨c, (hm c).2 rfl, fun c' h1 h2 => (hm c').1 ⟨h1, h2⟩⟩
  let s : Additive A → V → V := fun x v => φ x.toMul v
  have ha : Ab.IsAct G.Adj s := by
    refine ⟨fun v => ?_, fun x y v => ?_, fun x u v => ?_⟩
    · change φ 1 v = v; rw [map_one]; rfl
    · change φ (x.toMul * y.toMul) v = _; rw [map_mul]; rfl
    · exact (φ x.toMul).map_rel_iff
  refine Ab.no_sys (T := Additive A) (adj := G.Adj) (s := s) ⟨hm, ha, hG.card, fun x hx => ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hx
    have : φ x.toMul = φ 1 := by
      rw [map_one]; ext v; exact hall v
    exact Additive.toMul.injective (hφ this)
  · rw [← Nat.card_eq_fintype_card]; exact hA

/-- The same for subgroups: the symmetry group of a Moore graph of degree 57 and diameter 2 has no commutative
subgroup of order 135. This covers C135, C45×C3 and C15×C3×C3. -/
theorem no_comm_135_subgroup {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 3250) (hreg : G.IsRegularOfDegree 57)
    (hdiam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ c, G.Adj u c ∧ G.Adj v c) (H : Subgroup (G ≃g G))
    (hH : Nat.card H = 135) (hc : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) : False := by
  classical
  letI : CommGroup H := { (inferInstance : Group H) with mul_comm := fun a b => Subtype.ext (hc a a.2 b b.2) }
  exact no_comm_135 G (Ab.moore_isSRG G hcard hreg hdiam) hH H.subtype H.subtype_injective
end Moore57

#print axioms Moore57.no_comm_135
#print axioms Moore57.no_comm_135_subgroup
