import FourRow.Sound3
/-! # Any three rows can be brought to the normal form used by the search -/
set_option linter.all false
set_option linter.deprecated false
namespace FourRow
open Finset

theorem Good.card {f g : Row} (h : Good f g) (a b : Bool) :
    (univ.filter fun c => (f c).1 = a ∧ (g c).1 = b).card = 5 := by
  have hb : Function.Bijective fun c => ((f c).1, (g c).1, (g c).2 - (f c).2) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨h, by simp [Fintype.card_prod, ZMod.card]⟩
  have e : (univ.filter fun x : Bool × Bool × ZMod 5 => x.1 = a ∧ x.2.1 = b).card = 5 := by
    revert a b; decide +kernel
  refine Eq.trans ?_ e
  exact Finset.card_bijective _ hb (by intro c; simp)

/-- count of columns with prescribed sides in three rows -/
def cnt (f g h : Row) (a b c : Bool) : ℕ :=
  (univ.filter fun i => (f i).1 = a ∧ (g i).1 = b ∧ (h i).1 = c).card

theorem cnt_h (f g h : Row) (a b : Bool) :
    cnt f g h a b false + cnt f g h a b true = (univ.filter fun i => (f i).1 = a ∧ (g i).1 = b).card := by
  rw [cnt, cnt, ← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and]
    cases (h i).1 <;> simp
  · rw [Finset.disjoint_filter]; rintro i - ⟨-, -, h1⟩ ⟨-, -, h2⟩; rw [h1] at h2; cases h2

theorem cnt_g (f g h : Row) (a c : Bool) :
    cnt f g h a false c + cnt f g h a true c = (univ.filter fun i => (f i).1 = a ∧ (h i).1 = c).card := by
  rw [cnt, cnt, ← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and]
    cases (g i).1 <;> simp
  · rw [Finset.disjoint_filter]; rintro i - ⟨-, h1, -⟩ ⟨-, h2, -⟩; rw [h1] at h2; cases h2

theorem cnt_f (f g h : Row) (b c : Bool) :
    cnt f g h false b c + cnt f g h true b c = (univ.filter fun i => (g i).1 = b ∧ (h i).1 = c).card := by
  rw [cnt, cnt, ← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and]
    cases (f i).1 <;> simp
  · rw [Finset.disjoint_filter]; rintro i - ⟨h1, -⟩ ⟨h2, -⟩; rw [h1] at h2; cases h2

theorem num0 : num (false, false, 0) = 0 := by decide +kernel
theorem num1 : num (false, false, 1) = 1 := by decide +kernel
theorem num5 : num (false, true, 0) = 5 := by decide +kernel
theorem num10 : num (true, false, 0) = 10 := by decide +kernel

theorem start3_bit (c y : ℕ) (hc : c < 20) (hy : y < 10) (h0 : c = 0 → y = 0) (h1 : c = 1 → y < 5)
    (h5 : c = 5 → y = 5) (h10 : c = 10 → 5 ≤ y) : start3.testBit (10*c+y) = true := by
  have key : ∀ c < 20, ∀ y < 10, ((c = 0 → y = 0) ∧ (c = 1 → y < 5) ∧ (c = 5 → y = 5) ∧ (c = 10 → 5 ≤ y)) →
    start3.testBit (10*c+y) = true := by decide +kernel
  exact key c hc y hy ⟨h0, h1, h5, h10⟩

/-- Main reduction: four pairwise compatible rows, the third with two columns on side `false` where
rows 1 and 2 are on side `false`, produce a third row in the search range which extends. -/
theorem reduce (a b c d : Row) (hab : Good a b) (hac : Good a c) (hbc : Good b c)
    (had : Good a d) (hbd : Good b d) (hcd : Good c d) (h2 : 2 ≤ cnt a b c false false false) :
    ∃ x : Row, Good row1 x ∧ Good row2 x ∧ Extends x ∧ ∀ o, Sol (ext x) o → start3.testBit o = true := by
  have n1 := cnt_g a b c false false
  have n2 := cnt_h a b c false true
  have n3 := cnt_f a b c false false
  have n4 := cnt_h a b c true false
  rw [hac.card] at n1; rw [hab.card] at n2; rw [hbc.card] at n3; rw [hab.card] at n4
  obtain ⟨q, hq⟩ : (univ.filter fun i => (a i).1 = false ∧ (b i).1 = true ∧ (c i).1 = true).Nonempty := by
    rw [← Finset.card_pos]; change 0 < cnt a b c false true true; omega
  obtain ⟨w, hw⟩ : (univ.filter fun i => (a i).1 = true ∧ (b i).1 = false ∧ (c i).1 = true).Nonempty := by
    rw [← Finset.card_pos]; change 0 < cnt a b c true false true; omega
  obtain ⟨p, hp, p', hp', hne⟩ := Finset.one_lt_card.1 (show 1 < cnt a b c false false false by omega)
  simp only [mem_filter, mem_univ, true_and] at hp hp' hq hw
  have hden : ((b p').2 - (a p').2) - ((b p).2 - (a p).2) ≠ 0 := by
    intro e
    apply hne
    apply hab
    simp only [Prod.mk.injEq]
    exact ⟨by rw [hp.1, hp'.1], by rw [hp.2.1, hp'.2.1], (sub_eq_zero.1 e).symm⟩
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨m, hm⟩ : ∃ m : ZMod 5, m * (((b p').2 - (a p').2) - ((b p).2 - (a p).2)) = 1 :=
    ⟨_, inv_mul_cancel₀ hden⟩
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  let β0 := - (m * ((b p).2 - (a p).2))
  let ta : Bool → ZMod 5 := fun s => if s then m * ((b w).2 - (a w).2) + β0 else 0
  let tb : Bool → ZMod 5 := fun s => if s then - (m * ((b q).2 - (a q).2)) else β0
  let tc : Bool → ZMod 5 := fun s => if s then - (m * ((c q).2 - (a q).2)) else - (m * ((c p).2 - (a p).2))
  obtain ⟨g, b', k1, k2, k3, k4, k5, k6⟩ := norm (fun i => act m false ta (a i)) (fun i => act m false tb (b i))
    (fun i => act m false tc (c i)) (fun i => act m false (fun _ => 0) (d i))
    (hab.act hm0 _ _ _ _) (had.act hm0 _ _ _ _) (hbd.act hm0 _ _ _ _) (hcd.act hm0 _ _ _ _)
  have ip : idx (fun i => act m false ta (a i)) (fun i => act m false tb (b i)) p = 0 := by
    have : idx (fun i => act m false ta (a i)) (fun i => act m false tb (b i)) p = num (false, false, 0) := by
      unfold idx; congr 1
      simp only [act, hp.1, hp.2.1, ta, tb, β0, Prod.mk.injEq]
      refine ⟨rfl, rfl, ?_⟩
      simp only [Bool.false_eq_true, if_false]; ring
    rw [this, num0]
  have ip' : idx (fun i => act m false ta (a i)) (fun i => act m false tb (b i)) p' = 1 := by
    have : idx (fun i => act m false ta (a i)) (fun i => act m false tb (b i)) p' = num (false, false, 1) := by
      unfold idx; congr 1
      simp only [act, hp'.1, hp'.2.1, ta, tb, β0, Prod.mk.injEq]
      refine ⟨rfl, rfl, ?_⟩
      simp only [Bool.false_eq_true, if_false]; rw [← hm]; ring
    rw [this, num1]
  have iq : idx (fun i => act m false ta (a i)) (fun i => act m false tb (b i)) q = 5 := by
    have : idx (fun i => act m false ta (a i)) (fun i => act m false tb (b i)) q = num (false, true, 0) := by
      unfold idx; congr 1
      simp only [act, hq.1, hq.2.1, ta, tb, β0, Prod.mk.injEq]
      refine ⟨rfl, rfl, ?_⟩
      simp only [Bool.false_eq_true, if_false, if_true]; ring
    rw [this, num5]
  have iw : idx (fun i => act m false ta (a i)) (fun i => act m false tb (b i)) w = 10 := by
    have : idx (fun i => act m false ta (a i)) (fun i => act m false tb (b i)) w = num (true, false, 0) := by
      unfold idx; congr 1
      simp only [act, hw.1, hw.2.1, ta, tb, β0, Prod.mk.injEq]
      refine ⟨rfl, rfl, ?_⟩
      simp only [Bool.false_eq_true, if_false, if_true]; ring
    rw [this, num10]
  have g0 : g 0 = (false, 0) := by
    rw [← ip, k6]
    simp only [act, hp.1, hp.2.2, ta, tc, Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    simp only [Bool.false_eq_true, if_false]; ring
  have g1' : (g 1).1 = false := by
    rw [← ip', k6]; simp only [act, hp'.2.2]; rfl
  have g5 : g 5 = (true, 0) := by
    rw [← iq, k6]
    simp only [act, hq.1, hq.2.2, ta, tc, Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    simp only [Bool.false_eq_true, if_false, if_true]; ring
  have g10 : (g 10).1 = true := by
    rw [← iw, k6]; simp only [act, hw.2.2]; rfl
  refine ⟨g, k4 (hac.act hm0 _ _ _ _), k5 (hbc.act hm0 _ _ _ _), ⟨b', k1, k2, k3⟩, ?_⟩
  rintro o ⟨i, hi, rfl⟩
  refine start3_bit _ _ hi (ext_lt _ _) ?_ ?_ ?_ ?_
  · rintro rfl; exact (ext_eq g 0).trans (code_zero _ g0)
  · rintro rfl; exact (ext_eq g 1).trans_lt (code_side0 _ g1')
  · rintro rfl; exact (ext_eq g 5).trans (code_five _ g5)
  · rintro rfl; exact (code_side1 _ g10).trans_eq (ext_eq g 10).symm
end FourRow
