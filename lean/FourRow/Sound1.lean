import FourRow.Core
import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise
/-! # Soundness of the search functions -/
set_option linter.all false
set_option linter.deprecated false
namespace FourRow

theorem force_eq (x : ℕ) (k : ℕ → ℕ) : force x k = k x := by cases x <;> rfl

theorem testBit_sub_log2 {S o : ℕ} (h : S.testBit o) (hne : o ≠ S.log2) :
    (S - 2 ^ S.log2).testBit o := by
  have hS : S ≠ 0 := by rintro rfl; simp at h
  have h1 : 2 ^ S.log2 ≤ S := Nat.log2_self_le hS
  have h2 : S < 2 ^ (S.log2 + 1) := Nat.lt_log2_self
  rcases lt_or_gt_of_ne hne with h3 | h3
  · have : S = 2 ^ S.log2 + (S - 2 ^ S.log2) := by omega
    rw [this, Nat.testBit_two_pow_add_gt h3] at h
    exact h
  · have : S < 2 ^ o := lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) h3)
    rw [Nat.testBit_lt_two_pow this] at h
    simp at h

section
variable {J nb it : ℕ} {leaf : ℕ → ℕ → ℕ}

theorem run_succ (f A S s : ℕ) : run J nb it leaf (f+1) A S s =
    if s = 0 then 0 else if S = 0 then s else
      run J nb it leaf f A (S - 2 ^ S.log2)
        (if s % 128 < J then
          run J nb it leaf f (A &&& (nb >>> (200 * S.log2)))
            ((A &&& (nb >>> (200 * S.log2))) &&& (it >>> (200 * (s % 128)))) (s >>> 7)
         else leaf (A &&& (nb >>> (200 * S.log2))) (s >>> 7)) := by
  have aux : run J nb it leaf (f+1) A S s = bif Nat.beq s 0 then 0 else
    Nat.rec s (fun S' _ => force (Nat.succ S') fun S =>
      force (Nat.log2 S) fun o =>
      force (Nat.land A (Nat.shiftRight nb (Nat.mul 200 o))) fun A' =>
      force (Nat.mod s 128) fun d =>
      force (Nat.shiftRight s 7) fun s' =>
      force (bif Nat.blt d J then run J nb it leaf f A' (Nat.land A' (Nat.shiftRight it (Nat.mul 200 d))) s'
        else leaf A' s') fun s1 =>
      run J nb it leaf f A (Nat.sub S (Nat.pow 2 o)) s1) S := rfl
  rw [aux]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rfl
  · have h1 : Nat.beq s 0 = false := by
      rw [← Bool.not_eq_true, Nat.beq_eq]; omega
    rw [h1, if_neg hs.ne']
    cases S with
    | zero => rfl
    | succ S =>
      rw [if_neg (Nat.succ_ne_zero S)]
      simp only [force_eq, cond_false]
      by_cases h2 : s % 128 < J
      · have h3 : Nat.blt (s.mod 128) J = true := by
          rw [Nat.blt_eq]; exact h2
        rw [if_pos h2, h3]; rfl
      · have h3 : Nat.blt (s.mod 128) J = false := by
          rw [← Bool.not_eq_true, Nat.blt_eq]; exact h2
        rw [if_neg h2, h3]; rfl

theorem run_zero (f A S : ℕ) : run J nb it leaf f A S 0 = 0 := by
  cases f with
  | zero => rfl
  | succ f => rw [run_succ, if_pos rfl]

variable (Sol : ℕ → Prop)
  (hit : ∀ j < J, ∃ o, Sol o ∧ (it >>> (200*j)).testBit o)
  (hnb : ∀ o o', Sol o → Sol o' → (nb >>> (200*o)).testBit o')
  (hleaf : ∀ A s, (∀ o, Sol o → A.testBit o) → leaf A s = 0)
include hit hnb hleaf

theorem run_sound : ∀ f A S s, (∀ o, Sol o → A.testBit o) → (∃ o, Sol o ∧ S.testBit o) →
    run J nb it leaf f A S s = 0 := by
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro A S s hA ⟨o, ho, hoS⟩
    rw [run_succ]
    split_ifs with h1 h2 h3 h4
    · rfl
    · subst h2; simp at hoS
    all_goals
      by_cases hS : Sol S.log2
      · have hA' : ∀ o, Sol o → (A &&& (nb >>> (200 * S.log2))).testBit o := by
          intro o ho
          rw [Nat.testBit_and, hA o ho, hnb _ _ hS ho]; rfl
        first
          | (obtain ⟨o', ho', hi⟩ := hit _ h3
             rw [ih _ _ _ hA' ⟨o', ho', by rw [Nat.testBit_and, hA' o' ho', hi]; rfl⟩, run_zero])
          | rw [hleaf _ _ hA', run_zero]
      · exact ih _ _ _ hA ⟨o, ho, testBit_sub_log2 hoS (by rintro rfl; exact hS ho)⟩

theorem enter_sound (f A s : ℕ) (hA : ∀ o, Sol o → A.testBit o) :
    enter J nb it leaf f A s = 0 := by
  unfold enter
  simp only [force_eq]
  cases h0 : Nat.beq s 0 with
  | true => rfl
  | false =>
    simp only [cond_false]
    cases h : Nat.blt (s.mod 128) J with
    | false => exact hleaf _ _ hA
    | true =>
      rw [Nat.blt_eq] at h
      obtain ⟨o', ho', hi⟩ := hit _ h
      refine run_sound Sol hit hnb hleaf _ _ _ _ hA ⟨o', ho', ?_⟩
      change (A &&& (it >>> (200 * (s.mod 128)))).testBit o' = true
      rw [Nat.testBit_and, hA o' ho', hi]; rfl
end

theorem testBit_orN (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (orN n f).testBit i = true ↔ ∃ k < n, (f k).testBit i = true := by
  induction n with
  | zero => simp [orN]
  | succ n ih =>
    have : orN (n+1) f = orN n f ||| f n := by
      have h : orN (n+1) f = force (orN n f) (fun a => Nat.lor a (f n)) := rfl
      rw [h, force_eq]; rfl
    rw [this, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
      · exact Or.inl ⟨k, h', h⟩
      · exact Or.inr h

theorem testBit_orL (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (orL l f).testBit i = true ↔ ∃ j ∈ l, (f j).testBit i = true := by
  induction l with
  | nil => simp [orL]
  | cons a l ih =>
    have : orL (a :: l) f = f a ||| orL l f := rfl
    rw [this, Nat.testBit_or, Bool.or_eq_true, ih]
    simp

theorem andN_iff (n : ℕ) (f : ℕ → Bool) : andN n f = true ↔ ∀ k < n, f k = true := by
  induction n with
  | zero => simp [andN]
  | succ n ih =>
    have : andN (n+1) f = (f n && andN n f) := rfl
    rw [this, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
      · exact h2 k h'
      · exact h1
    · intro h
      exact ⟨h n (by omega), fun k hk => h k (by omega)⟩

theorem mem_js (o : ℕ) (rs : List ℕ) (k j : ℕ) :
    j ∈ js o k rs ↔ ∃ i, ∃ h : i < rs.length, j = k + 20*i + slot (dig rs[i] (o/10)) (o%10) := by
  induction rs generalizing k with
  | nil => simp [js]
  | cons r rs ih =>
    rw [js, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, h, e⟩)
      · exact ⟨0, by simp, by simpa using h⟩
      · exact ⟨i+1, by simpa using h, by simp only [List.getElem_cons_succ]; omega⟩
    · rintro ⟨i, h, e⟩
      cases i with
      | zero => left; simpa using e
      | succ i =>
        right
        simp only [List.getElem_cons_succ] at e
        exact ⟨i, by simpa using h, by omega⟩

theorem testBit_itOf (rs : List ℕ) (j o : ℕ) (ho : o < 200) :
    (itOf rs >>> (200*j)).testBit o = true ↔ j ∈ its rs o := by
  rw [Nat.testBit_shiftRight, itOf, testBit_orN]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [testBit_orL] at h
    obtain ⟨j', hj', h⟩ := h
    change (2 ^ (200*j'+k)).testBit _ = true at h
    rw [Nat.testBit_two_pow] at h
    have h : 200*j'+k = 200*j+o := by simpa using h
    obtain rfl : j' = j := by omega
    obtain rfl : k = o := by omega
    exact hj'
  · intro h
    refine ⟨o, ho, ?_⟩
    rw [testBit_orL]
    refine ⟨j, h, ?_⟩
    change (2 ^ (200*j+o)).testBit _ = true
    rw [Nat.testBit_two_pow]; simp

/-- two rows (as digit functions) are orthogonal: every slot occurs exactly once -/
def G (a b : ℕ → ℕ) : Prop :=
  (∀ j < 20, ∃ c < 20, slot (a c) (b c) = j) ∧
  ∀ c < 20, ∀ c' < 20, slot (a c) (b c) = slot (a c') (b c') → c = c'

theorem slot_lt {a b : ℕ} (ha : a < 10) (hb : b < 10) : slot a b < 20 := by
  unfold slot; omega

/-- the cells of the row `u` -/
def Sol (u : ℕ → ℕ) (o : ℕ) : Prop := ∃ c < 20, o = 10*c + u c

section
variable {rs : List ℕ} {u : ℕ → ℕ} (hu : ∀ c < 20, u c < 10)
  (hG : ∀ r ∈ rs, G (dig r) u)
include hu hG

theorem hit_of : ∀ j < 20 + 20 * rs.length, ∃ o, Sol u o ∧ (itOf rs >>> (200*j)).testBit o = true := by
  intro j hj
  have key : ∀ c < 20, j ∈ its rs (10*c+u c) → ∃ o, Sol u o ∧ (itOf rs >>> (200*j)).testBit o = true := by
    intro c hc h
    exact ⟨_, ⟨c, hc, rfl⟩, (testBit_itOf _ _ _ (by have := hu c hc; omega)).2 h⟩
  by_cases h : j < 20
  · refine key j h ?_
    have := hu j h
    rw [its, List.mem_cons]; left; omega
  · have hi : (j-20)/20 < rs.length := by omega
    obtain ⟨c, hc, e⟩ := (hG _ (List.getElem_mem hi)).1 ((j-20)%20) (by omega)
    refine key c hc ?_
    have := hu c hc
    rw [its, List.mem_cons]; right
    rw [mem_js]
    refine ⟨_, hi, ?_⟩
    rw [show (10*c+u c)/10 = c by omega, show (10*c+u c)%10 = u c by omega, e]
    omega

variable (hr : ∀ r ∈ rs, ∀ c < 20, dig r c < 10)
include hr

theorem hnb_of (o o' : ℕ) (h : Sol u o) (h' : Sol u o') :
    (nbOf rs (itOf rs) >>> (200*o)).testBit o' = true := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  have h1 := hu c hc
  have h2 := hu c' hc'
  rw [Nat.testBit_shiftRight, nbOf, testBit_orN]
  refine ⟨10*c+u c, by omega, ?_⟩
  change (((_ ||| _ : ℕ) <<< _ : ℕ)).testBit _ = true
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
  refine ⟨by simp, ?_⟩
  rw [Nat.add_sub_cancel_left, Nat.testBit_or, Bool.or_eq_true]
  by_cases hcc : c = c'
  · subst hcc; right
    change (2 ^ _).testBit _ = true
    rw [Nat.testBit_two_pow]; simp
  · left
    change (_ ^^^ _ : ℕ).testBit _ = true
    rw [Nat.testBit_xor]
    have hf : full.testBit (10*c'+u c') = true := by
      rw [full, Nat.testBit_two_pow_sub_one]; simp; omega
    rw [hf]
    have : ¬ ((orL (its rs (10*c+u c)) fun j =>
        Nat.land (Nat.shiftRight (itOf rs) (200*j)) full).testBit (10*c'+u c') = true) := by
      rw [testBit_orL]
      rintro ⟨j, hj, hb⟩
      change ((itOf rs >>> (200*j)) &&& full).testBit _ = true at hb
      rw [Nat.testBit_and, hf, Bool.and_true, testBit_itOf _ _ _ (by omega)] at hb
      rw [its, List.mem_cons, mem_js] at hj hb
      rw [show (10*c+u c)/10 = c by omega, show (10*c+u c)%10 = u c by omega] at hj
      rw [show (10*c'+u c')/10 = c' by omega, show (10*c'+u c')%10 = u c' by omega] at hb
      rcases hj with hj | ⟨i, hi, hj⟩ <;> rcases hb with hb | ⟨i', hi', hb⟩
      · omega
      · omega
      · omega
      · have s1 := slot_lt (hr _ (List.getElem_mem hi) c hc) h1
        have s2 := slot_lt (hr _ (List.getElem_mem hi') c' hc') h2
        obtain rfl : i = i' := by omega
        exact hcc ((hG _ (List.getElem_mem hi)).2 c hc c' hc' (by omega))
    rw [Bool.not_eq_true] at this
    rw [this]; rfl

theorem enter_sound' {leaf : ℕ → ℕ → ℕ}
    (hleaf : ∀ A s, (∀ o, Sol u o → A.testBit o = true) → leaf A s = 0)
    (f A s : ℕ) (hA : ∀ o, Sol u o → A.testBit o = true) :
    enter (20 + 20 * rs.length) (nbOf rs (itOf rs)) (itOf rs) leaf f A s = 0 :=
  enter_sound (Sol u) (hit_of hu hG) (hnb_of hu hG hr) hleaf f A s hA
end
end FourRow
