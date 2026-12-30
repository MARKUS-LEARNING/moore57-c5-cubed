import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
/-!
# The counting steps

The 31 subgroups of order 5 of C5×C5×C5 ("lines") and its 31 subgroups of order 25 ("planes") are
both indexed by `Fin 31`, through the 31 vectors `pt i` of `(ZMod 5)³`, one on each line through 0.
Line `j` lies in plane `i` when `pt i ⬝ pt j = 0`.
-/
set_option linter.all false
namespace Moore57
open Finset

/-- normalised vectors: (1,a,b), (0,1,b), (0,0,1) -/
def pt (i : Fin 31) : ZMod 5 × ZMod 5 × ZMod 5 :=
  if i.val < 25 then (1, (i.val / 5 : ℕ), (i.val : ZMod 5))
  else if i.val < 30 then (0, 1, (i.val : ZMod 5)) else (0, 0, 1)

/-- line `j` lies in plane `i` -/
def inc (i j : Fin 31) : Prop :=
  (pt i).1 * (pt j).1 + (pt i).2.1 * (pt j).2.1 + (pt i).2.2 * (pt j).2.2 = 0
instance (i j) : Decidable (inc i j) := by unfold inc; infer_instance

/-- every nonzero vector is a multiple of exactly one `pt i`, so `Fin 31` does list the lines -/
theorem pt_covers : ∀ v : ZMod 5 × ZMod 5 × ZMod 5, v ≠ 0 →
    ∃! i, ∃ c : ZMod 5, (c * (pt i).1, c * (pt i).2.1, c * (pt i).2.2) = v := by
  have h : ∀ v : ZMod 5 × ZMod 5 × ZMod 5, v ≠ 0 →
    (univ.filter fun i => ∃ c : ZMod 5, (c * (pt i).1, c * (pt i).2.1, c * (pt i).2.2) = v).card = 1 := by
    decide +kernel
  intro v hv
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (h v hv)
  refine ⟨i, ?_, fun j hj => ?_⟩
  · have : i ∈ ({i} : Finset (Fin 31)) := by simp
    rw [← hi] at this; simpa using this
  · have : j ∈ univ.filter fun i => ∃ c : ZMod 5, (c * (pt i).1, c * (pt i).2.1, c * (pt i).2.2) = v := by
      simpa using hj
    rw [hi] at this; simpa using this

theorem inc_symm : ∀ i j, inc i j ↔ inc j i := by decide +kernel
theorem six : ∀ i, (univ.filter fun j => inc i j).card = 6 := by decide +kernel
theorem one_common : ∀ i i', i ≠ i' → (univ.filter fun j => inc i j ∧ inc i' j).card = 1 := by decide +kernel

/-- number of members of `A` through line `j` -/
def deg (A : Finset (Fin 31)) (j : Fin 31) : ℕ := (A.filter fun i => inc i j).card

theorem sum_deg (A : Finset (Fin 31)) : ∑ j, deg A j = 6 * A.card := by
  simp only [deg, card_filter]
  rw [sum_comm]
  simp only [← card_filter, six]; simp [mul_comm]

theorem sum_deg_sq (A : Finset (Fin 31)) : ∑ j, deg A j * deg A j = 5 * A.card + A.card * A.card := by
  have h : ∀ j, deg A j * deg A j = ∑ i ∈ A, ∑ i' ∈ A, if inc i j ∧ inc i' j then 1 else 0 := by
    intro j
    simp only [deg, card_filter, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
    by_cases h1 : inc i j <;> by_cases h2 : inc i' j <;> simp [h1, h2]
  simp only [h]
  rw [sum_comm]
  have h2 : ∀ i ∈ A, ∑ j, ∑ i' ∈ A, (if inc i j ∧ inc i' j then 1 else 0) = 5 + A.card := by
    intro i hi
    rw [sum_comm]
    simp only [← card_filter]
    have : ∀ i' ∈ A, (univ.filter fun j => inc i j ∧ inc i' j).card = 1 + if i' = i then 5 else 0 := by
      intro i' _
      by_cases e : i' = i
      · subst e; simp [six]
      · rw [one_common _ _ (Ne.symm e)]; simp [e]
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq' A i]
    simp [hi]; ring
  rw [sum_congr rfl h2, sum_const, smul_eq_mul]; ring

/-- **The five cases are all of them.** If every line lies in 0, 1 or 5 members of a set `A` of
planes, then `A` has 0, 1, 5 or 25 members. -/
theorem planes_card (A : Finset (Fin 31)) (h : ∀ j, deg A j = 0 ∨ deg A j = 1 ∨ deg A j = 5) :
    A.card = 0 ∨ A.card = 1 ∨ A.card = 5 ∨ A.card = 25 := by
  have key : ∀ j, deg A j * deg A j + 4 * (if deg A j = 0 then 0 else 1) + 0 =
      6 * deg A j - (if deg A j = 0 then 0 else 1) := by
    intro j; rcases h j with e | e | e <;> simp [e]
  have k2 : ∀ j, deg A j * deg A j + 5 * (if deg A j = 0 then 0 else 1) = 6 * deg A j := by
    intro j; rcases h j with e | e | e <;> simp [e]
  have s := Finset.sum_congr (rfl : (univ : Finset (Fin 31)) = univ) fun j _ => k2 j
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_deg, sum_deg_sq] at s
  have hle : ∑ j : Fin 31, (if deg A j = 0 then 0 else 1) ≤ 31 := by
    calc _ ≤ ∑ j : Fin 31, 1 := sum_le_sum fun j _ => by split_ifs <;> omega
      _ = 31 := by simp
  have hA : A.card ≤ 31 := by simpa using card_le_univ A
  generalize ∑ j : Fin 31, (if deg A j = 0 then 0 else 1) = t at *
  have h4 : ∃ f, ∑ j, deg A j * deg A j = ∑ j, deg A j + 20 * f := by
    refine ⟨∑ j, if deg A j = 5 then 1 else 0, ?_⟩
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases h j with e | e | e <;> simp [e]
  obtain ⟨f, hf⟩ := h4
  rw [sum_deg, sum_deg_sq] at hf
  generalize A.card = n at *
  interval_cases n <;> omega

/-- the number of lines on 5 members -/
theorem five_count (A : Finset (Fin 31)) (h : ∀ j, deg A j = 0 ∨ deg A j = 1 ∨ deg A j = 5) :
    5 * A.card + A.card * A.card = 6 * A.card + 20 * (univ.filter fun j => deg A j = 5).card := by
  rw [← sum_deg_sq, ← sum_deg, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases h j with e | e | e <;> simp [e]

/-- Case C geometry: five planes share one line, and every other line lies in at most one of them. -/
theorem planes_five (A : Finset (Fin 31)) (h : ∀ j, deg A j = 0 ∨ deg A j = 1 ∨ deg A j = 5)
    (h5 : A.card = 5) : ∃ j, (∀ i ∈ A, inc i j) ∧ ∀ j', j' ≠ j → deg A j' ≤ 1 := by
  have := five_count A h
  rw [h5] at this
  obtain ⟨j, hj⟩ := card_eq_one.1 (show (univ.filter fun j => deg A j = 5).card = 1 by omega)
  have hj5 : deg A j = 5 := by
    have : j ∈ ({j} : Finset (Fin 31)) := by simp
    rw [← hj] at this; simpa using this
  refine ⟨j, fun i hi => ?_, fun j' hne => ?_⟩
  · have e : A.filter (fun i => inc i j) = A := eq_of_subset_of_card_le (filter_subset _ _) (by
      change A.card ≤ deg A j; omega)
    rw [← e] at hi; exact (mem_filter.1 hi).2
  · rcases h j' with e | e | e
    · omega
    · omega
    · exact absurd (by
        have : j' ∈ univ.filter fun j => deg A j = 5 := by simp [e]
        rw [hj] at this; simpa using this) hne

/-- Case B geometry: 25 planes are those missing one line; the other 30 lines lie in 5 each. -/
theorem planes_25 (A : Finset (Fin 31)) (h : ∀ j, deg A j = 0 ∨ deg A j = 1 ∨ deg A j = 5)
    (h25 : A.card = 25) : ∃ j, (∀ i ∈ A, ¬ inc i j) ∧ ∀ j', j' ≠ j → deg A j' = 5 := by
  have h30 := five_count A h
  rw [h25] at h30
  have hs := sum_deg A
  rw [h25] at hs
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 31))) (fun j => deg A j = 5)
  rw [card_univ, Fintype.card_fin] at hsplit
  obtain ⟨j, hj⟩ := card_eq_one.1 (show (univ.filter fun j => ¬ deg A j = 5).card = 1 by omega)
  have hother : ∀ j', j' ≠ j → deg A j' = 5 := by
    intro j' hne
    by_contra e
    have : j' ∈ univ.filter fun j => ¬ deg A j = 5 := by simp [e]
    rw [hj] at this; exact hne (by simpa using this)
  refine ⟨j, fun i hi hinc => ?_, hother⟩
  have : ∑ j' ∈ univ.erase j, deg A j' = 150 := by
    rw [sum_congr rfl fun j' hj' => hother j' (ne_of_mem_erase hj'), sum_const, card_erase_of_mem (mem_univ _)]
    simp
  rw [← add_sum_erase _ _ (mem_univ j), this] at hs
  have : 0 < deg A j := card_pos.2 ⟨i, by simp [hi, hinc]⟩
  omega

/-- Case D: three mutually perpendicular ±1 vectors need a length divisible by 4. -/
theorem three_signs (n : ℕ) (u v w : Fin n → ℤ) (hu : ∀ i, u i = 1 ∨ u i = -1)
    (hv : ∀ i, v i = 1 ∨ v i = -1) (hw : ∀ i, w i = 1 ∨ w i = -1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0) : (4 : ℤ) ∣ n := by
  have h : ∀ i, (4:ℤ) ∣ 1 + u i * v i + u i * w i + v i * w i := by
    intro i; rcases hu i with a | a <;> rcases hv i with b | b <;> rcases hw i with c | c <;> simp [a, b, c]
  have := Finset.dvd_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, huv, huw, hvw] at this
  simpa using this

theorem case_D (u v w : Fin 10 → ℤ) (hu : ∀ i, u i = 1 ∨ u i = -1)
    (hv : ∀ i, v i = 1 ∨ v i = -1) (hw : ∀ i, w i = 1 ∨ w i = -1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0) : False := by
  have := three_signs 10 u v w hu hv hw huv huw hvw
  omega

/-- Case A: the congruence 10 + 75x is never a multiple of 25. -/
theorem case_A (x y : ℕ) : 10 + 75 * x ≠ 25 * y := by omega

/-- Case B: 30 orbits of 25 and 25 pentagons leave 19 full orbits, but 25 are needed. -/
theorem case_B (full : ℕ) (hcount : 3250 = 30 * 25 + 25 * 5 + 125 * full) (hneed : 25 ≤ full) : False := by omega

/-- Case C (and D): the number `h` of further Hoffman–Singleton lines is 4 modulo 5. -/
theorem case_C_count (h full : ℕ) (hcount : 3250 = 50 + 50 * h + 125 * full) : h % 5 = 4 := by omega
theorem case_C_count' (h full : ℕ) (hh : h ≤ 5) (hcount : 3250 = 50 + 50 * h + 125 * full) :
    h = 4 ∧ full = 24 := by omega

/-- Case E: `H` Hoffman–Singleton lines come in fives. -/
theorem case_E_count (H full : ℕ) (hcount : 3250 = 50 * H + 125 * full) :
    ∃ k, H = 5 * k ∧ full = 26 - 2 * k := ⟨H / 5, by omega, by omega⟩
theorem case_E_k_le (k full : ℕ) (hk : k ≤ 6) (h : full = 26 - 2 * k) (h20 : 1 ≤ k → 20 ≤ full) : k ≤ 3 := by omega
theorem case_E0 (full : ℕ) (h : full = 26) (hneed : 62 ≤ full) : False := by omega
/-- k = 1: `p` of the 52 pairs have a full orbit, the rest need two of the 50 contributions. -/
theorem case_E1 (p : ℕ) (hp : p ≤ 24) (h : 2 * (52 - p) ≤ 50) : False := by omega

/-- some plane avoids a given line -/
theorem avoids : ∀ j, ∃ i, ¬ inc i j := by decide +kernel

/-- k = 2. `H` is the set of Hoffman–Singleton lines, `g` the multiplicities in the numbers a₁.
Hypotheses `hp`, `ht` say that the trace sums over each plane and over the group are divisible by the
order; `hr` counts contributions, `r` being the number of full orbits which contribute. -/
theorem case_E2 (H : Finset (Fin 31)) (hH : H.card = 10) (g : Fin 31 → ℕ) (r : ℕ) (hr22 : r ≤ 22)
    (hp : ∀ i, (25 : ℤ) ∣ 1729 + ∑ j ∈ univ.filter (fun j => inc i j),
      4 * ((if j ∈ H then 24 else -1) + 5 * (g j : ℤ)))
    (ht : (125 : ℤ) ∣ 1729 + ∑ j, 4 * ((if j ∈ H then 24 else -1) + 5 * (g j : ℤ)))
    (hr : ∑ j, 2 * ((if j ∈ H then 25 else 50) + 75 * g j) = 10 * 10 * 25 + 125 * r) : False := by
  have e1 : ∑ j : Fin 31, (if j ∈ H then (24:ℤ) else -1) = 25 * H.card - 31 := by
    have : ∀ j : Fin 31, (if j ∈ H then (24:ℤ) else -1) = 25 * (if j ∈ H then 1 else 0) - 1 := by
      intro j; split_ifs <;> norm_num
    simp only [this, sum_sub_distrib, ← mul_sum]; simp
  have e2 : ∑ j : Fin 31, (if j ∈ H then 25 else 50) + 25 * H.card = 1550 := by
    have : ∀ j : Fin 31, (if j ∈ H then 25 else 50) + 25 * (if j ∈ H then 1 else 0) = 50 := by
      intro j; split_ifs <;> norm_num
    have t := Finset.sum_congr (rfl : (univ : Finset (Fin 31)) = univ) fun j _ => this j
    rw [sum_add_distrib, ← mul_sum] at t; simpa using t
  rw [← mul_sum, sum_add_distrib, ← mul_sum, e1, hH] at ht
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hr
  rw [hH] at e2
  have hG : ∑ j, g j = 1 := by
    have : ((∑ j, g j : ℕ) : ℤ) = ∑ j, (g j : ℤ) := by push_cast; rfl
    rw [← this] at ht
    generalize ∑ j, g j = G at *
    generalize ∑ j : Fin 31, (if j ∈ H then 25 else 50) = B at *
    push_cast at ht
    omega
  obtain ⟨j, -, hj⟩ : ∃ j ∈ univ, g j ≠ 0 := by
    apply exists_ne_zero_of_sum_ne_zero; rw [hG]; exact one_ne_zero
  have hz : ∀ j', j' ≠ j → g j' = 0 := by
    intro j' hne
    have h1 := add_sum_erase univ g (mem_univ j)
    have h2 := single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨hne, mem_univ j'⟩)
    omega
  obtain ⟨i, hi⟩ := avoids j
  have := hp i
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at this
  have s0 : ∑ j' ∈ univ.filter (fun j => inc i j), (g j' : ℤ) = 0 := by
    refine sum_eq_zero fun j' hj' => ?_
    rw [hz j' (by rintro rfl; exact hi (mem_filter.1 hj').2)]; rfl
  have s1 : ∑ j' ∈ univ.filter (fun j => inc i j), (if j' ∈ H then (24:ℤ) else -1)
      = 25 * (∑ j' ∈ univ.filter (fun j => inc i j), if j' ∈ H then 1 else 0) - 6 := by
    have : ∀ j : Fin 31, (if j ∈ H then (24:ℤ) else -1) = 25 * (if j ∈ H then 1 else 0) - 1 := by
      intro j; split_ifs <;> norm_num
    simp only [this, sum_sub_distrib, ← mul_sum, sum_const, six]; simp
  rw [s0, s1] at this
  omega

/-- k = 3: at most 3 of the lines in each plane leaves room for at most 13 lines. -/
theorem case_E3 (H : Finset (Fin 31)) (hH : H.card = 15) (h : ∀ i, deg H i ≤ 3) : False := by
  obtain ⟨j, hj⟩ := card_pos.1 (show 0 < H.card by omega)
  -- count pairs (i, j') with i a plane through j and j' ∈ H in i
  have h1 : ∑ i ∈ univ.filter (fun i => inc j i), deg H i = 6 + (H.card - 1) := by
    simp only [deg, card_filter]
    rw [sum_comm, ← add_sum_erase _ _ hj]
    simp only [← card_filter, filter_filter]
    congr 1
    · simp [six]
    · rw [sum_congr rfl fun j' hj' => one_common j j' (ne_of_mem_erase hj').symm]
      simp [card_erase_of_mem hj]
  have h2 : ∑ i ∈ univ.filter (fun i => inc j i), deg H i ≤ 6 * 3 := by
    rw [← six j, ← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun i _ => h i
  omega
end Moore57
