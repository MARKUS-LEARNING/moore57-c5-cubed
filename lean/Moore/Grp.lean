import FourRow.Counting
import Moore.Trace
/-! # Subgroups of `T`, orbits and divisibility -/
set_option linter.all false
set_option linter.deprecated false
namespace Moore57
open Finset

/-- a subgroup of `T`, as a finite set -/
structure Sub (Q : Finset T) : Prop where
  zero : (0:T) ∈ Q
  add : ∀ x ∈ Q, ∀ y ∈ Q, x + y ∈ Q

def dot (a x : T) : ZMod 5 := a.1 * x.1 + a.2.1 * x.2.1 + a.2.2 * x.2.2
def line (j : Fin 31) : Finset T := univ.filter fun x => ∃ c : ZMod 5, x = c • pt j
def plane (i : Fin 31) : Finset T := univ.filter fun x => dot (pt i) x = 0

theorem inc_dot (i j : Fin 31) : inc i j ↔ dot (pt i) (pt j) = 0 := Iff.rfl
theorem dot_add (a x y : T) : dot a (x+y) = dot a x + dot a y := by simp only [dot, Prod.fst_add, Prod.snd_add]; ring
theorem dot_smul (a x : T) (c : ZMod 5) : dot a (c • x) = c * dot a x := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem Sub.smul {Q : Finset T} (h : Sub Q) (c : ZMod 5) {x : T} (hx : x ∈ Q) : c • x ∈ Q := by
  have : ∀ n : ℕ, (n : ZMod 5) • x ∈ Q := by
    intro n
    induction n with
    | zero => simpa using h.zero
    | succ n ih => rw [Nat.cast_succ, add_smul, one_smul]; exact h.add _ ih _ hx
  have := this c.val
  rwa [ZMod.natCast_zmod_val] at this
theorem Sub.neg {Q : Finset T} (h : Sub Q) {x : T} (hx : x ∈ Q) : -x ∈ Q := by
  have := h.smul (-1) hx; simpa using this
theorem Sub.iff {Q : Finset T} (h : Sub Q) {x : T} (hx : x ∈ Q) (y : T) : x + y ∈ Q ↔ y ∈ Q :=
  ⟨fun e => by have := h.add _ (h.neg hx) _ e; simpa using this, h.add _ hx _⟩

theorem sub_line (j) : Sub (line j) := by
  constructor
  · simp only [line, mem_filter, mem_univ, true_and]; exact ⟨0, by simp⟩
  · simp only [line, mem_filter, mem_univ, true_and]
    rintro x ⟨c, rfl⟩ y ⟨d, rfl⟩; exact ⟨c+d, by rw [add_smul]⟩
theorem sub_plane (i) : Sub (plane i) := by
  constructor
  · rw [plane, mem_filter]; exact ⟨mem_univ _, by simp [dot]⟩
  · simp only [plane, mem_filter, mem_univ, true_and, dot_add]
    intro x hx y hy; rw [hx, hy, add_zero]
theorem sub_univ : Sub (univ : Finset T) := ⟨mem_univ _, fun _ _ _ _ => mem_univ _⟩
theorem sub_inter {P Q : Finset T} (h : Sub P) (h' : Sub Q) : Sub (P ∩ Q) :=
  ⟨mem_inter.2 ⟨h.zero, h'.zero⟩, fun x hx y hy => by
    rw [mem_inter] at *; exact ⟨h.add _ hx.1 _ hy.1, h'.add _ hx.2 _ hy.2⟩⟩

theorem pt_ne : ∀ j, pt j ≠ 0 := by decide +kernel
theorem card_line : ∀ j, (line j).card = 5 := by decide +kernel
theorem card_plane : ∀ i, (plane i).card = 25 := by decide +kernel
theorem card_T : (univ : Finset T).card = 125 := by decide +kernel
theorem pt_mem_line (j) : pt j ∈ line j := by
  simp only [line, mem_filter, mem_univ, true_and]; exact ⟨1, by simp⟩
theorem pt_mem_plane (i j) : pt j ∈ plane i ↔ inc i j := by simp [plane, inc_dot]

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem line_sub {Q : Finset T} (h : Sub Q) (j) : line j ⊆ Q ↔ pt j ∈ Q := by
  refine ⟨fun e => e (pt_mem_line j), fun e x hx => ?_⟩
  simp only [line, mem_filter, mem_univ, true_and] at hx
  obtain ⟨c, rfl⟩ := hx; exact h.smul c e
theorem line_sub_plane (i j) : line j ⊆ plane i ↔ inc i j := by rw [line_sub (sub_plane i), pt_mem_plane]

/-- every nonzero element lies on a line, which it spans -/
theorem on_line {x : T} (hx : x ≠ 0) : ∃ j, ∃ c : ZMod 5, c ≠ 0 ∧ x = c • pt j := by
  obtain ⟨j, ⟨c, hc⟩, -⟩ := pt_covers x hx
  refine ⟨j, c, ?_, hc.symm⟩
  rintro rfl; apply hx; rw [← hc]; ext <;> simp
theorem on_line' {Q : Finset T} (h : Sub Q) {x : T} (hx : x ≠ 0) (hQ : x ∈ Q) : ∃ j, x ∈ line j ∧ pt j ∈ Q := by
  obtain ⟨j, c, hc, e⟩ := on_line hx
  refine ⟨j, by simp only [line, mem_filter, mem_univ, true_and]; exact ⟨c, e⟩, ?_⟩
  have := h.smul c⁻¹ hQ
  rwa [e, smul_smul, inv_mul_cancel₀ hc, one_smul] at this

theorem span_aux : ∀ i j, inc i j → ∀ j', inc i j' → j ≠ j' → ∀ l, inc i l →
    ∃ a b : ZMod 5, pt l = a • pt j + b • pt j' := by decide +kernel
theorem line_inj : ∀ j j', pt j ∈ line j' → j = j' := by decide +kernel

/-- two different lines in a plane span it -/
theorem span_plane {Q : Finset T} (h : Sub Q) {i j j'} (h1 : inc i j) (h2 : inc i j') (hne : j ≠ j')
    (hj : pt j ∈ Q) (hj' : pt j' ∈ Q) : plane i ⊆ Q := by
  intro x hx
  by_cases h0 : x = 0
  · rw [h0]; exact h.zero
  obtain ⟨l, hl, hli⟩ := on_line' (sub_plane i) h0 hx
  obtain ⟨a, b, e⟩ := span_aux i j h1 j' h2 hne l ((pt_mem_plane _ _).1 hli)
  have : pt l ∈ Q := by rw [e]; exact h.add _ (h.smul _ hj) _ (h.smul _ hj')
  exact (line_sub h l).2 this hl

theorem common_plane {j j'} (hne : j ≠ j') : ∃ i, inc i j ∧ inc i j' := by
  have := one_common j j' hne
  obtain ⟨i, hi⟩ := card_pos.1 (lt_of_lt_of_eq Nat.zero_lt_one this.symm)
  simp only [mem_filter, mem_univ, true_and] at hi
  exact ⟨i, (inc_symm _ _).1 hi.1, (inc_symm _ _).1 hi.2⟩
theorem common_line {i i'} (hne : i ≠ i') : ∃ j, inc i j ∧ inc i' j := by
  have := one_common i i' hne
  obtain ⟨i, hi⟩ := card_pos.1 (lt_of_lt_of_eq Nat.zero_lt_one this.symm)
  simp only [mem_filter, mem_univ, true_and] at hi
  exact ⟨i, hi⟩
theorem common_plane_unique {i i' j j'} (hne : j ≠ j') (h1 : inc i j) (h2 : inc i j') (h3 : inc i' j) (h4 : inc i' j') : i = i' := by
  obtain ⟨a, ha⟩ := card_eq_one.1 (one_common j j' hne)
  have m1 : i ∈ univ.filter fun k => inc j k ∧ inc j' k := by simp [(inc_symm _ _).1 h1, (inc_symm _ _).1 h2]
  have m2 : i' ∈ univ.filter fun k => inc j k ∧ inc j' k := by simp [(inc_symm _ _).1 h3, (inc_symm _ _).1 h4]
  rw [ha, mem_singleton] at m1 m2; rw [m1, m2]

theorem plane_out {Q : Finset T} (h : Sub Q) {i} (hi : plane i ⊆ Q) {y : T} (hy : y ∈ Q) (hyi : y ∉ plane i) : Q = univ := by
  ext x; simp only [mem_univ, iff_true]
  have hy' : dot (pt i) y ≠ 0 := by simpa [plane] using hyi
  let d := dot (pt i) x * (dot (pt i) y)⁻¹
  have : x - d • y ∈ plane i := by
    simp only [plane, mem_filter, mem_univ, true_and]
    rw [sub_eq_add_neg, ← neg_smul, dot_add, dot_smul]
    simp only [d]; field_simp; ring
  have := h.add _ (hi this) _ (h.smul d hy)
  simpa using this

/-- the subgroups of `T`: trivial, the 31 lines, the 31 planes, everything -/
theorem sub_class {Q : Finset T} (h : Sub Q) : Q = {0} ∨ (∃ j, Q = line j) ∨ (∃ i, Q = plane i) ∨ Q = univ := by
  by_cases h0 : ∃ x ∈ Q, x ≠ 0
  · obtain ⟨x, hx, hx0⟩ := h0
    obtain ⟨j, -, hj⟩ := on_line' h hx0 hx
    by_cases h1 : ∃ y ∈ Q, y ∉ line j
    · obtain ⟨y, hy, hyj⟩ := h1
      have hy0 : y ≠ 0 := by rintro rfl; exact hyj (sub_line j).zero
      obtain ⟨j', hj', hj'Q⟩ := on_line' h hy0 hy
      have hne : j ≠ j' := by rintro rfl; exact hyj hj'
      obtain ⟨i, h1, h2⟩ := common_plane hne
      have hi := span_plane h h1 h2 hne hj hj'Q
      by_cases h3 : ∃ z ∈ Q, z ∉ plane i
      · obtain ⟨z, hz, hzi⟩ := h3
        exact Or.inr (Or.inr (Or.inr (plane_out h hi hz hzi)))
      · push Not at h3
        exact Or.inr (Or.inr (Or.inl ⟨i, Subset.antisymm h3 hi⟩))
    · push Not at h1
      exact Or.inr (Or.inl ⟨j, Subset.antisymm h1 ((line_sub h j).2 hj)⟩)
  · push Not at h0
    left; ext x; simp only [mem_singleton]
    exact ⟨h0 x, by rintro rfl; exact h.zero⟩

section
variable {W : Type*} [Fintype W] [DecidableEq W] {adj : W → W → Prop} [DecidableRel adj] {s : T → W → W}

def St (s : T → W → W) (v : W) : Finset T := univ.filter fun x => s x v = v

theorem mem_St (v : W) (x : T) : x ∈ St s v ↔ s x v = v := by simp [St]

theorem sub_St (hs : IsAct adj s) (v : W) : Sub (St s v) := by
  constructor
  · rw [mem_St, hs.zero]
  · intro x hx y hy; rw [mem_St] at *; rw [hs.add, hy, hx]

theorem act_comm (hs : IsAct adj s) (x y : T) (v : W) : s x (s y v) = s y (s x v) := by
  rw [← hs.add, add_comm, hs.add]
theorem St_act (hs : IsAct adj s) (x : T) (v : W) : St s (s x v) = St s v := by
  ext y; rw [mem_St, mem_St, act_comm hs]
  exact ⟨fun e => act_inj hs x e, fun e => by rw [e]⟩

/-- the orbit under `Q` -/
def orb (s : T → W → W) (Q : Finset T) (v : W) : Finset W := Q.image fun x => s x v

theorem self_mem_orb (hs : IsAct adj s) {Q : Finset T} (hQ : Sub Q) (v : W) : v ∈ orb s Q v :=
  mem_image.2 ⟨0, hQ.zero, hs.zero v⟩

theorem orb_eq (hs : IsAct adj s) {Q : Finset T} (hQ : Sub Q) {u v : W} (h : u ∈ orb s Q v) : orb s Q u = orb s Q v := by
  obtain ⟨x, hx, rfl⟩ := mem_image.1 h
  ext w; simp only [orb, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y+x, hQ.add _ hy _ hx, hs.add _ _ _⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y + -x, hQ.add _ hy _ (hQ.neg hx), by rw [← hs.add]; simp⟩

theorem card_orb (hs : IsAct adj s) {Q : Finset T} (hQ : Sub Q) (v : W) :
    (orb s Q v).card * (Q ∩ St s v).card = Q.card := by
  rw [card_eq_sum_card_image (fun x => s x v) Q, orb]
  rw [sum_const_nat (m := (Q ∩ St s v).card)]
  intro w hw
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
  refine card_bij (fun y _ => -x + y) ?_ ?_ ?_
  · intro y hy
    rw [mem_filter] at hy; rw [mem_inter, mem_St]
    exact ⟨hQ.add _ (hQ.neg hx) _ hy.1, by rw [hs.add, hy.2, act_inv hs]⟩
  · intro y _ z _ e; exact add_left_cancel e
  · intro z hz
    rw [mem_inter, mem_St] at hz
    exact ⟨x + z, by rw [mem_filter]; exact ⟨hQ.add _ hx _ hz.1, by simp only [hs.add, hz.2]⟩, by simp⟩

/-- the number of points of an invariant set is (number of orbits) × (orbit size) -/
theorem card_orbits (hs : IsAct adj s) {Q : Finset T} (hQ : Sub Q) (B : Finset W) (hB : ∀ v ∈ B, ∀ x ∈ Q, s x v ∈ B)
    (k : ℕ) (hk : ∀ v ∈ B, (orb s Q v).card = k) : B.card = (B.image (orb s Q)).card * k := by
  rw [card_eq_sum_card_image (orb s Q) B]
  apply sum_const_nat
  intro O hO
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hO
  rw [← hk v hv]
  congr 1
  ext u; rw [mem_filter]
  constructor
  · rintro ⟨_, e⟩; rw [← e]; exact self_mem_orb hs hQ u
  · intro hu
    refine ⟨?_, orb_eq hs hQ hu⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hu; exact hB v hv x hx
end
end Moore57
