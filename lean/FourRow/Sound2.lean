import FourRow.Sound1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
/-! # Rows of signed residues, and how symmetries act on them -/
set_option linter.all false
set_option linter.deprecated false
namespace FourRow

/-- An entry: a side and a residue mod 5. -/
abbrev Cell := Bool × ZMod 5
abbrev Row := Fin 20 → Cell

/-- Two rows are compatible when, for each choice of sides, all differences are different. -/
def Good {α : Type*} (f g : α → Cell) : Prop :=
  Function.Injective fun c => ((f c).1, (g c).1, (g c).2 - (f c).2)

theorem Good.symm {α : Type*} {f g : α → Cell} (h : Good f g) : Good g f := by
  intro c c' e
  apply h
  simp only [Prod.mk.injEq] at e ⊢
  refine ⟨e.2.1, e.1, ?_⟩
  have := e.2.2
  linear_combination -this

/-- flip the sides, scale by `m`, and shift each side -/
def act (m : ZMod 5) (f : Bool) (t : Bool → ZMod 5) (p : Cell) : Cell := (xor p.1 f, m * p.2 + t p.1)

theorem Good.act {α : Type*} {p q : α → Cell} (h : Good p q) {m : ZMod 5} (hm : m ≠ 0)
    (f f' : Bool) (t t' : Bool → ZMod 5) :
    Good (fun c => act m f t (p c)) (fun c => act m f' t' (q c)) := by
  intro c c' e
  simp only [FourRow.act, Prod.mk.injEq, Bool.xor_left_inj] at e
  obtain ⟨e1, e2, e3⟩ := e
  apply h
  simp only [Prod.mk.injEq]
  refine ⟨e1, e2, ?_⟩
  rw [e1, e2] at e3
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply mul_left_cancel₀ hm
  linear_combination e3

theorem Good.comp {α β : Type*} {p q : α → Cell} (h : Good p q) {e : β → α} (he : Function.Injective e) :
    Good (p ∘ e) (q ∘ e) := fun _ _ x => he (h x)

theorem Good.shift {α : Type*} {p q : α → Cell} (h : Good p q) (d : α → ZMod 5) :
    Good (fun c => ((p c).1, (p c).2 - d c)) (fun c => ((q c).1, (q c).2 - d c)) := by
  intro c c' e
  apply h
  simpa using e

/-- number of a (side, side, difference) triple -/
def num (x : Bool × Bool × ZMod 5) : Fin 20 :=
  ⟨10 * x.1.toNat + 5 * x.2.1.toNat + x.2.2.val, by
    have := ZMod.val_lt x.2.2; have := Bool.toNat_le x.1; have := Bool.toNat_le x.2.1; omega⟩

theorem num_bij : Function.Bijective num := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide +kernel, by simp [Fintype.card_prod, ZMod.card]⟩

def row1 : Row := fun c => (decide (10 ≤ c.val), 0)
def row2 : Row := fun c => (decide (5 ≤ c.val % 10), (c.val : ZMod 5))

theorem row_num : ∀ x : Bool × Bool × ZMod 5, row1 (num x) = (x.1, 0) ∧ row2 (num x) = (x.2.1, x.2.2) := by
  decide +kernel

/-- the value `0..9` of a cell -/
def code (p : Cell) : ℕ := 5 * p.1.toNat + p.2.val

theorem code_lt (p : Cell) : code p < 10 := by
  have := ZMod.val_lt p.2; have := Bool.toNat_le p.1; unfold code; omega
theorem code_inj : Function.Injective code := by
  have : ∀ p q : Cell, code p = code q → p = q := by decide +kernel
  exact this
theorem slot_code : ∀ p q : Cell, slot (code p) (code q) = (num (p.1, q.1, q.2 - p.2)).val := by
  decide +kernel

/-- a row as a digit function -/
def ext (f : Row) (c : ℕ) : ℕ := if h : c < 20 then code (f ⟨c, h⟩) else 0
theorem ext_eq (f : Row) (c : Fin 20) : ext f c = code (f c) := by simp [ext]
theorem ext_lt (f : Row) (c : ℕ) : ext f c < 10 := by
  unfold ext; split_ifs
  · exact code_lt _
  · norm_num

theorem Good.bij {f g : Row} (h : Good f g) :
    Function.Bijective fun c => num ((f c).1, (g c).1, (g c).2 - (f c).2) :=
  (Finite.injective_iff_bijective).1 (num_bij.1.comp h)

theorem Good.G {f g : Row} (h : Good f g) {a : ℕ → ℕ} (ha : ∀ c < 20, a c = ext f c) : G a (ext g) := by
  have key : ∀ c : Fin 20, slot (a c) (ext g c) = (num ((f c).1, (g c).1, (g c).2 - (f c).2)).val := by
    intro c; rw [ha c c.2, ext_eq, ext_eq, slot_code]
  refine ⟨fun j hj => ?_, fun c hc c' hc' e => ?_⟩
  · obtain ⟨c, hc⟩ := h.bij.2 ⟨j, hj⟩
    exact ⟨c, c.2, by rw [key]; exact congrArg Fin.val hc⟩
  · have := h.bij.1 (a₁ := ⟨c, hc⟩) (a₂ := ⟨c', hc'⟩) (Fin.ext (by
      rw [← key, ← key]; exact e))
    exact congrArg Fin.val this

/-- column index of a pair of compatible rows -/
def idx (g1 g2 : Row) (c : Fin 20) : Fin 20 := num ((g1 c).1, (g2 c).1, (g2 c).2 - (g1 c).2)

/-- Normal form: any two compatible rows can be renumbered to `row1`, `row2`. -/
theorem norm (g1 g2 g3 b : Row) (h12 : Good g1 g2) (h1 : Good g1 b) (h2 : Good g2 b) (h3 : Good g3 b) :
    ∃ g b' : Row, Good row1 b' ∧ Good row2 b' ∧ Good g b' ∧
      (Good g1 g3 → Good row1 g) ∧ (Good g2 g3 → Good row2 g) ∧
      ∀ c, g (idx g1 g2 c) = ((g3 c).1, (g3 c).2 - (g1 c).2) := by
  let E := Equiv.ofBijective _ h12.bij
  have hE : ∀ c, E c = idx g1 g2 c := fun _ => rfl
  have r1 : (fun c => ((g1 c).1, (g1 c).2 - (g1 c).2)) ∘ E.symm = row1 := by
    funext c
    obtain ⟨c, rfl⟩ := E.surjective c
    change ((g1 (E.symm (E c))).1, (g1 (E.symm (E c))).2 - (g1 (E.symm (E c))).2) = row1 (E c)
    rw [Equiv.symm_apply_apply, hE, idx, (row_num _).1, sub_self]
  have r2 : (fun c => ((g2 c).1, (g2 c).2 - (g1 c).2)) ∘ E.symm = row2 := by
    funext c
    obtain ⟨c, rfl⟩ := E.surjective c
    change ((g2 (E.symm (E c))).1, (g2 (E.symm (E c))).2 - (g1 (E.symm (E c))).2) = row2 (E c)
    rw [Equiv.symm_apply_apply, hE, idx, (row_num _).2]
  refine ⟨(fun c => ((g3 c).1, (g3 c).2 - (g1 c).2)) ∘ E.symm,
    (fun c => ((b c).1, (b c).2 - (g1 c).2)) ∘ E.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← r1]; exact (h1.shift fun c => (g1 c).2).comp E.symm.injective
  · rw [← r2]; exact (h2.shift fun c => (g1 c).2).comp E.symm.injective
  · exact (h3.shift fun c => (g1 c).2).comp E.symm.injective
  · intro h; rw [← r1]; exact (h.shift fun c => (g1 c).2).comp E.symm.injective
  · intro h; rw [← r2]; exact (h.shift fun c => (g1 c).2).comp E.symm.injective
  · intro c; rw [← hE]; simp

theorem R1_ext : ∀ c < 20, dig R1 c = ext row1 c := by decide +kernel
theorem R2_ext : ∀ c < 20, dig R2 c = ext row2 c := by decide +kernel

/-- `x` can be extended by one more row -/
def Extends (x : Row) : Prop := ∃ b : Row, Good row1 b ∧ Good row2 b ∧ Good x b

theorem foldNat_zero (n : ℕ) (F : ℕ → ℕ → ℕ) (h0 : ∀ k, F k 0 = 0) (k : ℕ) (hk : k < n)
    (h : ∀ s, F k s = 0) (s : ℕ) : (Nat.rec s F n : ℕ) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    change F n (Nat.rec s F n) = 0
    by_cases e : k = n
    · subst e; exact h _
    · rw [ih (by omega), h0]

theorem start4_bit (k c x : ℕ) (hc : c < 20) (hx : x < 10)
    (h : (bif Nat.beq c 0 then 1 else bif Nat.blt c k then 31 else bif Nat.beq c k then 32 else 1023 : ℕ).testBit x = true) :
    (start4 k).testBit (10*c+x) = true := by
  rw [start4, testBit_orN]
  refine ⟨c, hc, ?_⟩
  change ((_ : ℕ) <<< (10*c) : ℕ).testBit _ = true
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
  refine ⟨by simp, ?_⟩
  rw [Nat.add_sub_cancel_left]; exact h

theorem code_zero : ∀ p : Cell, p = (false, 0) → code p = 0 := by decide +kernel
theorem code_side0 : ∀ p : Cell, p.1 = false → code p < 5 := by decide +kernel
theorem code_five : ∀ p : Cell, p = (true, 0) → code p = 5 := by decide +kernel
theorem code_side1 : ∀ p : Cell, p.1 = true → 5 ≤ code p := by decide +kernel

theorem enter_zero (J nb it : ℕ) (leaf : ℕ → ℕ → ℕ) (f A : ℕ) : enter J nb it leaf f A 0 = 0 := rfl

theorem check4_pos {r s : ℕ} (hc : check4 r s = true) :
    0 < (Nat.rec s (fun k s => enter 80 (nbOf [R1,R2,r] (itOf [R1,R2,r])) (itOf [R1,R2,r]) (fun _ _ => 0) 200
      (start4 (k+1)) s) 19 : ℕ) := by
  unfold check4 at hc
  simp only [force_eq] at hc
  exact Nat.blt_eq.mp hc

attribute [local irreducible] itOf nbOf start4 enter in
theorem check4_sound (r s : ℕ) (x : Row) (hx : ∀ c < 20, dig r c = ext x c) (hc : check4 r s = true) :
    ¬ Extends x := by
  rintro ⟨b, h1, h2, h3⟩
  -- normalise the fourth row
  let f := (b 0).1
  obtain ⟨c1, hc1⟩ : ∃ c, ¬ (b c).1 = f := by
    obtain ⟨c, hc⟩ := h1.bij.2 (num (false, !f, 0))
    have := num_bij.1 hc
    simp only [Prod.mk.injEq] at this
    exact ⟨c, by rw [this.2.1]; simp⟩
  let P : ℕ → Prop := fun n => ∃ h : n < 20, ¬ (b ⟨n, h⟩).1 = f
  have hP : ∃ n, P n := ⟨c1, c1.2, hc1⟩
  classical
  let k := Nat.find hP
  obtain ⟨hk20, hk⟩ : P k := Nat.find_spec hP
  have hmin : ∀ n (h : n < 20), n < k → (b ⟨n, h⟩).1 = f := by
    intro n h hn
    by_contra hne
    exact Nat.find_min hP hn ⟨h, hne⟩
  have hk0 : k ≠ 0 := by
    intro e
    have : (b ⟨k, hk20⟩) = b 0 := congrArg b (Fin.ext e)
    rw [this] at hk; exact hk rfl
  let t : Bool → ZMod 5 := fun s => if s = f then - (b 0).2 else - (b ⟨k, hk20⟩).2
  let u : Row := fun c => act 1 f t (b c)
  have hone : (1 : ZMod 5) ≠ 0 := by decide
  have transfer : ∀ a : Row, Good a b → Good a u := by
    intro a h
    have := h.act hone false f (fun _ => 0) t
    have e : (fun c => act 1 false (fun _ => 0) (a c)) = a := by funext c; simp [act]
    rw [e] at this; exact this
  have u0 : u 0 = (false, 0) := by simp [u, act, t, f]
  have uk : u ⟨k, hk20⟩ = (true, 0) := by
    have : (b ⟨k, hk20⟩).1 = !f := by
      revert hk; cases (b ⟨k, hk20⟩).1 <;> cases f <;> simp
    simp [u, act, t, this]
  have ult : ∀ n (h : n < 20), n < k → (u ⟨n, h⟩).1 = false := by
    intro n h hn; simp [u, act, hmin n h hn]
  have hrows : ∀ q ∈ [R1, R2, r], G (dig q) (ext u) := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (transfer _ h1).G R1_ext
    · exact (transfer _ h2).G R2_ext
    · exact (transfer _ h3).G hx
  have hlt : ∀ q ∈ [R1, R2, r], ∀ c < 20, dig q c < 10 := by
    clear hc
    intro q hq c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [R1_ext c hc]; exact ext_lt _ _
    · rw [R2_ext c hc]; exact ext_lt _ _
    · rw [hx c hc]; exact ext_lt _ _
  refine (check4_pos hc).ne' (foldNat_zero 19 (fun k s => enter 80 (nbOf [R1,R2,r] (itOf [R1,R2,r])) (itOf [R1,R2,r])
    (fun _ _ => 0) 200 (start4 (k+1)) s) (fun k => enter_zero _ _ _ _ _ _) (k-1) (by omega) ?_ s)
  · intro s
    refine enter_sound' (rs := [R1, R2, r]) (fun c _ => ext_lt u c) hrows hlt (fun _ _ _ => rfl) _ _ _ ?_
    rintro o ⟨c, hc, rfl⟩
    rw [Nat.sub_add_cancel (by omega)]
    refine start4_bit _ _ _ hc (ext_lt _ _) ?_
    have hcc : ext u c = code (u ⟨c, hc⟩) := by simp [ext, hc]
    rw [hcc]
    by_cases e0 : c = 0
    · subst e0
      have u0' : u ⟨0, hc⟩ = (false, 0) := u0
      rw [code_zero _ u0', show Nat.beq 0 0 = true from rfl, cond_true]; rfl
    · have b0 : Nat.beq c 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact e0
      rw [b0, cond_false]
      by_cases e1 : c < k
      · have b1 : Nat.blt c k = true := by rw [Nat.blt_eq]; exact e1
        rw [b1, cond_true]
        have := code_side0 _ (ult c hc e1)
        generalize code (u ⟨c, hc⟩) = y at *
        interval_cases y <;> rfl
      · have b1 : Nat.blt c k = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact e1
        rw [b1, cond_false]
        by_cases e2 : c = k
        · have b2 : Nat.beq c k = true := by rw [Nat.beq_eq]; exact e2
          rw [b2, cond_true]
          have : u ⟨c, hc⟩ = (true, 0) := by rw [← uk]; congr 1; exact Fin.ext e2
          rw [code_five _ this]; rfl
        · have b2 : Nat.beq c k = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact e2
          rw [b2, cond_false]
          have := code_lt (u ⟨c, hc⟩)
          generalize code (u ⟨c, hc⟩) = y at *
          interval_cases y <;> rfl
end FourRow
