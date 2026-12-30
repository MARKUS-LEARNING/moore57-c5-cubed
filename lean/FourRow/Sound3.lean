import FourRow.Sound2
import FourRow.Reps
/-! # Soundness of the third-row leaves and of the whole search -/
set_option linter.all false
set_option linter.deprecated false
namespace FourRow

theorem phi_code (m f t0 t1 : ℕ) (p : Cell) : phi m f t0 t1 (code p) =
    code (act (m : ZMod 5) (decide (f % 2 = 1)) (fun s => if s then (t1 : ZMod 5) else (t0 : ZMod 5)) p) := by
  have hv : ∀ a : ℕ, ((a : ZMod 5)).val = a % 5 := fun a => ZMod.val_natCast 5 a
  obtain ⟨s, v⟩ := p
  have h5 := ZMod.val_lt v
  have e1 : ∀ t : ℕ, ((m : ZMod 5) * v + (t : ZMod 5)).val = (m * v.val + t) % 5 := by
    intro t
    rw [← hv]; push_cast; rw [ZMod.natCast_zmod_val]
  rcases Nat.mod_two_eq_zero_or_one f with hf | hf <;> cases s
  · simp only [phi, code, act, hf, Bool.toNat_false, Bool.false_xor]
    rw [show (5*0+v.val)/5 = 0 by omega, show (5*0+v.val)%5 = v.val by omega]
    simp only [Bool.false_eq_true, if_false, e1]
    simp [hf]
  · simp only [phi, code, act, hf, Bool.toNat_true, Bool.true_xor]
    rw [show (5*1+v.val)/5 = 1 by omega, show (5*1+v.val)%5 = v.val by omega]
    simp only [if_true, e1]
    have : (1 + f) % 2 = 1 := by omega
    simp [this]
  · simp only [phi, code, act, hf, Bool.toNat_false, Bool.false_xor]
    rw [show (5*0+v.val)/5 = 0 by omega, show (5*0+v.val)%5 = v.val by omega]
    simp only [Bool.false_eq_true, if_false, e1]
    simp [hf]
  · simp only [phi, code, act, hf, Bool.toNat_true, Bool.true_xor]
    rw [show (5*1+v.val)/5 = 1 by omega, show (5*1+v.val)%5 = v.val by omega]
    simp only [if_true, e1]
    have : (1 + f) % 2 = 0 := by omega
    simp [this]

theorem slot_mod (p q : Cell) : slot (code p) (code q) % 10 = code (q.1, q.2 - p.2) := by
  rw [slot_code]; simp only [num, code]
  have := ZMod.val_lt (q.2 - p.2); have := Bool.toNat_le p.1; have := Bool.toNat_le q.1; omega

/-- one application of a symmetry -/
theorem move_case (r m f1 f2 f3 a0 a1 b0 b1 c0 c1 : ℕ) (hm : 0 < m % 5) (g1 g2 g3 b : Row)
    (h12 : Good g1 g2) (h1 : Good g1 b) (h2 : Good g2 b) (h3 : Good g3 b)
    (h : ∀ c : Fin 20, dig r (slot (phi m f1 a0 a1 (code (g1 c))) (phi m f2 b0 b1 (code (g2 c)))) =
      slot (phi m f1 a0 a1 (code (g1 c))) (phi m f3 c0 c1 (code (g3 c))) % 10) :
    ∃ x : Row, (∀ c < 20, dig r c = ext x c) ∧ Extends x := by
  have hm' : (m : ZMod 5) ≠ 0 := by
    intro e
    rw [ZMod.natCast_eq_zero_iff] at e
    omega
  simp only [phi_code] at h
  obtain ⟨g, b', k1, k2, k3, -, -, k4⟩ := norm _ _ _ _ (h12.act hm' (decide (f1 % 2 = 1)) (decide (f2 % 2 = 1))
      (fun s => if s then (a1 : ZMod 5) else (a0 : ZMod 5)) (fun s => if s then (b1 : ZMod 5) else (b0 : ZMod 5)))
    (h1.act hm' _ false _ (fun _ => 0)) (h2.act hm' _ false _ (fun _ => 0))
    (h3.act hm' (decide (f3 % 2 = 1)) false (fun s => if s then (c1 : ZMod 5) else (c0 : ZMod 5)) (fun _ => 0))
  refine ⟨g, ?_, b', k1, k2, k3⟩
  intro c hc
  obtain ⟨d, hd⟩ := (h12.act hm' (decide (f1 % 2 = 1)) (decide (f2 % 2 = 1))
      (fun s => if s then (a1 : ZMod 5) else (a0 : ZMod 5)) (fun s => if s then (b1 : ZMod 5) else (b0 : ZMod 5))).bij.2 ⟨c, hc⟩
  have hd' := k4 d
  have e := h d
  rw [slot_mod, slot_code] at e
  have hcd := congrArg Fin.val hd
  simp only at hcd
  rw [hcd] at e
  rw [e, show ext g c = code (g ⟨c, hc⟩) from ext_eq g ⟨c, hc⟩, ← hd]
  exact congrArg code hd'.symm

theorem row12 : Good row1 row2 := by
  unfold Good; decide +kernel

theorem rep_no (i : ℕ) (hi : i < 62) (x : Row) (hx : ∀ c < 20, dig (rep REPS i) c = ext x c) : ¬ Extends x := by
  obtain ⟨s, hs⟩ := reps_ok i hi
  exact check4_sound _ s x hx hs

theorem mask_val {A c y : ℕ} (hy : y < 10) (hA : A.testBit (10*c+y) = true)
    (h : (A >>> (10*c)) % 1024 = 2 ^ ((A >>> (10*c)) % 1024).log2) : ((A >>> (10*c)) % 1024).log2 = y := by
  have : ((A >>> (10*c)) % 1024).testBit y = true := by
    rw [show 1024 = 2^10 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hA]
    simp [hy]
  rw [h, Nat.testBit_two_pow] at this
  simpa using this

theorem cond_pos {b : Bool} {x : ℕ} (h : 0 < (bif b then x else 0)) : b = true ∧ 0 < x := by
  cases b
  · simp at h
  · exact ⟨rfl, h⟩

theorem leaf3_sound (x : Row) (g1 : Good row1 x) (g2 : Good row2 x) (hE : Extends x) (A s : ℕ)
    (hA : ∀ o, Sol (ext x) o → A.testBit o = true) : leaf3 REPS A s = 0 := by
  by_contra hne
  have hpos : 0 < leaf3 REPS A s := Nat.pos_of_ne_zero hne
  unfold leaf3 at hpos
  simp only [force_eq] at hpos
  obtain ⟨h1, -⟩ := cond_pos hpos
  rw [Bool.and_eq_true, Nat.blt_eq] at h1
  obtain ⟨hi, hmv⟩ := h1
  generalize d7 s 0 = i at *
  generalize d7 s 3 = m at *
  generalize d7 s 4 = f at *
  generalize hf1 : f % 2 = f1 at *
  generalize hf2 : f / 2 % 2 = f2 at *
  generalize hf3 : f / 4 = f3 at *
  generalize d7 s 5 = a0 at *
  generalize d7 s 6 = a1 at *
  generalize d7 s 7 = b0 at *
  generalize d7 s 8 = b1 at *
  generalize d7 s 9 = c0 at *
  generalize d7 s 10 = c1 at *
  generalize hr : rep REPS i = r at *
  unfold move at hmv
  rw [Bool.and_eq_true, Nat.blt_eq, andN_iff] at hmv
  obtain ⟨hm, hall⟩ := hmv
  obtain ⟨b, e1, e2, e3⟩ := hE
  suffices ∃ x : Row, (∀ c < 20, dig r c = ext x c) ∧ Extends x by
    obtain ⟨x', hx', hE'⟩ := this
    exact rep_no i hi x' (by rw [hr]; exact hx') hE'
  have key : ∀ c : Fin 20, ((A >>> (10*c.val)) % 1024).log2 = code (x c) := by
    intro c
    have := hall c c.2
    rw [Nat.blt_eq] at this
    simp only [force_eq] at this
    obtain ⟨hw, -⟩ := cond_pos this
    refine mask_val (code_lt _) (hA _ ⟨c, c.2, by rw [ext_eq]⟩) (Nat.beq_eq.mp hw)
  have key2 : ∀ c : Fin 20, 0 < (match (motive := ℕ → ℕ) d7 s 2 with
        | 0 => (bif (Nat.beq (dig r (slot (phi m f1 a0 a1 (code (row1 c))) (phi m f2 b0 b1 (code (row2 c)))))
            (slot (phi m f1 a0 a1 (code (row1 c))) (phi m f3 c0 c1 (code (x c))) % 10)) then 1 else 0)
        | 1 => (bif (Nat.beq (dig r (slot (phi m f1 a0 a1 (code (row1 c))) (phi m f2 b0 b1 (code (x c)))))
            (slot (phi m f1 a0 a1 (code (row1 c))) (phi m f3 c0 c1 (code (row2 c))) % 10)) then 1 else 0)
        | 2 => (bif (Nat.beq (dig r (slot (phi m f1 a0 a1 (code (row2 c))) (phi m f2 b0 b1 (code (row1 c)))))
            (slot (phi m f1 a0 a1 (code (row2 c))) (phi m f3 c0 c1 (code (x c))) % 10)) then 1 else 0)
        | 3 => (bif (Nat.beq (dig r (slot (phi m f1 a0 a1 (code (row2 c))) (phi m f2 b0 b1 (code (x c)))))
            (slot (phi m f1 a0 a1 (code (row2 c))) (phi m f3 c0 c1 (code (row1 c))) % 10)) then 1 else 0)
        | 4 => (bif (Nat.beq (dig r (slot (phi m f1 a0 a1 (code (x c))) (phi m f2 b0 b1 (code (row1 c)))))
            (slot (phi m f1 a0 a1 (code (x c))) (phi m f3 c0 c1 (code (row2 c))) % 10)) then 1 else 0)
        | _ => (bif (Nat.beq (dig r (slot (phi m f1 a0 a1 (code (x c))) (phi m f2 b0 b1 (code (row2 c)))))
            (slot (phi m f1 a0 a1 (code (x c))) (phi m f3 c0 c1 (code (row1 c))) % 10)) then 1 else 0)) := by
    intro c
    have := hall c c.2
    rw [Nat.blt_eq] at this
    simp only [force_eq] at this
    obtain ⟨-, hw⟩ := cond_pos this
    have k := key c
    change ((A.shiftRight (10*c.val)).mod 1024).log2 = _ at k
    rw [k, R1_ext c c.2, R2_ext c c.2, ext_eq, ext_eq] at hw
    exact hw
  have fin : ∀ {p q : ℕ}, 0 < (bif Nat.beq p q then 1 else 0 : ℕ) → p = q := by
    intro p q h; exact Nat.beq_eq.mp (cond_pos h).1
  split at key2
  · exact move_case r m f1 f2 f3 a0 a1 b0 b1 c0 c1 hm row1 row2 x b row12 e1 e2 e3 fun c => fin (key2 c)
  · exact move_case r m f1 f2 f3 a0 a1 b0 b1 c0 c1 hm row1 x row2 b g1 e1 e3 e2 fun c => fin (key2 c)
  · exact move_case r m f1 f2 f3 a0 a1 b0 b1 c0 c1 hm row2 row1 x b row12.symm e2 e1 e3 fun c => fin (key2 c)
  · exact move_case r m f1 f2 f3 a0 a1 b0 b1 c0 c1 hm row2 x row1 b g2 e2 e3 e1 fun c => fin (key2 c)
  · exact move_case r m f1 f2 f3 a0 a1 b0 b1 c0 c1 hm x row1 row2 b g1.symm e3 e1 e2 fun c => fin (key2 c)
  · exact move_case r m f1 f2 f3 a0 a1 b0 b1 c0 c1 hm x row2 row1 b g2.symm e3 e2 e1 fun c => fin (key2 c)

section
variable (x : Row) (g1 : Good row1 x) (g2 : Good row2 x) (hE : Extends x)
include g1 g2 hE

theorem hrows12 : ∀ q ∈ [R1, R2], G (dig q) (ext x) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact g1.G R1_ext
  · exact g2.G R2_ext

omit g1 g2 hE in
theorem hlt12 : ∀ q ∈ [R1, R2], ∀ c < 20, dig q c < 10 := by
  intro q hq c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [R1_ext c hc]; exact ext_lt _ _
  · rw [R2_ext c hc]; exact ext_lt _ _

omit g1 g2 hE in
theorem chunks_pos {A s : ℕ} (h : chunks REPS [(A, s)] = true) :
    enter 60 (nbOf [R1,R2] (itOf [R1,R2])) (itOf [R1,R2]) (leaf3 REPS) 200 A s ≠ 0 := by
  unfold chunks at h
  simp only [force_eq] at h
  intro e
  rw [Nat.blt_eq] at h
  simp only [List.foldr] at h
  rw [e] at h
  exact absurd h (by decide)

attribute [local irreducible] itOf nbOf enter leaf3 in
theorem chunk_sound {A s : ℕ} (h : chunks REPS [(A, s)] = true) :
    ¬ ∀ o, Sol (ext x) o → A.testBit o = true := by
  intro hA
  exact chunks_pos h (enter_sound' (rs := [R1, R2]) (fun c _ => ext_lt x c) (hrows12 x g1 g2 hE)
    hlt12 (fun A s hA => leaf3_sound x g1 g2 hE A s hA) 200 A s hA)

theorem top_sound {masks : List ℕ} {s : ℕ} (ht : top masks s = true)
    (hm : ∀ A ∈ masks, ∃ s, chunks REPS [(A, s)] = true) :
    ¬ ∀ o, Sol (ext x) o → start3.testBit o = true := by
  intro hA
  unfold top at ht
  simp only [force_eq] at ht
  rw [Nat.blt_eq] at ht
  refine ht.ne' (enter_sound' (rs := [R1, R2]) (fun c _ => ext_lt x c) (hrows12 x g1 g2 hE) hlt12 ?_ 200 _ s hA)
  intro A s hA
  cases hc : masks.contains A with
  | false => rfl
  | true =>
    obtain ⟨s', hs'⟩ := hm A (by simpa using hc)
    exact absurd hA (chunk_sound x g1 g2 hE hs')
end
end FourRow
