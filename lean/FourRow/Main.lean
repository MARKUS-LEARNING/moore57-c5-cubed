import FourRow.Normal
import FourRow.Top
/-! # The four-row lemma -/
namespace FourRow

/-- **Four-row lemma.** On 20 columns there are no four rows of entries (side, residue mod 5) such
that for any two rows and any choice of sides, the differences on the columns with these sides are
all different. -/
theorem four_row (f : Fin 4 → Fin 20 → Bool × ZMod 5) :
    ¬ ∀ i j, i < j →
      Function.Injective fun c => ((f i c).1, (f j c).1, (f j c).2 - (f i c).2) := by
  intro h
  have g : ∀ i j, i < j → Good (f i) (f j) := h
  have h01 := g 0 1 (by decide)
  have h02 := g 0 2 (by decide)
  have h03 := g 0 3 (by decide)
  have h12 := g 1 2 (by decide)
  have h13 := g 1 3 (by decide)
  have h23 := g 2 3 (by decide)
  have fin : ∀ c : Row, Good (f 0) c → Good (f 1) c → Good c (f 3) →
      ¬ 2 ≤ cnt (f 0) (f 1) c false false false := by
    intro c hc0 hc1 hc3 h2
    obtain ⟨x, k1, k2, k3, k4⟩ := reduce (f 0) (f 1) c (f 3) h01 hc0 hc1 h03 h13 hc3 h2
    exact top_sound x k1 k2 k3 top_ok masks_ok k4
  have hone : (1 : ZMod 5) ≠ 0 := by decide
  have id' : ∀ a : Row, (fun i => act 1 false (fun _ => 0) (a i)) = a := by
    intro a; funext c; simp [act]
  -- flip the third row if necessary
  have a0 := h02.act hone false true (fun _ => 0) (fun _ => 0)
  have a1 := h12.act hone false true (fun _ => 0) (fun _ => 0)
  have a3 := h23.act hone true false (fun _ => 0) (fun _ => 0)
  rw [id'] at a0 a1 a3
  have e : cnt (f 0) (f 1) (fun i => act 1 true (fun _ => 0) (f 2 i)) false false false
      = cnt (f 0) (f 1) (f 2) false false true := by
    unfold cnt; congr 1; ext i
    have hx : ∀ s : Bool, (xor s true = false) ↔ s = true := by decide
    simp only [Finset.mem_filter, act, hx]
  have n1 := fin _ h02 h12 h23
  have n2 := fin _ a0 a1 a3
  rw [e] at n2
  have n3 := cnt_h (f 0) (f 1) (f 2) false false
  rw [h01.card] at n3
  omega

end FourRow
