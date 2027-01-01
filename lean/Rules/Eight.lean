import Rules.Main

/-! A restriction on components in a union of eight branches. -/
namespace Moore57.Rules
open Moore57.Ab Finset Matrix
variable {W : Type*} [Fintype W] [DecidableEq W] {adj : W → W → Prop} [DecidableRel adj]

private theorem branch_card (h : IsMoore adj 57) {r : W} {N : Finset W}
    (hN : ∀ b ∈ N, adj r b) (b : W) (hb : b ∈ N) :
    ((S adj r N).filter (adj b)).card = 56 := by
  have e : (S adj r N).filter (adj b) = (univ.filter (adj b)).erase r := by
    ext u
    simp only [S, mem_filter, mem_univ, true_and, mem_erase]
    exact ⟨fun k => ⟨k.1.1, k.2⟩, fun k => ⟨⟨k.1, b, hb, k.2⟩, k.2⟩⟩
  rw [e, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, h.symm _ _ (hN b hb)⟩), h.deg]

private theorem eight_size (h : IsMoore adj 57) {r : W} {N : Finset W}
    (hN : ∀ b ∈ N, adj r b) (h8 : N.card = 8) : (S adj r N).card = 448 := by
  let U := S adj r N
  have one (u : W) (hu : u ∈ U) : (N.filter fun b => adj b u).card = 1 := by
    have x := inner_degree h hN hu
    rw [nbrs_in_branches h hN (behind h hN hu).2] at x
    have := card_filter_add_card_filter_not (s := N) (fun b => adj b u)
    omega
  have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := N) (t := U) adj
  change ∑ b ∈ N, (U.filter (adj b)).card = ∑ u ∈ U, (N.filter fun b => adj b u).card at e
  rw [sum_congr rfl (branch_card h hN), sum_congr rfl one, sum_const, sum_const, h8] at e
  simpa [U, eq_comm] using e

private theorem proportion (h : IsMoore adj 57) {r : W} {N : Finset W}
    (hN : ∀ b ∈ N, adj r b) (h8 : N.card = 8)
    {P : Finset W} (sub : P ⊆ S adj r N)
    (cut : ∀ u ∈ P, ∀ v ∈ S adj r N \ P, ¬ adj u v)
    (w : W) (out : w ∉ S adj r N) :
    448 * (P.filter (adj w)).card = P.card * ((S adj r N).filter (adj w)).card := by
  let U := S adj r N
  let x : W → ℝ := ((U \ P).card : ℝ) • ind P + (-(P.card : ℝ)) • ind (U \ P)
  have hd : ∀ u ∈ U, (U.filter (adj u)).card = 7 := fun u hu => by
    have := inner_degree h hN hu
    change ((S adj r N).filter (adj u)).card = 7
    omega
  obtain ⟨s0, loc⟩ := piece_weight h sub 7 hd cut x rfl
  have a := shift h x (-7)
  rw [s0, q_of_local x _ loc] at a
  push_cast at a
  have z : ∑ i, ((Adj ℝ adj *ᵥ x) i + -7 * x i)^2 = 0 := by rw [a]; ring
  have t := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp z w (mem_univ w)
  have xw : x w = 0 := by simp [x, U, ind, out, show w ∉ P from fun e => out (sub e)]
  rw [xw, mul_zero, add_zero, sq_eq_zero_iff] at t
  unfold x at t
  rw [two_value] at t
  have size : (U \ P).card + P.card = 448 := by rw [card_sdiff_add_card_eq_card sub, eight_size h hN h8]
  have split := split_card (adj := adj) sub w
  change (P.filter (adj w)).card + ((U \ P).filter (adj w)).card = (U.filter (adj w)).card at split
  have a1 : (((U \ P).card : ℝ) + P.card) = 448 := by exact_mod_cast size
  have a2 : ((P.filter (adj w)).card : ℝ) + ((U \ P).filter (adj w)).card = (U.filter (adj w)).card := by exact_mod_cast split
  suffices (448 : ℝ) * (P.filter (adj w)).card = P.card * ((U.filter (adj w)).card : ℝ) by
    exact_mod_cast this
  rw [← a1, ← a2]
  linarith

-- On differences within fibres, (A + 15 I) squares to zero modulo 29.
-- Multiplying by 7 I - K isolates these differences without choosing a basis.
omit [Fintype W] in
private theorem obstruction {U : Type*} [Fintype U] [DecidableEq U]
    (sz : Fintype.card U = 56) (c : U → W)
    (fib : ∀ j, (univ.filter fun i => c i = c j).card = 7)
    (A : Matrix U U (ZMod 29))
    (zero : ∀ i j, c i = c j → A i j = 0)
    (reg : A * J (ZMod 29) U = J (ZMod 29) U * A)
    (sq : A * A + A = (7 : ZMod 29) • (1 : Matrix U U (ZMod 29)) +
      (J (ZMod 29) U - of fun i j => if c i = c j then 1 else 0)) : False := by
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  let K : Matrix U U (ZMod 29) := of fun i j => if c i = c j then 1 else 0
  let R := J (ZMod 29) U - K
  let T := A + (15 : ZMod 29) • (1 : Matrix U U (ZMod 29))
  let L := (7 : ZMod 29) • (1 : Matrix U U (ZMod 29)) - K
  have tt : T * T = R := by
    unfold T
    rw [add_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      one_mul, one_mul, mul_one, smul_smul, ← add_assoc, add_assoc (A * A),
      ← add_smul, show (15 : ZMod 29) + 15 = 1 by decide, one_smul, sq]
    change (7 : ZMod 29) • (1 : Matrix U U (ZMod 29)) + R + _ = R
    rw [add_comm _ R, add_assoc, ← add_smul, show (7 : ZMod 29) + 15 * 15 = 0 by decide,
      zero_smul, add_zero]
  have tj : T * J (ZMod 29) U = J (ZMod 29) U * T := by
    simp only [T, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, reg]
  have tk : T * K = K * T := by
    have e : K = J (ZMod 29) U - T * T := by rw [tt]; exact (sub_sub_cancel _ _).symm
    rw [e, mul_sub, sub_mul, tj, mul_assoc]
  have rl : R * L = 0 := by
    unfold L
    rw [mul_sub, Matrix.mul_smul, mul_one, sub_eq_zero]
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    have e (k : U) : R i k * K k j = if c k = c j then R i j else 0 := by
      by_cases a : c k = c j <;> simp [R, K, J, a]
    simp only [e, ← sum_filter, sum_const, nsmul_eq_mul, fib, Nat.cast_ofNat]
  have nil : IsNilpotent (T * L) := by
    refine ⟨2, ?_⟩
    have lt' : L * T = T * L := by
      simp only [L, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, tk]
    rw [pow_two, ← mul_assoc, mul_assoc T L T, lt', ← mul_assoc, tt, rl, zero_mul]
  have tr := (Matrix.isNilpotent_trace_of_isNilpotent nil).eq_zero
  have d (i : U) : (T * L) i i = (7 : ZMod 29) * 15 - 15 := by
    have ak : (A * K) i i = 0 := by
      rw [Matrix.mul_apply]
      apply sum_eq_zero
      intro j _
      by_cases a : c j = c i
      · rw [zero i j a.symm, zero_mul]
      · simp [K, a]
    simp only [L, mul_sub, Matrix.mul_smul, mul_one, Matrix.sub_apply, Matrix.smul_apply,
      T, add_mul, Matrix.smul_mul, one_mul, Matrix.add_apply, ak, zero i i rfl]
    simp [K]
  simp only [Matrix.trace, diag_apply, d, sum_const, card_univ, sz, nsmul_eq_mul] at tr
  exact absurd tr (by decide)


private theorem no_small_piece (h : IsMoore adj 57) {r : W} {N : Finset W}
    (hN : ∀ b ∈ N, adj r b) (h8 : N.card = 8)
    {P : Finset W} (sub : P ⊆ S adj r N)
    (cut : ∀ u ∈ P, ∀ v ∈ S adj r N \ P, ¬ adj u v)
    (sz : P.card = 56) : False := by
  have count (p : W → Prop) [DecidablePred p] :
      (univ.filter fun i : ↥P => p i.val).card = (P.filter p).card := by
    refine card_bij (fun i _ => i.val) (fun i hi => mem_filter.mpr ⟨i.prop, (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ e => Subtype.ext e) ?_
    intro v hv
    exact ⟨⟨v, (mem_filter.mp hv).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩, rfl⟩
  have parent (i : ↥P) : ∃ b ∈ N, adj b i.val := (mem_filter.mp (sub i.prop)).2.2
  choose c hc ca using parent
  have outside (b : W) (hb : b ∈ N) : b ∉ S adj r N :=
    fun e => (behind h hN e).2 (hN b hb)
  have unique (i : ↥P) (w : W) (hw : adj r w) (a : adj w i.val) : w = c i :=
    no4 h (behind h hN (sub i.prop)).1.symm hw (h.symm _ _ a)
      (hN _ (hc i)) (h.symm _ _ (ca i))
  have fib (j : ↥P) : (univ.filter fun i => c i = c j).card = 7 := by
    have e : (univ.filter fun i => c i = c j) = univ.filter fun i : ↥P => adj (c j) i.val := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun a => a ▸ ca i, fun a => (unique i _ (hN _ (hc j)) a).symm⟩
    rw [e, count]
    have b := proportion h hN h8 sub cut _ (outside _ (hc j))
    rw [sz, branch_card h hN _ (hc j)] at b
    omega
  have deg (i : ↥P) : (univ.filter fun j : ↥P => adj i.val j.val).card = 7 := by
    rw [count]
    have e : (P.filter (adj i.val)) = (S adj r N).filter (adj i.val) := by
      ext v
      simp only [mem_filter]
      exact ⟨fun a => ⟨sub a.1, a.2⟩, fun a =>
        ⟨Classical.byContradiction fun n => cut _ i.prop _ (mem_sdiff.mpr ⟨a.1, n⟩) a.2, a.2⟩⟩
    rw [e]
    have := inner_degree h hN (sub i.prop)
    omega
  have common (i j : ↥P) (ne : c i ≠ c j) (w : W) (a : adj i.val w) (b : adj j.val w) :
      w ∈ P := by
    by_contra n
    have out : w ∉ S adj r N := fun e => cut _ i.prop _ (mem_sdiff.mpr ⟨e, n⟩) a
    have nr : ¬ adj r w := fun e =>
      ne ((unique i _ e (h.symm _ _ a)).symm.trans (unique j _ e (h.symm _ _ b)))
    have x := proportion h hN h8 sub cut w out
    rw [sz, nbrs_in_branches h hN nr] at x
    have le := card_filter_le N (fun b => ¬ adj b w)
    have two : 1 < (P.filter (adj w)).card := one_lt_card.mpr
      ⟨i.val, mem_filter.mpr ⟨i.prop, h.symm _ _ a⟩, j.val, mem_filter.mpr ⟨j.prop, h.symm _ _ b⟩,
        fun e => ne (congrArg c (Subtype.ext e))⟩
    omega
  let A := Adj (ZMod 29) (fun i j : ↥P => adj i.val j.val)
  have same (i j : ↥P) (e : c i = c j) : ¬ adj i.val j.val :=
    h.tri _ _ _ (ca i) (e.symm ▸ ca j)
  refine obstruction (by simpa using sz) c fib A (fun i j e => by simp [A, Adj, same i j e]) ?_ ?_
  · ext i j
    have sym (k : ↥P) : A k j = A j k := by
      have e : adj k.val j.val ↔ adj j.val k.val := ⟨h.symm _ _, h.symm _ _⟩
      simp [A, Adj, e]
    simp only [Matrix.mul_apply, J, of_apply, mul_one, one_mul]
    rw [sum_congr rfl (fun k _ => sym k)]
    change (∑ k, A i k) = ∑ k, A j k
    have row (u : ↥P) : (∑ k, A u k) = (7 : ZMod 29) := by
      simp only [A, Adj, of_apply, sum_boole, deg, Nat.cast_ofNat]
    rw [row, row]
  ext i j
  have e : (A * A) i j =
      ((univ.filter fun k : ↥P => adj i.val k.val ∧ adj j.val k.val).card : ZMod 29) := by
    simp only [Matrix.mul_apply, A, Adj, of_apply, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun k _ => ?_
    have s : adj k.val j.val ↔ adj j.val k.val := ⟨h.symm _ _, h.symm _ _⟩
    by_cases a : adj i.val k.val <;> by_cases b : adj j.val k.val <;> simp [s, a, b]
  rw [Matrix.add_apply, e]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    A, Adj, J, of_apply, smul_eq_mul]
  by_cases ij : i = j
  · subst j
    simp only [and_self, deg]
    simp [h.irr]
  have dist : i.val ≠ j.val := fun e => ij (Subtype.ext e)
  by_cases eq : c i = c j
  · have empty : (univ.filter fun k : ↥P => adj i.val k.val ∧ adj j.val k.val) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨a,b⟩ := (mem_filter.mp hk).2
      have d := no4 h dist a b (h.symm _ _ (ca i)) (h.symm _ _ (show adj (c i) j.val by rw [eq]; exact ca j))
      exact outside _ (hc i) (d ▸ sub k.prop)
    rw [empty]
    simp [ij, eq, same i j eq]
  by_cases a : adj i.val j.val
  · have empty : (univ.filter fun k : ↥P => adj i.val k.val ∧ adj j.val k.val) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨b,d⟩ := (mem_filter.mp hk).2
      exact h.tri _ _ _ a b d
    rw [empty]
    simp [ij, eq, a]
  obtain ⟨w, ⟨b,d⟩, un⟩ := h.uniq _ _ dist a
  have one : (univ.filter fun k : ↥P => adj i.val k.val ∧ adj j.val k.val) =
      {⟨w, common i j eq w b d⟩} := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun x => Subtype.ext (un _ x.1 x.2), fun x => x.symm ▸ And.intro b d⟩
  rw [one]
  simp [ij, eq, a]


end Moore57.Rules

namespace Moore57
open Finset Rules

/-- In eight branches, a nonempty union of components has size 56t with t ≥ 2.
It occupies 7t points in each selected branch. Each point in a remaining branch
has exactly t neighbours in the union. -/
theorem eight_branches {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 3250) (hreg : G.IsRegularOfDegree 57)
    (hdiam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ c, G.Adj u c ∧ G.Adj v c)
    (r : V) (N : Finset V) (hN : ∀ b ∈ N, G.Adj r b) (h8 : N.card = 8)
    (P : Finset V) (hne : P.Nonempty) :
    let U := univ.filter fun u => u ≠ r ∧ ∃ b ∈ N, G.Adj b u
    P ⊆ U → (∀ u ∈ P, ∀ v ∈ U \ P, ¬ G.Adj u v) →
    ∃ t : ℕ, 2 ≤ t ∧ t ≤ 8 ∧ P.card = 56 * t ∧
      (∀ b ∈ N, (P.filter (G.Adj b)).card = 7 * t) ∧
      (∀ w ∉ U, w ≠ r → ¬ G.Adj r w → (P.filter (G.Adj w)).card = t) := by
  intro U sub cut
  have h := Rules.isMoore G hcard hreg hdiam
  obtain ⟨u, hu, cnt⟩ := outer_point h hN (by omega)
  let t := (P.filter (G.Adj u)).card
  have e := proportion h hN h8 sub cut u hu
  rw [cnt, h8] at e
  have size : P.card = 56 * t := by unfold t; omega
  have pos := card_pos.mpr hne
  have small : P.card ≠ 56 := no_small_piece h hN h8 sub cut
  have bound : P.card ≤ 448 := (card_le_card sub).trans (eight_size h hN h8).le
  refine ⟨t, by omega, by omega, size, ?_, ?_⟩
  · intro b hb
    have out : b ∉ S G.Adj r N := fun a => (behind h hN a).2 (hN b hb)
    have x := proportion h hN h8 sub cut b out
    rw [branch_card h hN b hb] at x
    omega
  · intro w out nr na
    have x := proportion h hN h8 sub cut w out
    have full : (N.filter fun b => ¬ G.Adj b w) = N :=
      filter_eq_self.mpr fun b hb a => out (mem_filter.mpr ⟨mem_univ _, nr, b, hb, a⟩)
    rw [nbrs_in_branches h hN na, full, h8] at x
    omega

end Moore57
