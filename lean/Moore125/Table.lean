import Moore125.Pattern
/-! # The five-step table of the pattern -/
namespace Moore57
open Finset
section
variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {z h g : Equiv.Perm V}

/-- the column of a point `w`: its neighbours `g^i (t i)` in the five graphs -/
def Col (adj : V → V → Prop) (h g : Equiv.Perm V) (w : V) (t : ℕ → V) : Prop := ∀ i < 5, t i ∈ fix h ∧ adj w ((g^i) (t i))

variable (P : Pat adj z h g)
include P

theorem Pat.col_out {w : V} {t : ℕ → V} (hw : Col adj h g w t) {i : ℕ} (hi : i < 5) : w ∉ FF h g i := by
  intro hm
  obtain ⟨j, hj, hij⟩ : ∃ j < 5, i ≠ j := by
    by_cases e : i = 0
    · exact ⟨1, by norm_num, by omega⟩
    · exact ⟨0, by norm_num, e⟩
  exact P.unjoined hi hj hij hm (mem_FF' (hw j hj).1) (hw j hj).2

theorem Pat.col_ex {p q : V} (hp : p ∈ fix h) (hq : q ∈ fix h) : ∃ w t, Col adj h g w t ∧ t 0 = p ∧ t 1 = q := by
  have h0 : p ∈ FF h g 0 := by simpa using mem_FF' (g := g) (i := 0) hp
  have h1 : (g^1) q ∈ FF h g 1 := mem_FF' hq
  have hna := P.unjoined (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num) h0 h1
  obtain ⟨w, ⟨a0, a1⟩, -⟩ := P.moore.uniq p ((g^1) q) (fun e => P.disj (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num) h0 (by rw [e]; exact h1)) hna
  have hw : w ∉ FF h g 0 := fun hm => P.unjoined (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num) hm h1 (P.moore.symm _ _ a1)
  have key : ∀ j, ∃ r, 2 ≤ j → j < 5 → r ∈ fix h ∧ adj w ((g^j) r) := by
    intro j
    by_cases hj : 2 ≤ j ∧ j < 5
    · obtain ⟨u, hu, hu'⟩ := P.spread (i := 0) (j := j) (by norm_num) hj.2 (by omega) hw h0 (P.moore.symm _ _ a0)
      exact ⟨(g^j)⁻¹ u, fun _ _ => ⟨mem_FF.1 hu, by simpa using hu'⟩⟩
    · exact ⟨p, fun a b => absurd ⟨a, b⟩ hj⟩
  choose r hr using key
  refine ⟨w, fun i => if i = 0 then p else if i = 1 then q else r i, ?_, by simp, by simp⟩
  intro i hi
  by_cases e0 : i = 0
  · subst e0; simpa using ⟨hp, P.moore.symm _ _ a0⟩
  by_cases e1 : i = 1
  · subst e1; simpa using ⟨hq, P.moore.symm _ _ a1⟩
  · simp only [e0, e1, ite_false]; exact hr i (by omega) hi

/-- columns with the same symbols in two places differ by the group of `z` and `h` -/
theorem Pat.col_eq {w w' : V} {t t' : ℕ → V} (hw : Col adj h g w t) (hw' : Col adj h g w' t') {i j : ℕ} (hi : i < 5) (hj : j < 5)
    (hij : i ≠ j) {a b : ℕ} (ha : t' i = (z^a) (t i)) (hb : t' j = (z^b) (t j)) : ∃ k l : ℕ, w' = (z^k*h^l) w := by
  obtain ⟨k, l, hkl⟩ := P.trans hi hj hij a b
  have mi := mem_FF' (g := g) (i := i) (hw i hi).1
  have mj := mem_FF' (g := g) (i := j) (hw j hj).1
  obtain ⟨e1, e2⟩ := hkl _ mi _ mj
  have sw : ∀ n m (v : V), (g^m) ((z^n) v) = (z^n) ((g^m) v) := fun n m v => congrArg (fun f : Equiv.Perm V => f v) (P.gzn n m)
  refine ⟨k, l, ?_⟩
  have b1 := (P.awk k l _ _).2 (hw i hi).2
  have b2 := (P.awk k l _ _).2 (hw j hj).2
  have c1 := (hw' i hi).2
  have c2 := (hw' j hj).2
  rw [e1] at b1; rw [e2] at b2; rw [ha, sw] at c1; rw [hb, sw] at c2
  refine no4 P.moore (u := (z^a) ((g^i) (t i))) (v := (z^b) ((g^j) (t j))) ?_ (P.moore.symm _ _ c1) (P.moore.symm _ _ c2) (P.moore.symm _ _ b1) (P.moore.symm _ _ b2)
  intro e
  exact P.disj hi hj hij (P.z_FF a mi) (e ▸ P.z_FF b mj)

theorem Pat.col_all {w w' : V} {t t' : ℕ → V} (hw : Col adj h g w t) (hw' : Col adj h g w' t') {k l : ℕ} (e : w' = (z^k*h^l) w)
    {i : ℕ} (hi : i < 5) : ∃ m : ℕ, t' i = (z^m) (t i) := by
  have mi := mem_FF' (g := g) (i := i) (hw i hi).1
  have e1 : (z^k*h^l) ((g^i) (t i)) = (z^(k+4*i*l)) ((g^i) (t i)) := by
    rw [Equiv.Perm.mul_apply, P.hl_act l mi, P.z_add]
  have b1 := (P.awk k l _ _).2 (hw i hi).2
  rw [e1, ← e] at b1
  have := outside P.moore (P.closed i) (P.col_out hw' hi) (mem_FF' (hw' i hi).1) (P.z_FF _ mi) (hw' i hi).2 b1
  refine ⟨k+4*i*l, (g^i).injective ?_⟩
  rw [this]
  exact (congrArg (fun f : Equiv.Perm V => f (t i)) (P.gzn (k+4*i*l) i)).symm

/-- `g⁻¹` turns the column around -/
theorem Pat.col_shift {w : V} {t : ℕ → V} (hw : Col adj h g w t) :
    ∃ t', Col adj h g (g⁻¹ w) t' ∧ (∀ i < 4, t' i = t (i+1)) ∧ ∃ m : ℕ, t' 4 = (z^m) (t 0) := by
  obtain ⟨k, hk⟩ := P.g5
  have h0 := hw 0 (by norm_num)
  have e4 : (g^4) ((z^(4*k)) (t 0)) = g⁻¹ (t 0) := by
    rw [Equiv.Perm.eq_inv_iff_eq, ← Equiv.Perm.mul_apply, ← pow_succ', show 4+1 = 5 from rfl, hk, P.z_add,
      P.z_mul (n := 0) (by omega)]; simp
  refine ⟨fun i => if i = 4 then (z^(4*k)) (t 0) else t (i+1), ?_, fun i hi => by simp [show i ≠ 4 by omega], 4*k, by simp⟩
  intro i hi
  by_cases e : i = 4
  · subst e
    simp only [ite_true]
    refine ⟨?_, ?_⟩
    · have := P.z_FF (i := 0) (4*k) (v := t 0) (by simpa using mem_FF' (g := g) (i := 0) h0.1)
      simpa [mem_FF] using this
    · rw [e4, P.ag.inv]; simpa using h0.2
  · simp only [e, ite_false]
    refine ⟨(hw (i+1) (by omega)).1, ?_⟩
    have := (hw (i+1) (by omega)).2
    rw [← P.ag.inv, pow_succ', Equiv.Perm.mul_apply] at this
    simpa using this

/-- names for the ten symbols: the 50 points of `fix h` in fives -/
theorem Pat.names : ∃ c : V → Fin 10, (∀ p ∈ fix h, ∀ q ∈ fix h, c p = c q ↔ ∃ m : ℕ, q = (z^m) p) ∧ ∀ x, ∃ p ∈ fix h, c p = x := by
  classical
  let o : V → Finset V := fun p => (range 5).image fun k => (z^k) p
  have hz : ∀ p ∈ fix h, ∀ n, (z^n) p ∈ fix h := by
    intro p hp n
    have := P.z_FF (i := 0) n (v := p) (by simpa using mem_FF' (g := g) (i := 0) hp)
    simpa [mem_FF] using this
  have mo : ∀ p q, q ∈ o p ↔ ∃ m : ℕ, q = (z^m) p := by
    intro p q; simp only [o, mem_image, mem_range]
    constructor
    · rintro ⟨k, -, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨m, rfl⟩; exact ⟨m%5, Nat.mod_lt _ (by norm_num), P.z_mul (by omega) p⟩
  have oe : ∀ p q, o p = o q ↔ ∃ m : ℕ, q = (z^m) p := by
    intro p q; rw [← mo]
    constructor
    · intro e; rw [e, mo]; exact ⟨0, by simp⟩
    · intro hq
      obtain ⟨m, rfl⟩ := (mo _ _).1 hq
      ext r; rw [mo, mo]
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨n+4*m, by rw [P.z_add]; exact P.z_mul (by omega) p⟩
      · rintro ⟨n, rfl⟩; exact ⟨n+m, P.z_add _ _ _⟩
  have co : ∀ p, (o p).card = 5 := by
    intro p; rw [card_image_of_injOn, card_range]
    intro a ha b hb e
    have := P.z_inj e
    simp only [coe_range, Set.mem_Iio] at ha hb; omega
  have c10 : ((fix h).image o).card = 10 := by
    have := card_eq_sum_card_image o (fix h)
    rw [sum_const_nat (m := 5), P.h50] at this
    · omega
    · intro O hO
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hO
      rw [← co p]; congr 1; ext q
      rw [mem_filter, mo, eq_comm, oe]
      exact ⟨fun h => h.2, fun ⟨m, e⟩ => ⟨e ▸ hz p hp m, m, e⟩⟩
  let e := Finset.equivFinOfCardEq c10
  refine ⟨fun v => if hv : v ∈ fix h then e ⟨o v, mem_image_of_mem _ hv⟩ else 0, ?_, ?_⟩
  · intro p hp q hq
    simp only [hp, hq, dite_eq_left]
    rw [e.apply_eq_iff_eq, Subtype.mk.injEq, oe]
  · intro x
    obtain ⟨p, hp, hpo⟩ := mem_image.1 (e.symm x).2
    refine ⟨p, hp, ?_⟩
    simp only [hp, dite_eq_left]
    rw [← e.apply_symm_apply x]; congr 1; exact Subtype.ext hpo

/-- **The table.** The pattern gives a five-step table of size 10 with one-to-one rows. A symbol with `x·x = x` gives a point
that some `z^k h^l` moves where `g⁻¹` does. -/
theorem Pat.table : ∃ op, FiveStep op ∧ RowInj op ∧
    ((∃ x, op x x = x) → ∃ (w : V) (k l : ℕ), (∀ i < 5, w ∉ FF h g i) ∧ g⁻¹ w = (z^k*h^l) w) := by
  obtain ⟨c, hc, hs⟩ := P.names
  choose r hr hrc using hs
  have ex : ∀ x y, ∃ w t, Col adj h g w t ∧ c (t 0) = x ∧ c (t 1) = y := by
    intro x y
    obtain ⟨w, t, h1, h2, h3⟩ := P.col_ex (hr x) (hr y)
    exact ⟨w, t, h1, by rw [h2, hrc], by rw [h3, hrc]⟩
  choose W t hW h0 h1 using ex
  let op : Fin 10 → Fin 10 → Fin 10 := fun x y => c (t x y 2)
  have same : ∀ {w w' : V} {s s' : ℕ → V}, Col adj h g w s → Col adj h g w' s' → ∀ {i j}, i < 5 → j < 5 → i ≠ j →
      c (s i) = c (s' i) → c (s j) = c (s' j) → (∃ k l : ℕ, w' = (z^k*h^l) w) ∧ ∀ n < 5, c (s n) = c (s' n) := by
    intro w w' s s' a b i j hi hj hij e1 e2
    obtain ⟨m1, e1⟩ := (hc _ (a i hi).1 _ (b i hi).1).1 e1
    obtain ⟨m2, e2⟩ := (hc _ (a j hj).1 _ (b j hj).1).1 e2
    obtain ⟨k, l, e⟩ := P.col_eq a b hi hj hij e1 e2
    exact ⟨⟨k, l, e⟩, fun n hn => (hc _ (a n hn).1 _ (b n hn).1).2 (P.col_all a b e hn)⟩
  have key : ∀ {w : V} {s : ℕ → V}, Col adj h g w s → op (c (s 0)) (c (s 1)) = c (s 2) := by
    intro w s a
    exact (same (hW _ _) a (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num) (h0 _ _) (h1 _ _)).2 2 (by norm_num)
  have shift : ∀ {w : V} {s : ℕ → V}, Col adj h g w s → ∃ s', Col adj h g (g⁻¹ w) s' ∧ (∀ i < 4, c (s' i) = c (s (i+1))) ∧ c (s' 4) = c (s 0) := by
    intro w s a
    obtain ⟨s', b, e, m, e'⟩ := P.col_shift a
    exact ⟨s', b, fun i hi => by rw [e i hi], ((hc _ (a 0 (by norm_num)).1 _ (b 4 (by norm_num)).1).2 ⟨m, e'⟩).symm⟩
  refine ⟨op, ?_, ?_, ?_⟩
  · intro x y
    have a0 := hW x y
    obtain ⟨s1, a1, e1, f1⟩ := shift a0
    obtain ⟨s2, a2, e2, f2⟩ := shift a1
    obtain ⟨s3, a3, e3, f3⟩ := shift a2
    obtain ⟨s4, a4, e4, f4⟩ := shift a3
    have k0 := key a0; have k1 := key a1; have k2 := key a2; have k3 := key a3; have k4 := key a4
    simp only [e1 0 (by norm_num), e1 1 (by norm_num), e1 2 (by norm_num), e1 3 (by norm_num), f1,
      e2 0 (by norm_num), e2 1 (by norm_num), e2 2 (by norm_num), e2 3 (by norm_num), f2,
      e3 0 (by norm_num), e3 1 (by norm_num), e3 2 (by norm_num), e3 3 (by norm_num), f3,
      e4 0 (by norm_num), e4 1 (by norm_num), e4 2 (by norm_num), e4 3 (by norm_num), f4, h0, h1, zero_add, Nat.reduceAdd] at k0 k1 k2 k3 k4
    constructor
    · rw [k0, k1, k2, k3]
    · rw [k0, k1, k2, k4]
  · intro x y y' e
    have := (same (hW x y) (hW x y') (i := 0) (j := 2) (by norm_num) (by norm_num) (by norm_num) (by rw [h0, h0]) e).2 1 (by norm_num)
    rwa [h1, h1] at this
  · rintro ⟨x, hx⟩
    have a0 := hW x x
    obtain ⟨s1, a1, e1, f1⟩ := shift a0
    obtain ⟨⟨k, l, e⟩, -⟩ := same a0 a1 (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num)
      (by rw [e1 0 (by norm_num), h0]; exact (h1 x x).symm) (by rw [e1 1 (by norm_num), h1]; exact hx.symm)
    exact ⟨W x x, k, l, fun i hi => P.col_out a0 hi, e⟩
end
end Moore57
