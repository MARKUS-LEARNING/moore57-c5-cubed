import Moore135.Act
/-! # What the elements of a commutative group of order 135 fix -/
namespace Moore57.Ab
open Finset

/-- Regularity of closed sets in which every point has at least two neighbours. -/
theorem closed_size' {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
    (h : IsMoore adj 57) (hV : Fintype.card V = 3250) {F : Finset V} (hF : Closed adj F)
    (hne : F.Nonempty) (hd : ∀ u ∈ F, 2 ≤ dg adj F u) (hprop : F ≠ univ) :
    ∃ d, d ≤ 8 ∧ F.card = d*d+1 ∧ ∀ u ∈ F, dg adj F u = d := by
  have E1 : ∀ u ∈ F, ∑ a ∈ F.filter (adj u), (dg adj F a : ℤ) = F.card - 1 := by
    intro u hu
    have := walk h hF hu (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    have e : ((F.filter (adj u)).card : ℤ) = dg adj F u := rfl
    rw [e] at this
    change ∑ a ∈ F.filter (adj u), ((F.filter (adj a)).card : ℤ) = _
    rw [this]; ring
  let S : ℤ := ∑ b ∈ F, (dg adj F b : ℤ)
  have E2 : ∀ u ∈ F, (dg adj F u : ℤ) * (F.card - 1) = ((dg adj F u : ℤ) - 1) * dg adj F u + S - (F.card - 1) := by
    intro u hu
    have := walk h hF hu (fun b => (dg adj F b : ℤ))
    rw [E1 u hu, sum_congr rfl fun a ha => E1 a (mem_filter.1 ha).1, sum_const, nsmul_eq_mul] at this
    exact this
  have E3 : ∀ u ∈ F, 2 * (dg adj F u : ℤ) ≤ F.card - 1 := by
    intro u hu
    rw [← E1 u hu]
    have : ∑ a ∈ F.filter (adj u), (2:ℤ) ≤ ∑ a ∈ F.filter (adj u), (dg adj F a : ℤ) := by
      refine sum_le_sum fun a ha => ?_
      have := hd a (mem_filter.1 ha).1; omega
    rw [sum_const, nsmul_eq_mul] at this
    have e : ((F.filter (adj u)).card : ℤ) = dg adj F u := rfl
    rw [e] at this; linarith
  obtain ⟨u, hu⟩ := hne
  have reg : ∀ w ∈ F, dg adj F w = dg adj F u := by
    intro w hw
    have h1 := E2 u hu
    have h2 := E2 w hw
    have h3 := E3 u hu
    have h4 := E3 w hw
    have h5 : ((dg adj F w : ℤ) - dg adj F u) * (dg adj F w + dg adj F u - F.card) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 h5 with e | e
    · have : (dg adj F w : ℤ) = dg adj F u := by linarith
      exact_mod_cast this
    · exfalso; linarith
  have hcard : F.card = dg adj F u * dg adj F u + 1 := by
    have := E1 u hu
    rw [sum_congr rfl fun a ha => by rw [reg a (mem_filter.1 ha).1], sum_const, nsmul_eq_mul] at this
    have e : ((F.filter (adj u)).card : ℤ) = dg adj F u := rfl
    rw [e] at this
    have : (F.card : ℤ) = ((dg adj F u * dg adj F u + 1 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨dg adj F u, ?_, hcard, reg⟩
  have h57 : ∀ w ∈ F, dg adj F w + (Fᶜ.filter (adj w)).card = 57 := by
    intro w _
    rw [← h.deg w, dg, ← card_union_of_disjoint]
    · congr 1; ext a; simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]; tauto
    · rw [disjoint_left]; intro a ha hb
      exact (mem_compl.1 (mem_filter.1 hb).1) (mem_filter.1 ha).1
  have hout : ∑ w ∈ F, (Fᶜ.filter (adj w)).card ≤ Fᶜ.card := by
    simp only [card_filter]
    rw [sum_comm]
    calc _ ≤ ∑ a ∈ Fᶜ, 1 := by
          refine sum_le_sum fun a ha => ?_
          rw [← card_filter]
          refine card_le_one.2 fun b hb c hc => ?_
          rw [mem_filter] at hb hc
          exact outside h hF (mem_compl.1 ha) hb.1 hc.1 (h.symm _ _ hb.2) (h.symm _ _ hc.2)
      _ = _ := by simp
  have hsum : ∑ w ∈ F, (Fᶜ.filter (adj w)).card = F.card * (57 - dg adj F u) := by
    rw [sum_const_nat (m := 57 - dg adj F u)]
    intro w hw; have := h57 w hw; rw [reg w hw] at this; omega
  have hc : F.card + Fᶜ.card = 3250 := by rw [card_add_card_compl, hV]
  have hF' : F.card ≠ 3250 := by
    intro e; apply hprop; rw [← card_eq_iff_eq_univ, e, hV]
  have hle := h57 u hu
  rw [hsum] at hout
  rw [hcard] at hout hc
  have key : ∀ d ≤ 57, 9 ≤ d → (d*d+1) * (57 - d) + (d*d+1) ≤ 3250 → d*d+1 = 3250 := by decide +kernel
  by_contra h8
  exact hF' (hcard.trans (key _ (by omega) (by omega) (by omega)))

/-- A faithful action of a commutative group of order 135 on a degree 57 Moore graph. -/
structure Sys {T : Type*} [AddCommGroup T] [Fintype T] {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (s : T → V → V) : Prop where
  moore : IsMoore adj 57
  act : IsAct adj s
  card : Fintype.card V = 3250
  faith : ∀ x, x ≠ 0 → ∃ v, s x v ≠ v
  ord : Fintype.card T = 135

section
variable {T : Type*} [AddCommGroup T] [Fintype T] [DecidableEq T] {V : Type*} [Fintype V] [DecidableEq V]
  {adj : V → V → Prop} [DecidableRel adj] {s : T → V → V}

/-- points fixed by `x` -/
def Fx (s : T → V → V) (x : T) : Finset V := univ.filter fun v => s x v = v
theorem mem_Fx {x : T} {v : V} : v ∈ Fx s x ↔ s x v = v := by simp [Fx]

theorem closed_Fx {k} (h : IsMoore adj k) (hs : IsAct adj s) (x : T) : Closed adj (Fx s x) := by
  intro u hu w hw hne c h1 h2
  rw [mem_Fx] at *
  refine no4 h hne ?_ ?_ h1 h2
  · nth_rw 1 [← hu]; rw [hs.adj_iff]; exact h1
  · nth_rw 1 [← hw]; rw [hs.adj_iff]; exact h2

theorem Fx_inv (hs : IsAct adj s) (x y : T) {v : V} (hv : v ∈ Fx s x) : s y v ∈ Fx s x := by
  rw [mem_Fx] at *; rw [act_comm hs, hv]

theorem act_nsmul (hs : IsAct adj s) (x : T) (n : ℕ) (v : V) : s (n • x) v = (s x)^[n] v := by
  induction n with
  | zero => rw [zero_smul, hs.zero]; rfl
  | succ n ih => rw [succ_nsmul', hs.add, ih, Function.iterate_succ_apply']

theorem fix_nsmul (hs : IsAct adj s) {x : T} {v : V} (h : s x v = v) (n : ℕ) : s (n • x) v = v := by
  rw [act_nsmul hs]; exact Function.iterate_fixed h n

/-- if `f^(p^n)` is the identity on `B`, then `B` and its fixed part have the same size mod `p` -/
theorem fixed_set {α : Type*} [DecidableEq α] {p n : ℕ} [Fact p.Prime] (g : α → α) (B : Finset α)
    (hB : ∀ v ∈ B, g v ∈ B) (hg : ∀ v ∈ B, g^[p^n] v = v) : (B.filter fun v => g v = v).card % p = B.card % p := by
  let f : B → B := fun v => ⟨g v, hB v v.2⟩
  have hit : ∀ n (v : B), ((f^[n] v : B) : α) = g^[n] v := by
    intro n; induction n with
    | zero => intro v; rfl
    | succ n ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  have hf : f^[p^n] = id := by
    funext v; apply Subtype.ext
    rw [hit, hg _ v.2]; rfl
  have := Equiv.Perm.card_fixedPoints_modEq hf
  rw [Fintype.card_coe] at this
  have e : Fintype.card (Function.fixedPoints f) = (B.filter fun v => g v = v).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun v => ⟨v.1.1, mem_filter.2 ⟨v.1.2, congrArg Subtype.val v.2⟩⟩,
      fun v => ⟨⟨v.1, (mem_filter.1 v.2).1⟩, Subtype.ext (mem_filter.1 v.2).2⟩, fun v => rfl, fun v => rfl⟩
  rw [← e]; exact this.symm

theorem fixed_modn (hs : IsAct adj s) {p n : ℕ} [Fact p.Prime] {x : T} (hx : p^n • x = 0) (B : Finset V)
    (hB : ∀ v ∈ B, s x v ∈ B) : (B.filter fun v => s x v = v).card % p = B.card % p :=
  fixed_set (n := n) (s x) B hB fun v _ => by rw [← act_nsmul hs, hx, hs.zero]

theorem fixed_mod (hs : IsAct adj s) {p : ℕ} [Fact p.Prime] {x : T} (hx : p • x = 0) (B : Finset V)
    (hB : ∀ v ∈ B, s x v ∈ B) : (B.filter fun v => s x v = v).card % p = B.card % p :=
  fixed_modn (n := 1) hs (by rwa [pow_one]) B hB

variable (S : Sys adj s)
include S

theorem Fx_ne {x : T} (h0 : x ≠ 0) : Fx s x ≠ univ := by
  intro e
  obtain ⟨v, hv⟩ := S.faith x h0
  exact hv (mem_Fx.1 (e ▸ mem_univ v))

theorem Fx_deg {p : ℕ} [Fact p.Prime] {x y : T} (hx : p • x = 0) {u : V} (hu : u ∈ Fx s x) : dg adj (Fx s x) u % p = 57 % p := by
  rw [← S.moore.deg u, ← fixed_mod S.act hx (univ.filter (adj u))]
  · have : (Fx s x).filter (adj u) = (univ.filter (adj u)).filter fun v => s x v = v := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_Fx]; tauto
    rw [dg, this]
  · intro v hv; rw [mem_filter] at *; refine ⟨mem_univ _, ?_⟩
    have := (S.act.adj_iff x u v).2 hv.2
    rwa [mem_Fx.1 hu] at this

/-- an element of order 5 fixes 0, 5 or 50 points -/
theorem Fx5 {x : T} (h0 : x ≠ 0) (hx : 5 • x = 0) : (Fx s x).card = 0 ∨ (Fx s x).card = 5 ∨ (Fx s x).card = 50 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rcases (Fx s x).eq_empty_or_nonempty with e | hne
  · left; rw [e]; rfl
  · right
    have hd : ∀ u ∈ Fx s x, dg adj (Fx s x) u % 5 = 2 := fun u hu => Fx_deg (y := x) S hx hu
    obtain ⟨d, hd7, hc, hr⟩ := closed_size' S.moore S.card (closed_Fx S.moore S.act x) hne
      (fun u hu => by have := hd u hu; omega) (Fx_ne S h0)
    obtain ⟨u, hu⟩ := hne
    have := hd u hu; rw [hr u hu] at this
    rw [hc]; interval_cases d <;> simp_all

/-- no triangles: an element of order 3 moves no point to a neighbour -/
theorem a1_three {y : T} (hy : 3 • y = 0) : a1 adj s y = 0 := by
  rw [a1, card_eq_zero, filter_eq_empty_iff]
  intro v _ h
  have h1 : adj (s y (s y v)) (s y v) := (S.act.adj_iff y _ _).2 h
  have h2 : s y (s y (s y v)) = v := by
    rw [← S.act.add, ← S.act.add]
    have : y + y + y = 3 • y := by abel
    rw [this, hy, S.act.zero]
  have h3 : adj v (s y (s y v)) := by
    have := (S.act.adj_iff y _ _).2 h1; rwa [h2] at this
  exact S.moore.tri (s y v) v (s y (s y v)) h (S.moore.symm _ _ h1) h3

/-- an element of order 3 fixes 10 points (a Petersen graph), each with 3 neighbours among them -/
theorem Fx3 {y : T} (h0 : y ≠ 0) (hy : 3 • y = 0) : (Fx s y).card = 10 ∧ ∀ u ∈ Fx s y, dg adj (Fx s y) u = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h2 : y + y ≠ 0 := by
    intro e; apply h0
    have : 3 • y = y + (y + y) := by abel
    rw [hy, e, add_zero] at this; exact this.symm
  have hy2 : 3 • (y+y) = 0 := by rw [smul_add, hy, add_zero]
  have ny : y ≠ y + y := by intro e; apply h0; simpa using e
  have a2 : a0 s (y+y) = a0 s y := by
    unfold a0; congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      have := fix_nsmul S.act h 2
      have e : 2 • (y+y) = y + 3 • y := by abel
      rwa [e, hy, add_zero] at this
    · intro h; rw [S.act.add, h, h]
  have a00 : a0 s 0 = 3250 := by unfold a0; rw [filter_true_of_mem fun v _ => S.act.zero v, card_univ, S.card]
  have a10 : a1 adj s 0 = 0 := a1_three S (by simp)
  have key := trace_dvd S.moore S.act 7 (by norm_num) (by norm_num) (by rw [S.card]) ({0, y, y+y} : Finset T) (by simp) (by
    have e1 : y + (y+y) = 0 := by rw [← hy]; abel
    have e2 : y + y + (y+y) = y := by
      have : y + y + (y+y) = y + 3 • y := by abel
      rw [this, hy, add_zero]
    have e3 : y + y + y = 0 := by rw [← hy]; abel
    have imp : ∀ x ∈ ({0, y, y+y} : Finset T), ∀ z ∈ ({0, y, y+y} : Finset T), x + z ∈ ({0, y, y+y} : Finset T) := by
      intro x hx z hz
      simp only [mem_insert, mem_singleton] at *
      rcases hx with h | h | h <;> rcases hz with h' | h' | h' <;> rw [h, h'] <;>
        simp [e1, e2, e3]
    intro x hx z
    refine ⟨fun h => ?_, imp x hx z⟩
    have h3 := imp x hx _ (imp x hx _ h)
    have : x + (x + (x + z)) = z := by
      have h3x : 3 • x = 0 := by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · simp
        · exact hy
        · exact hy2
      have : x + (x + (x + z)) = 3 • x + z := by abel
      rw [this, h3x, zero_add]
    rwa [this] at h3)
  have hc : ({0, y, y+y} : Finset T).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa using ny
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm h0, Ne.symm h2⟩
  rw [hc, sum_insert, sum_insert, sum_singleton, a00, a10, a1_three S hy, a1_three S hy2, a2] at key
  rotate_left
  · simpa using ny
  · simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm h0, Ne.symm h2⟩
  have ec : a0 s y = (Fx s y).card := rfl
  rw [ec] at key
  push_cast at key
  have hd : ∀ u ∈ Fx s y, dg adj (Fx s y) u % 3 = 0 := fun u hu => Fx_deg (y := y) S hy hu
  have hne : (Fx s y).Nonempty := by
    rw [← card_pos]; by_contra h; have : (Fx s y).card = 0 := by omega
    rw [this] at key; norm_num at key
  have hd2 : ∀ u ∈ Fx s y, 2 ≤ dg adj (Fx s y) u := by
    intro u hu
    by_contra h
    have h0' : dg adj (Fx s y) u = 0 := by have := hd u hu; omega
    have none : ∀ w ∈ Fx s y, ¬ adj u w := by
      intro w hw ha
      have : w ∈ (Fx s y).filter (adj u) := mem_filter.2 ⟨hw, ha⟩
      rw [card_eq_zero.1 h0'] at this; exact notMem_empty _ this
    have : Fx s y = {u} := by
      ext w; rw [mem_singleton]
      refine ⟨fun hw => ?_, fun e => e ▸ hu⟩
      by_contra hne
      obtain ⟨c, hc, -⟩ := S.moore.uniq u w (Ne.symm hne) (none w hw)
      exact none c (closed_Fx S.moore S.act y u hu w hw (Ne.symm hne) c hc.1 hc.2) hc.1
    rw [this, card_singleton] at key; norm_num at key
  obtain ⟨d, hd7, hc', hr⟩ := closed_size' S.moore S.card (closed_Fx S.moore S.act y) hne hd2 (Fx_ne S h0)
  have : d = 3 := by
    rw [hc'] at key
    interval_cases d <;> first | rfl | (exfalso; norm_num at key)
  subst this
  exact ⟨hc', hr⟩

/-- if `x` has order 5 and `y` order 3, then `x` fixes no point fixed by `y` -/
theorem not_both {x y : T} (hx0 : x ≠ 0) (hx : 5 • x = 0) (hy0 : y ≠ 0) (hy : 3 • y = 0) {f : V} (hf : f ∈ Fx s y) :
    s x f ≠ f := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro hxf
  obtain ⟨hc, hr⟩ := Fx3 S hy0 hy
  -- a point of `F = Fix y` fixed by `x` has all its neighbours in `F` fixed by `x`
  have step : ∀ u ∈ Fx s y, s x u = u → ∀ w ∈ Fx s y, adj u w → s x w = w := by
    intro u hu hxu w hw ha
    have h1 := fixed_mod S.act hx ((Fx s y).filter (adj u)) (by
      intro v hv; rw [mem_filter] at *
      refine ⟨Fx_inv S.act y x hv.1, ?_⟩
      have := (S.act.adj_iff x u v).2 hv.2; rwa [hxu] at this)
    have h2 : ((Fx s y).filter (adj u)).card = 3 := hr u hu
    have h3 := card_filter_le ((Fx s y).filter (adj u)) (fun v => s x v = v)
    have h4 : (((Fx s y).filter (adj u)).filter fun v => s x v = v) = (Fx s y).filter (adj u) :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have : w ∈ (((Fx s y).filter (adj u)).filter fun v => s x v = v) := by rw [h4]; exact mem_filter.2 ⟨hw, ha⟩
    exact (mem_filter.1 this).2
  have all : ∀ w ∈ Fx s y, s x w = w := by
    intro w hw
    by_cases e : f = w
    · exact e ▸ hxf
    by_cases ha : adj f w
    · exact step f hf hxf w hw ha
    · obtain ⟨c, ⟨h1, h2⟩, -⟩ := S.moore.uniq f w e ha
      have hcF := closed_Fx S.moore S.act y f hf w hw e c h1 h2
      exact step c hcF (step f hf hxf c hcF h1) w hw (S.moore.symm _ _ h2)
  have h1 := fixed_mod S.act hy (Fx s x) (fun v hv => Fx_inv S.act x y hv)
  have h2 : ((Fx s x).filter fun v => s y v = v) = Fx s y := by
    ext v; simp only [mem_filter, mem_Fx]
    exact ⟨fun h => h.2, fun h => ⟨all v (mem_Fx.2 h), h⟩⟩
  rw [h2, hc] at h1
  rcases Fx5 S hx0 hx with e | e | e <;> rw [e] at h1 <;> omega

/-- an element of order 5 fixes nothing, once the group has an element of order 3 -/
theorem free5 {x y : T} (hx0 : x ≠ 0) (hx : 5 • x = 0) (hy0 : y ≠ 0) (hy : 3 • y = 0) (v : V) : s x v ≠ v := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h1 := fixed_mod S.act hy (Fx s x) (fun v hv => Fx_inv S.act x y hv)
  have h2 : ((Fx s x).filter fun v => s y v = v) = ∅ := by
    rw [filter_eq_empty_iff]
    intro v hv h; exact not_both S hx0 hx hy0 hy (mem_Fx.2 h) (mem_Fx.1 hv)
  rw [h2, card_empty] at h1
  have h3 : (Fx s x).card = 0 := by
    rcases Fx5 S hx0 hx with e | e | e
    · exact e
    all_goals rw [e] at h1; omega
  intro h
  have : v ∈ Fx s x := mem_Fx.2 h
  rw [card_eq_zero.1 h3] at this; exact notMem_empty _ this
end
end Moore57.Ab
