import Rules.Part
/-!
# Unions of 9 branches of a degree 57 Moore graph

`r` is a point, `N` a set of its neighbours. `S r N` is the union of the branches behind the points of `N`:
the points other than `r` that are joined to a point of `N`.
-/
namespace Moore57.Rules
open Moore57.Ab Finset Matrix
variable {W : Type*} [Fintype W] [DecidableEq W] {adj : W → W → Prop} [DecidableRel adj]

/-- the union of the branches behind the points of `N` -/
def S (adj : W → W → Prop) [DecidableRel adj] (r : W) (N : Finset W) : Finset W :=
  univ.filter fun u => u ≠ r ∧ ∃ b ∈ N, adj b u

/-- A point `u` behind some neighbour of `r` has one neighbour in each branch of `N` except its own. -/
theorem nbrs_in_branches (h : IsMoore adj 57) {r : W} {N : Finset W} (hN : ∀ b ∈ N, adj r b) {u : W}
    (nu : ¬ adj r u) : ((S adj r N).filter (adj u)).card = (N.filter fun b => ¬ adj b u).card := by
  have key : ∀ b ∈ N.filter (fun b => ¬ adj b u), ∃ c, adj b c ∧ adj u c := fun b hb => by
    obtain ⟨hb, hn⟩ := mem_filter.1 hb
    have : b ≠ u := fun e => nu (e ▸ hN b hb)
    obtain ⟨c, hc, -⟩ := h.uniq b u this hn
    exact ⟨c, hc⟩
  choose! f hf using key
  symm
  refine card_bij (fun b _ => f b) (fun b hb => ?_) (fun b hb b' hb' e => ?_) (fun c hc => ?_)
  · have k := hf b hb
    simp only [S, mem_filter, mem_univ, true_and]
    exact ⟨⟨fun e => nu (h.symm _ _ (e ▸ k.2)), b, (mem_filter.1 hb).1, k.1⟩, k.2⟩
  · have k := hf b hb
    have k' := hf b' hb'
    change f b = f b' at e
    rw [← e] at k'
    have ne : f b ≠ r := fun e => nu (h.symm _ _ (e ▸ k.2))
    exact no4 h ne (h.symm _ _ k.1) (hN b (mem_filter.1 hb).1) (h.symm _ _ k'.1) (hN b' (mem_filter.1 hb').1)
  · simp only [S, mem_filter, mem_univ, true_and] at hc
    obtain ⟨⟨-, b, hb, hbc⟩, huc⟩ := hc
    have hb' : b ∈ N.filter fun b => ¬ adj b u :=
      mem_filter.2 ⟨hb, fun a => h.tri b u c a hbc huc⟩
    have k := hf b hb'
    have ne : b ≠ u := fun e => nu (e ▸ hN b hb)
    exact ⟨b, hb', no4 h ne k.1 k.2 hbc huc⟩

/-- a point behind a neighbour of `r` is not `r` and not joined to `r` -/
theorem behind (h : IsMoore adj 57) {r : W} {N : Finset W} (hN : ∀ b ∈ N, adj r b) {u : W} (hu : u ∈ S adj r N) :
    u ≠ r ∧ ¬ adj r u := by
  obtain ⟨-, a, b, hb, hbu⟩ := mem_filter.1 hu
  exact ⟨a, fun c => h.tri r b u (hN b hb) c hbu⟩

/-- inside `t` branches every point has `t - 1` neighbours -/
theorem inner_degree (h : IsMoore adj 57) {r : W} {N : Finset W} (hN : ∀ b ∈ N, adj r b) {u : W} (hu : u ∈ S adj r N) :
    ((S adj r N).filter (adj u)).card + 1 = N.card := by
  obtain ⟨a, n⟩ := behind h hN hu
  rw [nbrs_in_branches h hN n]
  obtain ⟨-, -, b, hb, hbu⟩ := mem_filter.1 hu
  have one : (N.filter fun b => adj b u) = {b} := by
    ext c; simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hc, hcu⟩ => no4 h (Ne.symm a) (hN c hc) (h.symm _ _ hcu) (hN b hb) (h.symm _ _ hbu), fun e => e ▸ ⟨hb, hbu⟩⟩
  have := card_filter_add_card_filter_not (s := N) (fun b => adj b u)
  rw [one, card_singleton] at this; omega

/-- there is a further branch, and each of its points has one neighbour in every branch of `N` -/
theorem outer_point (h : IsMoore adj 57) {r : W} {N : Finset W} (hN : ∀ b ∈ N, adj r b) (hc : N.card < 57) :
    ∃ u, u ∉ S adj r N ∧ ((S adj r N).filter (adj u)).card = N.card := by
  obtain ⟨b, hb, hbN⟩ : ∃ b ∈ univ.filter (adj r), b ∉ N := exists_mem_notMem_of_card_lt_card (by rw [h.deg]; exact hc)
  have hrb := (mem_filter.1 hb).2
  obtain ⟨u, hu, hur⟩ : ∃ u ∈ univ.filter (adj b), u ≠ r := exists_mem_ne (by rw [h.deg]; norm_num) r
  have hbu := (mem_filter.1 hu).2
  have nu : ¬ adj r u := fun a => h.tri r b u hrb a hbu
  have no : ∀ c ∈ N, ¬ adj c u := fun c hc a =>
    hbN (no4 h (Ne.symm hur) hrb (h.symm _ _ hbu) (hN c hc) (h.symm _ _ a) ▸ hc)
  refine ⟨u, fun hS => ?_, ?_⟩
  · obtain ⟨-, -, c, hc, hcu⟩ := mem_filter.1 hS
    exact no c hc hcu
  · rw [nbrs_in_branches h hN nu, filter_true_of_mem no]

theorem split_card {S P : Finset W} (hP : P ⊆ S) (u : W) :
    (P.filter (adj u)).card + ((S \ P).filter (adj u)).card = (S.filter (adj u)).card := by
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff), ← filter_union, union_sdiff_of_subset hP]

/-- weight `a` on `P` and `b` on `Q` -/
theorem two_value (P Q : Finset W) (a b : ℝ) (u : W) :
    (Adj ℝ adj *ᵥ (a • ind P + b • ind Q)) u = a * (P.filter (adj u)).card + b * (Q.filter (adj u)).card := by
  have m : ∀ K : Finset W, (Adj ℝ adj *ᵥ ind K) u = ((K.filter (adj u)).card : ℝ) := fun K => by
    simp only [mulVec, dotProduct, Adj, of_apply, ind, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, sum_boole]
  simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m]

theorem q_of_local (x : W → ℝ) (c : ℝ) (hx : ∀ u, x u ≠ 0 → (Adj ℝ adj *ᵥ x) u = c * x u) : q adj x = c * (x ⬝ᵥ x) := by
  simp only [q, dotProduct, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases e : x u = 0
  · simp [e]
  · rw [show (Adj ℝ adj *ᵥ x) u = _ from hx u e]; ring

/-- the weights `|Q|` on `P`, `-|P|` on `Q = S \ P`, when no join leaves `P` inside `S` -/
theorem piece_weight (h : IsMoore adj 57) {S P : Finset W} (hP : P ⊆ S) (d : ℕ) (hd : ∀ u ∈ S, (S.filter (adj u)).card = d)
    (cut : ∀ u ∈ P, ∀ v ∈ S \ P, ¬ adj u v) (x : W → ℝ)
    (hx : x = ((S \ P).card : ℝ) • ind P + (-(P.card : ℝ)) • ind (S \ P)) :
    ∑ i, x i = 0 ∧ (∀ u, x u ≠ 0 → (Adj ℝ adj *ᵥ x) u = d * x u) := by
  have s : ∀ K : Finset W, ∑ v, ind K v = (K.card : ℝ) := fun K => by simp [ind]
  constructor
  · simp only [hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, s]; ring
  · intro u hu
    have sp := split_card (adj := adj) hP u
    by_cases a : u ∈ P
    · have z : ((S \ P).filter (adj u)) = ∅ := filter_eq_empty_iff.2 fun v hv => cut u a v hv
      rw [z, card_empty, add_zero, hd u (hP a)] at sp
      rw [hx, two_value, z, sp]
      simp [ind, a]; ring
    · by_cases b : u ∈ S
      · have z : (P.filter (adj u)) = ∅ := filter_eq_empty_iff.2 fun v hv k => cut v hv u (mem_sdiff.2 ⟨b, a⟩) (h.symm _ _ k)
        rw [z, card_empty, zero_add, hd u b] at sp
        rw [hx, two_value, z, sp]
        simp [ind, a, b]; ring
      · exact absurd (by simp [hx, ind, a, b]) hu

/-- **9 branches are connected**: no nonempty proper part of their union is cut off from the rest. -/
theorem nine_connected (h : IsMoore adj 57) (hW : Fintype.card W = 3250) (r : W) (N : Finset W) (hN : ∀ b ∈ N, adj r b)
    (h9 : N.card = 9) (P : Finset W) (hP : P ⊆ S adj r N) (hne : P.Nonempty) (hne' : (S adj r N \ P).Nonempty) :
    ∃ u ∈ P, ∃ v ∈ S adj r N \ P, adj u v := by
  by_contra hno
  push Not at hno
  have hd : ∀ u ∈ S adj r N, ((S adj r N).filter (adj u)).card = 8 := fun u hu => by have := inner_degree h hN hu; omega
  obtain ⟨s0, loc⟩ := piece_weight h hP 8 hd hno _ rfl
  set x : W → ℝ := ((S adj r N \ P).card : ℝ) • ind P + (-(P.card : ℝ)) • ind (S adj r N \ P) with hx
  have up := part_upper h hW x
  rw [s0, q_of_local x _ loc] at up
  obtain ⟨p, hp⟩ := hne
  have xp : 0 < x p := by simp [hx, ind, hp]; exact card_pos.2 hne' |> fun a => by simpa using a
  have : 0 < x ⬝ᵥ x := by
    simp only [dotProduct]
    exact sum_pos' (fun i _ => mul_self_nonneg _) ⟨p, mem_univ _, mul_pos xp xp⟩
  push_cast at up; nlinarith

/-- **9 branches are not two-colourable.** -/
theorem nine_not_two_colourable (h : IsMoore adj 57) (r : W) (N : Finset W) (hN : ∀ b ∈ N, adj r b)
    (h9 : N.card = 9) (P : Finset W) (hP : P ⊆ S adj r N) :
    (∃ u ∈ P, ∃ v ∈ P, adj u v) ∨ ∃ u ∈ S adj r N \ P, ∃ v ∈ S adj r N \ P, adj u v := by
  by_contra hno
  push Not at hno
  obtain ⟨n1, n2⟩ := hno
  have hd : ∀ u ∈ S adj r N, ((S adj r N).filter (adj u)).card = 8 := fun u hu => by have := inner_degree h hN hu; omega
  set Q := S adj r N \ P with hQ
  have pq : ∀ u ∈ P, (P.filter (adj u)).card = 0 ∧ (Q.filter (adj u)).card = 8 := fun u hu => by
    have z : P.filter (adj u) = ∅ := filter_eq_empty_iff.2 fun v hv => n1 u hu v hv
    have := split_card (adj := adj) hP u
    rw [hd u (hP hu), z] at this; exact ⟨by rw [z]; rfl, by simpa using this⟩
  have qp : ∀ u ∈ Q, (Q.filter (adj u)).card = 0 ∧ (P.filter (adj u)).card = 8 := fun u hu => by
    have z : Q.filter (adj u) = ∅ := filter_eq_empty_iff.2 fun v hv => n2 u hu v hv
    have := split_card (adj := adj) hP u
    rw [hd u (mem_sdiff.1 hu).1, ← hQ, z] at this; exact ⟨by rw [z]; rfl, by simpa using this⟩
  have same : P.card = Q.card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P) (t := Q) adj
    have e1 : ∑ u ∈ P, (bipartiteAbove adj Q u).card = P.card * 8 := by
      rw [sum_congr rfl fun u hu => show (bipartiteAbove adj Q u).card = 8 from (pq u hu).2, sum_const]; rfl
    have e2 : ∑ u ∈ Q, (bipartiteBelow adj P u).card = Q.card * 8 := by
      rw [sum_congr rfl fun u hu => show (bipartiteBelow adj P u).card = 8 from ?_, sum_const]; rfl
      rw [← (qp u hu).2]; congr 1; ext v
      simp only [bipartiteBelow, mem_filter]
      exact ⟨fun k => ⟨k.1, h.symm _ _ k.2⟩, fun k => ⟨k.1, h.symm _ _ k.2⟩⟩
    omega
  set x : W → ℝ := (1:ℝ) • ind P + (-1:ℝ) • ind Q with hx
  have s : ∀ K : Finset W, ∑ v, ind K v = (K.card : ℝ) := fun K => by simp [ind]
  have s0 : ∑ i, x i = 0 := by
    simp only [hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, s, same]; ring
  have dj : ∀ u ∈ P, u ∉ Q := fun u hu k => (mem_sdiff.1 k).2 hu
  have loc : ∀ u, x u ≠ 0 → (Adj ℝ adj *ᵥ x) u = -8 * x u := by
    intro u hu
    by_cases a : u ∈ P
    · rw [hx, two_value, (pq u a).1, (pq u a).2]; simp [ind, a, dj u a]
    · by_cases b : u ∈ Q
      · rw [hx, two_value, (qp u b).1, (qp u b).2]; simp [ind, a, b]
      · exact absurd (by simp [hx, ind, a, b]) hu
  obtain ⟨u, hu, hu9⟩ := outer_point h hN (by omega)
  have t := tight_lower h x s0 (q_of_local x _ loc) u
  have nP : u ∉ P := fun k => hu (hP k)
  have nQ : u ∉ Q := fun k => hu (mem_sdiff.1 k).1
  rw [hx, two_value] at t
  simp [ind, nP, nQ] at t
  have t' : (P.filter (adj u)).card = (Q.filter (adj u)).card := by
    have : ((P.filter (adj u)).card : ℝ) = (Q.filter (adj u)).card := by linarith
    exact_mod_cast this
  have := split_card (adj := adj) hP u
  rw [← hQ] at this
  omega

end Moore57.Rules
