import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Algebra.Order.Group.End
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic
/-!
# Facts about Moore graphs that do not involve a group
-/
namespace Moore57.Ab
open Finset Matrix

/-- A graph of degree `k` and diameter 2 without triangles or 4-cycles. -/
structure IsMoore {W : Type*} [Fintype W] [DecidableEq W] (adj : W → W → Prop) [DecidableRel adj] (k : ℕ) : Prop where
  symm : ∀ u v, adj u v → adj v u
  irr : ∀ u, ¬ adj u u
  deg : ∀ u, (univ.filter (adj u)).card = k
  tri : ∀ u v c, adj u v → adj u c → ¬ adj v c
  uniq : ∀ u v, u ≠ v → ¬ adj u v → ∃ c, (adj u c ∧ adj v c) ∧ ∀ c', adj u c' → adj v c' → c' = c

section
variable {W : Type*} [Fintype W] [DecidableEq W] {adj : W → W → Prop} [DecidableRel adj] {k : ℕ}
variable (R : Type*) [CommRing R]
def Adj (adj : W → W → Prop) [DecidableRel adj] : Matrix W W R := of fun u v => if adj u v then 1 else 0
def J (W : Type*) : Matrix W W R := of fun _ _ => 1

variable {R}

theorem adj_sq (h : IsMoore adj k) : Adj R adj * Adj R adj = ((k:R) - 1) • (1 : Matrix W W R) + J R W - Adj R adj := by
  ext u v
  have e : (Adj R adj * Adj R adj) u v = ((univ.filter fun c => adj u c ∧ adj c v).card : R) := by
    simp only [Matrix.mul_apply, Adj, of_apply, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun c _ => ?_
    by_cases h1 : adj u c <;> by_cases h2 : adj c v <;> simp [h1, h2]
  rw [e]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, J, Adj, of_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    have : (univ.filter fun c => adj u c ∧ adj c u) = univ.filter (adj u) := by
      ext c; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.1, fun h' => ⟨h', h.symm _ _ h'⟩⟩
    rw [this, h.deg]; simp [h.irr]
  · by_cases ha : adj u v
    · have : (univ.filter fun c => adj u c ∧ adj c v) = ∅ := by
        ext c; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨h1, h2⟩; exact h.tri u v c ha h1 (h.symm _ _ h2)
      rw [this]; simp [huv, ha]
    · obtain ⟨c, hc, hu⟩ := h.uniq u v huv ha
      have : (univ.filter fun c => adj u c ∧ adj c v) = {c} := by
        ext c'; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact hu _ h1 (h.symm _ _ h2)
        · rintro rfl; exact ⟨hc.1, h.symm _ _ hc.2⟩
      rw [this]; simp [huv, ha]

theorem adj_J (h : IsMoore adj k) : Adj R adj * J R W = (k:R) • J R W := by
  ext u v
  simp only [Matrix.mul_apply, Adj, J, of_apply, mul_one, Matrix.smul_apply, smul_eq_mul, sum_boole]
  rw [h.deg]

theorem J_adj (h : IsMoore adj k) : J R W * Adj R adj = (k:R) • J R W := by
  ext u v
  simp only [Matrix.mul_apply, Adj, J, of_apply, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul, sum_boole]
  have : (univ.filter fun c => adj c v) = univ.filter (adj v) := by
    ext c; simp only [mem_filter, mem_univ, true_and]; exact ⟨h.symm _ _, h.symm _ _⟩
  rw [this, h.deg]

theorem J_J : J R W * J R W = (Fintype.card W : R) • J R W := by
  ext u v; simp [Matrix.mul_apply, J]

theorem trace_J : (J R W).trace = Fintype.card W := by simp [Matrix.trace, J]
end

/-- the trace of an idempotent rational matrix is a natural number -/
theorem trace_idem {W : Type*} [Fintype W] [DecidableEq W] (E : Matrix W W ℚ) (h : E * E = E) :
    ∃ r : ℕ, E.trace = r := by
  have : IsIdempotentElem (Matrix.toLin' E) := by
    change _ * _ = _
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  refine ⟨Module.finrank ℚ (LinearMap.range (Matrix.toLin' E)), ?_⟩
  · rw [← Matrix.trace_toLin'_eq E, (LinearMap.IsIdempotentElem.isProj_range _ this).trace]

section
variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- number of neighbours of `u` in `F` -/
def dg (adj : V → V → Prop) [DecidableRel adj] (F : Finset V) (u : V) : ℕ := (F.filter (adj u)).card

/-- `F` contains the common neighbours of its points -/
def Closed (adj : V → V → Prop) (F : Finset V) : Prop :=
  ∀ u ∈ F, ∀ w ∈ F, u ≠ w → ∀ c, adj u c → adj w c → c ∈ F

theorem no4 {k} (h : IsMoore adj k) {u v a b : V} (huv : u ≠ v) (h1 : adj u a) (h2 : adj v a) (h3 : adj u b) (h4 : adj v b) : a = b := by
  by_cases e : adj u v
  · exact absurd h2 (h.tri u v a e h1)
  · obtain ⟨c, -, hc⟩ := h.uniq u v huv e
    rw [hc a h1 h2, hc b h3 h4]

/-- a point outside a closed set has at most one neighbour in it -/
theorem outside {k} (h : IsMoore adj k) {F : Finset V} (hF : Closed adj F) {v : V} (hv : v ∉ F) {a b : V} (ha : a ∈ F) (hb : b ∈ F)
    (h1 : adj v a) (h2 : adj v b) : a = b := by
  by_contra hne
  exact hv (hF a ha b hb hne v (h.symm _ _ h1) (h.symm _ _ h2))

theorem common_card {k} (h : IsMoore adj k) {F : Finset V} (hF : Closed adj F) {u b : V} (hu : u ∈ F) (hb : b ∈ F) :
    ((F.filter fun a => adj u a ∧ adj a b).card : ℤ) = (if b = u then (dg adj F u : ℤ) - 1 else 0) + 1 - (if adj u b then 1 else 0) := by
  by_cases e : b = u
  · subst e
    have : (F.filter fun a => adj b a ∧ adj a b) = F.filter (adj b) := by
      ext a; simp only [mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h' => ⟨h'.1, h'.2, h.symm _ _ h'.2⟩⟩
    rw [this]; simp [dg, h.irr]
  · by_cases ha : adj u b
    · have : (F.filter fun a => adj u a ∧ adj a b) = ∅ := by
        ext a; simp only [mem_filter, notMem_empty, iff_false]
        rintro ⟨-, h1, h2⟩; exact h.tri u b a ha h1 (h.symm _ _ h2)
      rw [this]; simp [e, ha]
    · obtain ⟨c, hc, hc'⟩ := h.uniq u b (Ne.symm e) ha
      have : (F.filter fun a => adj u a ∧ adj a b) = {c} := by
        ext a; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨-, h1, h2⟩; exact hc' a h1 (h.symm _ _ h2)
        · rintro rfl; exact ⟨hF u hu b hb (Ne.symm e) a hc.1 hc.2, hc.1, h.symm _ _ hc.2⟩
      rw [this]; simp [e, ha]

theorem walk {k} (h : IsMoore adj k) {F : Finset V} (hF : Closed adj F) {u : V} (hu : u ∈ F) (g : V → ℤ) :
    ∑ a ∈ F.filter (adj u), ∑ b ∈ F.filter (adj a), g b
      = ((dg adj F u : ℤ) - 1) * g u + ∑ b ∈ F, g b - ∑ b ∈ F.filter (adj u), g b := by
  have e1 : ∑ a ∈ F.filter (adj u), ∑ b ∈ F.filter (adj a), g b
      = ∑ b ∈ F, ((F.filter fun a => adj u a ∧ adj a b).card : ℤ) * g b := by
    simp only [sum_filter, card_filter]
    push_cast
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : adj u a
    · simp only [h1, if_true, true_and]
      simp [ite_mul]
    · simp [h1]
  rw [e1, sum_congr rfl fun b hb => by rw [common_card h hF hu hb]]
  simp only [sub_mul, add_mul, one_mul, ite_mul, zero_mul, sum_sub_distrib, sum_add_distrib]
  rw [sum_ite_eq' F u, if_pos hu, ← sum_filter]

end

/-- A Moore graph of degree 57 and diameter 2 (57-regular, 57²+1 = 3250 points, any two unjoined points have
a common neighbour) is strongly regular with parameters (3250, 57, 0, 1). -/
theorem moore_isSRG {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 3250) (hreg : G.IsRegularOfDegree 57)
    (hdiam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ c, G.Adj u c ∧ G.Adj v c) : G.IsSRGWith 3250 57 0 1 := by
  have hdeg : ∀ u, (univ.filter (G.Adj u)).card = 57 := by
    intro u; rw [← hreg u, ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w; simp
  let c : V → V → ℕ := fun u v => (univ.filter fun a => G.Adj u a ∧ G.Adj v a).card
  have hsum : ∀ u, ∑ v, c u v = 57 * 57 := by
    intro u
    simp only [c, card_filter]
    rw [sum_comm]
    have : ∀ a, ∑ v, (if G.Adj u a ∧ G.Adj v a then 1 else 0) = if G.Adj u a then 57 else 0 := by
      intro a
      split_ifs with h
      · simp only [h, true_and]
        rw [← hdeg a, card_filter]
        exact sum_congr rfl fun v _ => by simp only [G.adj_comm]
      · simp [h]
    rw [sum_congr rfl fun a _ => this a, ← sum_filter, sum_const, hdeg]; rfl
  have key : ∀ u v, u ≠ v → c u v = if G.Adj u v then 0 else 1 := by
    intro u
    have hlow : ∀ v ∈ (univ : Finset V), ((if v = u then 57 else 0) + if G.Adj u v ∨ v = u then 0 else 1) ≤ c u v := by
      intro v _
      by_cases hv : v = u
      · subst hv; simp [c, hdeg]
      · by_cases ha : G.Adj u v
        · simp [hv, ha]
        · obtain ⟨a, h1, h2⟩ := hdiam u v (Ne.symm hv) ha
          simp only [hv, ha, or_self, if_false, zero_add]
          exact card_pos.2 ⟨a, by simp [h1, h2]⟩
    have htot : ∑ v, ((if v = u then 57 else 0) + if G.Adj u v ∨ v = u then 0 else 1) = ∑ v, c u v := by
      rw [hsum, sum_add_distrib]
      have h1 : ∑ v, (if G.Adj u v ∨ v = u then 0 else 1) + ∑ v, ((if G.Adj u v then 1 else 0) + if v = u then 1 else 0) = 3250 := by
        rw [← sum_add_distrib, ← hcard, ← card_univ, card_eq_sum_ones]
        refine sum_congr rfl fun v _ => ?_
        by_cases hv : v = u
        · subst hv; simp
        · by_cases ha : G.Adj u v <;> simp [hv, ha]
      rw [sum_add_distrib, ← card_filter, hdeg] at h1
      simp only [sum_ite_eq', mem_univ, if_true] at h1 ⊢
      omega
    intro v hv
    have := (sum_eq_sum_iff_of_le hlow).1 htot v (mem_univ _)
    rw [← this]
    by_cases ha : G.Adj u v <;> simp [ha, Ne.symm hv]
  have hcn : ∀ u v, Fintype.card (G.commonNeighbors u v) = c u v := by
    intro u v
    rw [Fintype.card_subtype]
    congr 1; 
  refine ⟨hcard, hreg, fun u v h => ?_, fun u v hne h => ?_⟩
  · rw [hcn, key u v h.ne, if_pos h]
  · rw [hcn, key u v hne, if_neg h]

end Moore57.Ab
