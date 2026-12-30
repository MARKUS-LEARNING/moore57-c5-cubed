import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Algebra.Order.Group.End
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic
open Finset

namespace Holonomy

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
end Holonomy
