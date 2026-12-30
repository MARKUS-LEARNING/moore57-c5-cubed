import Moore.CaseE
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Algebra.Order.Group.End
import Mathlib.Algebra.Group.Subgroup.Basic
/-!
# C5×C5×C5 is not a group of symmetries of a Moore graph of degree 57

The statements below use only Mathlib's own definitions: simple graphs, graph isomorphisms `G ≃g G`,
strongly regular graphs, and the group `Multiplicative (ZMod 5 × ZMod 5 × ZMod 5)`, which is C5×C5×C5.
-/
set_option linter.all false
set_option linter.deprecated false
open Finset

namespace Moore57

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

/-- **Main theorem.** No injective homomorphism from C5×C5×C5 to the symmetry group of a strongly regular graph
with parameters (3250, 57, 0, 1), that is, of a Moore graph of degree 57. -/
theorem no_C5_cubed {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 3250 57 0 1) (φ : Multiplicative (ZMod 5 × ZMod 5 × ZMod 5) →* (G ≃g G)) :
    ¬ Function.Injective φ := by
  intro hφ
  have hcn : ∀ u v, Fintype.card (G.commonNeighbors u v) = (univ.filter fun a => G.Adj u a ∧ G.Adj v a).card := by
    intro u v; rw [Fintype.card_subtype]; congr 1
  have hm : IsMoore G.Adj 57 := by
    refine ⟨fun u v h => h.symm, fun u => G.loopless.irrefl u, fun u => ?_, fun u v c h1 h2 h3 => ?_, fun u v hne hna => ?_⟩
    · rw [← hG.regular u, ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w; simp
    · have := hG.of_adj u v h1
      rw [hcn, card_eq_zero] at this
      have hc : c ∈ univ.filter fun a => G.Adj u a ∧ G.Adj v a := by simp [h2, h3]
      rw [this] at hc; exact notMem_empty _ hc
    · have := hG.of_not_adj hne hna
      rw [hcn, card_eq_one] at this
      obtain ⟨c, hc⟩ := this
      have hm : ∀ a, (G.Adj u a ∧ G.Adj v a) ↔ a = c := by
        intro a
        have : a ∈ (univ.filter fun a => G.Adj u a ∧ G.Adj v a) ↔ a ∈ ({c} : Finset V) := by rw [hc]
        simpa using this
      exact ⟨c, (hm c).2 rfl, fun c' h1 h2 => (hm c').1 ⟨h1, h2⟩⟩
  let s : T → V → V := fun x v => φ (Multiplicative.ofAdd x) v
  have ha : IsAct G.Adj s := by
    refine ⟨fun v => ?_, fun x y v => ?_, fun x u v => ?_⟩
    · change φ (Multiplicative.ofAdd 0) v = v; rw [ofAdd_zero, map_one]; rfl
    · change φ (Multiplicative.ofAdd (x+y)) v = _; rw [ofAdd_add, map_mul]; rfl
    · exact (φ (Multiplicative.ofAdd x)).map_rel_iff
  refine no_sys (adj := G.Adj) (s := s) ⟨hm, ha, hG.card, fun x hx => ?_⟩
  by_contra hall
  push Not at hall
  apply hx
  have : φ (Multiplicative.ofAdd x) = φ 1 := by
    rw [map_one]; ext v; exact hall v
  exact Multiplicative.ofAdd.injective ((hφ this).trans ofAdd_zero.symm)

/-- The same for subgroups: the symmetry group of a Moore graph of degree 57 and diameter 2 has no subgroup
isomorphic to C5×C5×C5. -/
theorem no_C5_cubed_subgroup {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 3250) (hreg : G.IsRegularOfDegree 57)
    (hdiam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ c, G.Adj u c ∧ G.Adj v c) (H : Subgroup (G ≃g G)) :
    IsEmpty (H ≃* Multiplicative (ZMod 5 × ZMod 5 × ZMod 5)) := by
  classical
  refine ⟨fun e => no_C5_cubed G (moore_isSRG G hcard hreg hdiam) (H.subtype.comp e.symm.toMonoidHom) ?_⟩
  exact H.subtype_injective.comp e.symm.injective
end Moore57

#print axioms Moore57.no_C5_cubed
#print axioms Moore57.no_C5_cubed_subgroup
