import Rules.JoinGap
import Rules.Branches
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
/-!
# Two rules for every Moore graph of degree 57, with no symmetry assumed

The statements use only Mathlib's definitions.
-/
namespace Moore57
open Finset Rules

section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem Rules.isMoore (hcard : Fintype.card V = 3250) (hreg : G.IsRegularOfDegree 57)
    (hdiam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ c, G.Adj u c ∧ G.Adj v c) : Ab.IsMoore G.Adj 57 := by
  have srg := Ab.moore_isSRG G hcard hreg hdiam
  refine ⟨fun _ _ a => a.symm, fun u => G.irrefl, fun u => ?_, fun u v c huv huc hvc => ?_, fun u v ne na => ?_⟩
  · rw [← hreg u, ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w; simp
  · have := srg.of_adj u v huv
    rw [Fintype.card_eq_zero_iff] at this
    exact this.false ⟨c, huc, hvc⟩
  · have := srg.of_not_adj ne na
    obtain ⟨⟨c, hc⟩, hu⟩ := Fintype.card_eq_one_iff.1 this
    exact ⟨c, hc, fun c' h1 h2 => congrArg Subtype.val (hu ⟨c', h1, h2⟩)⟩

/-- **The join rule.** In a Moore graph of degree 57 let `F` and `K` be disjoint sets of 50 points, each of inner degree 7
(Hoffman-Singleton graphs). The number of joins between `F` and `K` is 0 or at least 4. -/
theorem joins_zero_or_at_least_four (hcard : Fintype.card V = 3250) (hreg : G.IsRegularOfDegree 57)
    (hdiam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ c, G.Adj u c ∧ G.Adj v c) (F K : Finset V)
    (hF : F.card = 50) (hK : K.card = 50) (hd : Disjoint F K)
    (rF : ∀ u ∈ F, (F.filter (G.Adj u)).card = 7) (rK : ∀ u ∈ K, (K.filter (G.Adj u)).card = 7) :
    ∑ u ∈ F, (K.filter (G.Adj u)).card = 0 ∨ 4 ≤ ∑ u ∈ F, (K.filter (G.Adj u)).card :=
  joins_zero_or_four (Rules.isMoore G hcard hreg hdiam) F K hF hK hd rF rK

/-- **The 9-branch rule.** Let `r` be a point of a Moore graph of degree 57 and `N` a set of 9 neighbours of `r`.
The graph on the points other than `r` that are joined to a point of `N` is connected and cannot be coloured with two colours. -/
theorem nine_branches (hcard : Fintype.card V = 3250) (hreg : G.IsRegularOfDegree 57)
    (hdiam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ c, G.Adj u c ∧ G.Adj v c) (r : V) (N : Finset V)
    (hN : ∀ b ∈ N, G.Adj r b) (h9 : N.card = 9) :
    (G.induce {u | u ≠ r ∧ ∃ b ∈ N, G.Adj b u}).Connected ∧
      ¬ (G.induce {u | u ≠ r ∧ ∃ b ∈ N, G.Adj b u}).Colorable 2 := by
  classical
  have h := Rules.isMoore G hcard hreg hdiam
  have mem : ∀ u, u ∈ S G.Adj r N ↔ u ∈ {u | u ≠ r ∧ ∃ b ∈ N, G.Adj b u} := fun u => by simp [S]
  set B := {u | u ≠ r ∧ ∃ b ∈ N, G.Adj b u} with hB
  constructor
  · obtain ⟨b, hb⟩ : N.Nonempty := card_pos.1 (by omega)
    obtain ⟨u, hu, hur⟩ : ∃ u ∈ univ.filter (G.Adj b), u ≠ r := exists_mem_ne (by rw [h.deg]; norm_num) r
    let p : B := ⟨u, hur, b, hb, (mem_filter.1 hu).2⟩
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨p, fun q => ?_⟩
    by_contra hq
    let P : Finset V := univ.filter fun u => ∃ hu : u ∈ B, (G.induce B).Reachable p ⟨u, hu⟩
    obtain ⟨x, hx, y, hy, a⟩ := nine_connected h hcard r N hN h9 P
      (fun u hu => (mem u).2 (mem_filter.1 hu).2.1)
      ⟨p, mem_filter.2 ⟨mem_univ _, p.2, SimpleGraph.Reachable.refl _⟩⟩
      ⟨q, mem_sdiff.2 ⟨(mem _).2 q.2, fun k => hq (mem_filter.1 k).2.2⟩⟩
    obtain ⟨hxB, rx⟩ := (mem_filter.1 hx).2
    have hyB := (mem y).1 (mem_sdiff.1 hy).1
    have a' : (G.induce B).Adj ⟨x, hxB⟩ ⟨y, hyB⟩ := a
    exact (mem_sdiff.1 hy).2 (mem_filter.2 ⟨mem_univ _, hyB, rx.trans a'.reachable⟩)
  · rintro ⟨c⟩
    let P : Finset V := univ.filter fun u => ∃ hu : u ∈ B, c ⟨u, hu⟩ = 0
    rcases nine_not_two_colourable h r N hN h9 P (fun u hu => (mem u).2 (mem_filter.1 hu).2.1) with
      ⟨x, hx, y, hy, a⟩ | ⟨x, hx, y, hy, a⟩
    · obtain ⟨hxB, cx⟩ := (mem_filter.1 hx).2
      obtain ⟨hyB, cy⟩ := (mem_filter.1 hy).2
      have a' : (G.induce B).Adj ⟨x, hxB⟩ ⟨y, hyB⟩ := a
      exact c.valid a' (cx.trans cy.symm)
    · have hxB := (mem x).1 (mem_sdiff.1 hx).1
      have hyB := (mem y).1 (mem_sdiff.1 hy).1
      have a' : (G.induce B).Adj ⟨x, hxB⟩ ⟨y, hyB⟩ := a
      have cx : c ⟨x, hxB⟩ ≠ 0 := fun k => (mem_sdiff.1 hx).2 (mem_filter.2 ⟨mem_univ _, hxB, k⟩)
      have cy : c ⟨y, hyB⟩ ≠ 0 := fun k => (mem_sdiff.1 hy).2 (mem_filter.2 ⟨mem_univ _, hyB, k⟩)
      exact c.valid a' (by omega)

end
end Moore57

#print axioms Moore57.joins_zero_or_at_least_four
#print axioms Moore57.nine_branches
