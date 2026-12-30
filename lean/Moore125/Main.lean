import Moore.Main
import Moore125.C25C5
import Moore125.NoTable
/-!
# C25⋊C5 on a Moore graph of degree 57

If this group of order 125 acts on the graph, no element except 1 fixes a point. This does not exclude the group.
The statement uses only Mathlib's definitions. The proof uses `native_decide` (see `Moore125/Run0.lean` to `Run7.lean`),
so it trusts Lean's compiler as well as Lean's kernel.
-/
namespace Moore57
open Finset

theorem isMoore_of {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 3250 57 0 1) : IsMoore G.Adj 57 := by
  have hcn : ∀ u v, Fintype.card (G.commonNeighbors u v) = (univ.filter fun a => G.Adj u a ∧ G.Adj v a).card := by
    intro u v; rw [Fintype.card_subtype]; congr 1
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

/-- **C25⋊C5 acts freely.** Let `G` be a graph on 3250 points, regular of degree 57, in which two different unjoined points have a
common neighbour. Let `a`, `b` be symmetries with `a^25 = 1`, `a^5 ≠ 1`, `b^5 = 1`, `b a b⁻¹ = a^6`; they generate a copy of C25⋊C5.
Then no element of that group except 1 fixes a point. -/
theorem C25C5_free {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 3250) (hreg : G.IsRegularOfDegree 57)
    (hdiam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ c, G.Adj u c ∧ G.Adj v c) (a b : G ≃g G)
    (a25 : a^25 = 1) (a5 : a^5 ≠ 1) (b5 : b^5 = 1) (rel : b*a*b⁻¹ = a^6) :
    ∀ g ∈ Subgroup.closure {a, b}, g ≠ 1 → ∀ v, g v ≠ v := by
  classical
  let φ : (G ≃g G) →* Equiv.Perm V := ⟨⟨fun g => g.toEquiv, rfl⟩, fun _ _ => rfl⟩
  have hφ : Function.Injective φ := fun g k e => by ext v; exact congrArg (fun f : Equiv.Perm V => f v) e
  have GG : Gen G.Adj (φ a) (φ b) := by
    refine ⟨fun u v => a.map_rel_iff, fun u v => b.map_rel_iff, ?_, ?_, ?_, ?_⟩
    · rw [← map_pow, a25, map_one]
    · rw [← map_pow]; intro e; exact a5 (hφ (e.trans (map_one φ).symm))
    · rw [← map_pow, b5, map_one]
    · rw [← map_inv, ← map_mul, ← map_mul, rel, map_pow]
  intro g hg h1 v
  refine GG.free (isMoore_of G (moore_isSRG G hcard hreg hdiam)) hcard noTable0 (g := φ g) ?_ (fun e => h1 (hφ (e.trans (map_one φ).symm))) v
  rw [GG.closure, show ({φ a, φ b} : Set (Equiv.Perm V)) = φ '' {a, b} by rw [Set.image_pair], ← MonoidHom.map_closure]
  exact Subgroup.mem_map_of_mem φ hg

end Moore57

#print axioms Moore57.C25C5_free
