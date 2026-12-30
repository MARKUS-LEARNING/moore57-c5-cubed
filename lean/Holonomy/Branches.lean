import Holonomy.Graph
import Holonomy.System
open Finset
namespace Holonomy
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- a Moore graph of degree 57 and diameter 2 -/
structure IsMoore57 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  card : Fintype.card V = 3250
  reg : G.IsRegularOfDegree 57
  diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ c, G.Adj u c ∧ G.Adj v c

/-- `a` lists the 57 neighbours of `v0`; `l i` labels the other 56 neighbours of `a i` (branch `i`). -/
structure Branches (G : SimpleGraph V) (v0 : V) (a : Fin 57 → V) (l : Fin 57 → Fin 56 → V) : Prop where
  a_inj : Function.Injective a
  a_adj : ∀ i, G.Adj v0 (a i)
  l_inj : ∀ i, Function.Injective (l i)
  l_adj : ∀ i x, G.Adj (a i) (l i x)
  l_ne : ∀ i x, l i x ≠ v0

/-- `p i j` is the perfect matching between branch `i` and branch `j` -/
def IsMatching (G : SimpleGraph V) (l : Fin 57 → Fin 56 → V) (p : Fin 57 → Fin 57 → Equiv.Perm (Fin 56)) : Prop :=
  ∀ i j, i ≠ j → ∀ x y, G.Adj (l i x) (l j y) ↔ p i j x = y

theorem no_tri (h : IsMoore57 G) {u v w : V} (h1 : G.Adj u v) (h2 : G.Adj u w) (h3 : G.Adj v w) : False := by
  have := (moore_isSRG G h.card h.reg h.diam).of_adj u v h1
  rw [Fintype.card_eq_zero_iff] at this
  exact this.false ⟨w, h2, h3⟩

theorem uniq (h : IsMoore57 G) {u v c d : V} (hne : u ≠ v) (h1 : G.Adj u c) (h2 : G.Adj v c) (h3 : G.Adj u d) (h4 : G.Adj v d) : c = d := by
  have hn : ¬ G.Adj u v := fun e => no_tri h e h1 h2
  have := (moore_isSRG G h.card h.reg h.diam).of_not_adj hne hn
  rw [Fintype.card_eq_one_iff] at this
  obtain ⟨z, hz⟩ := this
  exact congrArg Subtype.val ((hz ⟨c, h1, h2⟩).trans (hz ⟨d, h3, h4⟩).symm)

theorem nbr_card (h : IsMoore57 G) (v : V) : (G.neighborFinset v).card = 57 := by
  rw [SimpleGraph.card_neighborFinset_eq_degree]; exact h.reg v

/-- branches can be labelled around every point -/
theorem exists_branches (h : IsMoore57 G) (v0 : V) : ∃ a l, Branches G v0 a l := by
  have e : ((G.neighborFinset v0)).card = Fintype.card (Fin 57) := by rw [nbr_card h]; simp
  let f := (Finset.equivFinOfCardEq (nbr_card h v0)).symm
  have hadj : ∀ i, G.Adj v0 (f i) := fun i => by have := (f i).2; rwa [SimpleGraph.mem_neighborFinset] at this
  have c2 : ∀ i, ((G.neighborFinset (f i : V)).erase v0).card = 56 := fun i => by
    rw [card_erase_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact (hadj i).symm), nbr_card h]
  let q := fun i => (Finset.equivFinOfCardEq (c2 i)).symm
  refine ⟨fun i => f i, fun i x => q i x, fun i j hij => f.injective (Subtype.ext hij), hadj,
    fun i x y hxy => (q i).injective (Subtype.ext hxy), fun i x => ?_, fun i x => ?_⟩
  · have := mem_of_mem_erase (q i x).2; rwa [SimpleGraph.mem_neighborFinset] at this
  · exact ne_of_mem_erase (q i x).2

section
variable {v0 : V} {a : Fin 57 → V} {l : Fin 57 → Fin 56 → V}

theorem cover (h : IsMoore57 G) (b : Branches G v0 a l) (i : Fin 57) {w : V} (hw : G.Adj (a i) w) (h0 : w ≠ v0) : ∃ x, l i x = w := by
  have hsub : univ.image (l i) ⊆ (G.neighborFinset (a i)).erase v0 := by
    intro z hz
    obtain ⟨x, -, rfl⟩ := mem_image.1 hz
    exact mem_erase.2 ⟨b.l_ne i x, by rw [SimpleGraph.mem_neighborFinset]; exact b.l_adj i x⟩
  have := eq_of_subset_of_card_le hsub (by
    rw [card_erase_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact (b.a_adj i).symm), nbr_card h, card_image_of_injective _ (b.l_inj i)]; simp)
  have hm : w ∈ univ.image (l i) := by
    rw [this]; exact mem_erase.2 ⟨h0, by rw [SimpleGraph.mem_neighborFinset]; exact hw⟩
  obtain ⟨x, -, hx⟩ := mem_image.1 hm
  exact ⟨x, hx⟩

theorem cover_a (h : IsMoore57 G) (b : Branches G v0 a l) {w : V} (hw : G.Adj v0 w) : ∃ i, a i = w := by
  have hsub : univ.image a ⊆ G.neighborFinset v0 := by
    intro z hz
    obtain ⟨x, -, rfl⟩ := mem_image.1 hz
    rw [SimpleGraph.mem_neighborFinset]; exact b.a_adj x
  have := eq_of_subset_of_card_le hsub (by rw [nbr_card h, card_image_of_injective _ b.a_inj]; simp)
  have hm : w ∈ univ.image a := by rw [this, SimpleGraph.mem_neighborFinset]; exact hw
  obtain ⟨x, -, hx⟩ := mem_image.1 hm
  exact ⟨x, hx⟩

theorem not_adj0 (h : IsMoore57 G) (b : Branches G v0 a l) (i x) : ¬ G.Adj v0 (l i x) :=
  fun e => no_tri h (b.a_adj i) e (b.l_adj i x)

/-- a point of branch `i` is joined to `a k` only for `k = i` -/
theorem branch_eq (h : IsMoore57 G) (b : Branches G v0 a l) {i k x} (e : G.Adj (a k) (l i x)) : k = i := by
  by_contra hne
  exact b.l_ne i x (uniq h (fun e' => hne (b.a_inj e')) e (b.l_adj i x) (b.a_adj k).symm (b.a_adj i).symm)

theorem step (h : IsMoore57 G) (b : Branches G v0 a l) {i j} (hij : i ≠ j) (x) : ∃ y, G.Adj (l i x) (l j y) := by
  have hna : ¬ G.Adj (l i x) (a j) := fun e => hij (branch_eq h b e.symm).symm
  have hne : l i x ≠ a j := fun e => not_adj0 h b i x (e ▸ b.a_adj j)
  obtain ⟨c, h1, h2⟩ := h.diam _ _ hne hna
  obtain ⟨y, rfl⟩ := cover h b j h2 (fun e => not_adj0 h b i x (e ▸ h1.symm))
  exact ⟨y, h1⟩

theorem step_uniq (h : IsMoore57 G) (b : Branches G v0 a l) {i j x y z} (hij : i ≠ j) (h1 : G.Adj (l i x) (l j y)) (h2 : G.Adj (l i x) (l j z)) : y = z :=
  b.l_inj j (uniq h (u := l i x) (v := a j) (fun e => not_adj0 h b i x (e ▸ b.a_adj j)) h1 (b.l_adj j y) h2 (b.l_adj j z))

/-- the edges between two branches form a perfect matching -/
theorem exists_matching (h : IsMoore57 G) (b : Branches G v0 a l) : ∃ p, IsMatching G l p := by
  choose f hf using fun (i j : Fin 57) (hij : i ≠ j) (x : Fin 56) => step h b hij x
  refine ⟨fun i j => if hij : i ≠ j then ⟨f i j hij, f j i hij.symm, fun x => ?_, fun x => ?_⟩ else 1, fun i j hij x y => ?_⟩
  · exact step_uniq h b hij.symm (hf j i hij.symm _) (hf i j hij x).symm
  · exact step_uniq h b hij (hf i j hij _) (hf j i hij.symm x).symm
  · simp only [dif_pos hij]
    exact ⟨fun e => step_uniq h b hij (hf i j hij x) e, fun e => e ▸ hf i j hij x⟩

variable {p : Fin 57 → Fin 57 → Equiv.Perm (Fin 56)}

theorem matching_sys (h : IsMoore57 G) (b : Branches G v0 a l) (hp : IsMatching G l p) : Sys p where
  inv i j hij := by
    ext x
    have : p j i x = (p i j)⁻¹ x := by
      rw [← hp j i hij.symm, SimpleGraph.adj_comm, hp i j hij]; exact (p i j).apply_symm_apply x
    rw [this]
  cnt i j hij x y := by
    have two : ∀ k, k ≠ i → k ≠ j → p k j (p i k x) = y → G.Adj (l i x) (l k (p i k x)) ∧ G.Adj (l j y) (l k (p i k x)) :=
      fun k h1 h2 e => ⟨(hp i k h1.symm _ _).2 rfl, ((hp k j h2 _ _).2 e).symm⟩
    by_cases e : p i j x = y
    · rw [if_pos e, sum_eq_zero, add_zero]
      intro k _
      split_ifs with h1 h2
      · obtain ⟨t1, t2⟩ := two k h1.1 h1.2 h2
        exact (no_tri h ((hp i j hij x y).2 e) t1 t2).elim
      · rfl
      · rfl
    · have hna : ¬ G.Adj (l i x) (l j y) := fun t => e ((hp i j hij x y).1 t)
      have hne : l i x ≠ l j y := fun t => hij (branch_eq h b (t ▸ b.l_adj i x))
      obtain ⟨c, c1, c2⟩ := h.diam _ _ hne hna
      have hc0 : v0 ≠ c := fun t => not_adj0 h b i x (t ▸ c1.symm)
      have hc1 : ¬ G.Adj v0 c := by
        intro t
        obtain ⟨k, rfl⟩ := cover_a h b t
        exact hij ((branch_eq h b c1.symm).symm.trans (branch_eq h b c2.symm))
      obtain ⟨d, d1, d2⟩ := h.diam _ _ hc0 hc1
      obtain ⟨k, rfl⟩ := cover_a h b d1
      obtain ⟨z, rfl⟩ := cover h b k d2.symm hc0.symm
      have hki : k ≠ i := by rintro rfl; exact no_tri h (b.l_adj k x) (b.l_adj k z) c1
      have hkj : k ≠ j := by rintro rfl; exact no_tri h (b.l_adj k y) (b.l_adj k z) c2
      have hz : p i k x = z := (hp i k hki.symm x z).1 c1
      rw [if_neg e, sum_eq_single k]
      · rw [if_pos ⟨hki, hkj⟩, hz, if_pos ((hp k j hkj z y).1 c2.symm)]
      · intro k' _ hk'
        split_ifs with h1 h2
        · obtain ⟨t1, t2⟩ := two k' h1.1 h1.2 h2
          have := uniq h hne c1 c2 t1 t2
          exact (hk' (branch_eq h b (this ▸ b.l_adj k z)).symm).elim
        · rfl
        · rfl
      · simp

/-- the closed walk: branch 0 → branch `i` → branch `j` → branch 0 -/
def loop (p : Fin 57 → Fin 57 → Equiv.Perm (Fin 56)) (i j : Fin 57) : Equiv.Perm (Fin 56) :=
  (if j = 0 then 1 else p j 0) * p i j * (if i = 0 then 1 else p 0 i)

/-- **The group of the matchings**: generated by all these closed walks. -/
def loopGroup (p : Fin 57 → Fin 57 → Equiv.Perm (Fin 56)) : Subgroup (Equiv.Perm (Fin 56)) :=
  Subgroup.closure {s | ∃ i j, i ≠ j ∧ s = loop p i j}

theorem loop_sys {p} (hp : Sys p) : Sys (loop p) := by
  let t : Fin 57 → Equiv.Perm (Fin 56) := fun i => if i = 0 then 1 else p 0 i
  have ht : ∀ j, (if j = 0 then 1 else p j 0) = (t j)⁻¹ := fun j => by
    by_cases h : j = 0
    · simp [t, h]
    · simp only [t, h, if_neg, not_false_eq_true]; exact hp.inv 0 j (Ne.symm h)
  have hl : ∀ i j, loop p i j = (t j)⁻¹ * p i j * t i := fun i j => by rw [loop, ht]
  refine ⟨fun i j hij => ?_, fun i j hij x y => ?_⟩
  · rw [hl, hl, hp.inv i j hij]; group
  · refine Eq.trans ?_ (hp.cnt i j hij (t i x) (t j y))
    have e : ∀ j z, ((t j)⁻¹ z = y) = (z = t j y) := fun j z => by rw [Equiv.Perm.inv_eq_iff_eq]
    have e2 : ∀ k z, t k ((t k)⁻¹ z) = z := fun k z => (t k).apply_symm_apply z
    simp only [hl, Equiv.Perm.mul_apply, e, e2]
end
end Holonomy
