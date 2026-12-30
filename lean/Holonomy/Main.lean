import Holonomy.Groups
import Holonomy.Branches
import Mathlib.GroupTheory.GroupAction.Primitive
open Finset MulAction Pointwise
namespace Holonomy

/-- a group containing a system moves any point to any other -/
theorem sys_transitive {g} (hg : Sys g) {H : Subgroup (Equiv.Perm (Fin 56))} (hH : ∀ i j, i ≠ j → g i j ∈ H) (x y : Fin 56) :
    ∃ s ∈ H, s x = y := by
  by_contra hno
  push Not at hno
  have h : (0 : Fin 57) ≠ 1 := by decide
  have := S_congr h hH (φ := fun s => if s x = y then (1:ℕ) else 0) (ψ := fun _ => 0) (fun s hs => if_neg (hno s hs))
  rw [S_one hg h, S_const h] at this
  exact absurd this (by decide)

/-- **The matchings generate a primitive group.** No outside result is assumed. -/
theorem sys_primitive {g} (hg : Sys g) {H : Subgroup (Equiv.Perm (Fin 56))} (hH : ∀ i j, i ≠ j → g i j ∈ H) :
    IsPreprimitive H (Fin 56) := by
  classical
  have tr : IsPretransitive H (Fin 56) := ⟨fun x y => by
    obtain ⟨s, hs, e⟩ := sys_transitive hg hH x y
    exact ⟨⟨s, hs⟩, e⟩⟩
  refine { tr with isTrivialBlock_of_isBlock := ?_ }
  intro B hB
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl Set.subsingleton_empty
  have hcard := hB.ncard_block_mul_ncard_orbit_eq hne
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  have hb0 : B.ncard ≠ 0 := by intro e; rw [e, zero_mul] at hcard; omega
  let ι := orbit H B
  have : Fintype ι := Fintype.ofFinite _
  have hι : Fintype.card ι = (orbit H B).ncard := by rw [← Nat.card_eq_fintype_card]; rfl
  let T : ι → Finset (Fin 56) := fun D => D.1.toFinset
  have hT : ∀ p q : ι, ((T p ∩ T q).card : ℚ) = if p = q then (B.ncard : ℚ) else 0 := by
    rintro ⟨_, s, rfl⟩ ⟨_, t, rfl⟩
    by_cases e : s • B = t • B
    · have pe : (⟨s • B, s, rfl⟩ : ι) = ⟨t • B, t, rfl⟩ := Subtype.ext e
      have c : (T ⟨t • B, t, rfl⟩).card = B.ncard := by
        change ((t • B).toFinset).card = _
        rw [← Set.ncard_eq_toFinset_card', Set.ncard_smul_set]
      rw [if_pos pe]
      change ((T ⟨s • B, s, rfl⟩ ∩ T ⟨t • B, t, rfl⟩).card : ℚ) = _
      rw [pe, inter_self, c]
    · have d : (s • B).toFinset ∩ (t • B).toFinset = ∅ := by
        rw [← Set.toFinset_inter, Set.toFinset_eq_empty]; exact Set.disjoint_iff_inter_eq_empty.1 (hB e)
      have ne : ¬ ((⟨s • B, s, rfl⟩ : ι) = ⟨t • B, t, rfl⟩) := fun h => e (congrArg Subtype.val h)
      have : T ⟨s • B, s, rfl⟩ ∩ T ⟨t • B, t, rfl⟩ = ∅ := d
      rw [if_neg ne, this]; simp
  have hbq : (B.ncard : ℚ) ≠ 0 := by exact_mod_cast hb0
  have m5 := family T (B.ncard : ℚ) 0 hbq hT (by
      rw [hι, mul_zero, sub_zero, sub_zero, pow_two, mul_div_assoc, div_self hbq, mul_one]; exact_mod_cast hcard)
    (fun s hs D => ⟨⟨(⟨s, hs⟩ : H) • D.1, by
      obtain ⟨_, t, rfl⟩ := D
      exact ⟨⟨s, hs⟩ * t, mul_smul _ _ _⟩⟩, by
      ext x; simp only [T, mem_map, Set.mem_toFinset, Set.mem_smul_set]; rfl⟩) hg hH
  rw [hι] at m5
  have hdvd : (orbit H B).ncard ∣ 56 := ⟨B.ncard, by rw [mul_comm]; exact hcard.symm⟩
  have hm : (orbit H B).ncard = 1 ∨ (orbit H B).ncard = 56 := by
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    generalize (orbit H B).ncard = m at *
    clear hcard hι
    interval_cases m <;> revert m5 hdvd <;> decide
  rcases hm with e | e
  · right
    rw [e, mul_one] at hcard
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [hcard]; simp)
  · left
    rw [e] at hcard
    have : B.ncard = 1 := by omega
    obtain ⟨x, rfl⟩ := Set.ncard_eq_one.1 this
    exact Set.subsingleton_singleton

/-- the seven primitive groups of degree 56 other than A56 and S56, from the GAP library (numbers 1 to 7):
PSL(3,4), PSL(3,4).2_3, PSL(3,4).2_1, PSL(3,4).2_2, PSL(3,4).2^2, A8, S8 -/
def small : Fin 7 → Subgroup (Equiv.Perm (Fin 56)) :=
  ![Subgroup.closure {p1a, p1b}, Subgroup.closure {p2a, p2b}, Subgroup.closure {p3a, p3b}, Subgroup.closure {p4a, p4b},
    Subgroup.closure {p5a, p5b}, Subgroup.closure {p6a, p6b}, Subgroup.closure {p7a, p7b}]

/-- `H` is the group `K` after renaming the 56 points by `σ` -/
def SameUpToNames (H K : Subgroup (Equiv.Perm (Fin 56))) : Prop := ∃ σ : Equiv.Perm (Fin 56), ∀ s, s ∈ H ↔ σ⁻¹ * s * σ ∈ K

/-- **ASSUMPTION, not proved here.** The published list of primitive groups of degree 56 (GAP library PrimGrp; it rests on the
classification of finite simple groups): a primitive group on 56 points contains all even permutations or is one of the seven groups `small`. -/
def PrimitiveGroupsOfDegree56 : Prop :=
  ∀ H : Subgroup (Equiv.Perm (Fin 56)), IsPreprimitive H (Fin 56) → alternatingGroup (Fin 56) ≤ H ∨ ∃ i, SameUpToNames H (small i)

theorem sys_groups (list : PrimitiveGroupsOfDegree56) {g} (hg : Sys g) {H : Subgroup (Equiv.Perm (Fin 56))}
    (hH : ∀ i j, i ≠ j → g i j ∈ H) : alternatingGroup (Fin 56) ≤ H ∨ SameUpToNames H (small 3) ∨ SameUpToNames H (small 4) := by
  rcases list H (sys_primitive hg hH) with h | ⟨i, σ, hσ⟩
  · exact Or.inl h
  right
  have hc := hg.conj σ
  have hK : ∀ a b, a ≠ b → σ⁻¹ * g a b * σ ∈ small i := fun a b h => (hσ _).1 (hH a b h)
  fin_cases i
  · exact (no1 hc hK).elim
  · exact (no2 hc hK).elim
  · exact (no3 hc hK).elim
  · exact Or.inl ⟨σ, hσ⟩
  · exact Or.inr ⟨σ, hσ⟩
  · exact (no6 hc hK).elim
  · exact (no7 hc hK).elim

section graph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {v0 : V} {a : Fin 57 → V} {l : Fin 57 → Fin 56 → V} {p : Fin 57 → Fin 57 → Equiv.Perm (Fin 56)}

/-- **Theorem 1 (nothing assumed).** In a Moore graph of degree 57, around any point and for any labelling of the branches,
the matchings between the branches generate a primitive group of permutations of 56 points. -/
theorem loopGroup_primitive (h : IsMoore57 G) (b : Branches G v0 a l) (hp : IsMatching G l p) :
    IsPreprimitive (loopGroup p) (Fin 56) :=
  sys_primitive (loop_sys (matching_sys h b hp)) fun i j hij => Subgroup.subset_closure ⟨i, j, hij, rfl⟩

/-- **Theorem 2 (assumes the published list `PrimitiveGroupsOfDegree56`).** That group contains all even permutations, or is
PSL(3,4).2_2 (`small 3`) or PSL(3,4).2^2 (`small 4`) up to names. -/
theorem loopGroup_groups (list : PrimitiveGroupsOfDegree56) (h : IsMoore57 G) (b : Branches G v0 a l) (hp : IsMatching G l p) :
    alternatingGroup (Fin 56) ≤ loopGroup p ∨ SameUpToNames (loopGroup p) (small 3) ∨ SameUpToNames (loopGroup p) (small 4) :=
  sys_groups list (loop_sys (matching_sys h b hp)) fun i j hij => Subgroup.subset_closure ⟨i, j, hij, rfl⟩

/-- labels and matchings always exist, so the two theorems are not empty statements about the graph -/
theorem exists_setup (h : IsMoore57 G) (v0 : V) : ∃ a l p, Branches G v0 a l ∧ IsMatching G l p := by
  obtain ⟨a, l, b⟩ := exists_branches h v0
  obtain ⟨p, hp⟩ := exists_matching h b
  exact ⟨a, l, p, b, hp⟩

/-- **Corollary (nothing assumed).** The closed walks never all lie in a group in which only the identity fixes a point. -/
theorem not_in_group_of_derangements (h : IsMoore57 G) (b : Branches G v0 a l) (hp : IsMatching G l p)
    (H : Subgroup (Equiv.Perm (Fin 56))) (hfree : ∀ s ∈ H, ∀ x, s x = x → s = 1) : ¬ ∀ i j, i ≠ j → loop p i j ∈ H := by
  intro hH
  have prim := sys_primitive (loop_sys (matching_sys h b hp)) hH
  have hstab : stabilizer H (0 : Fin 56) = ⊥ := by
    rw [eq_bot_iff]; intro s hs
    exact Subtype.ext (hfree s.1 s.2 0 hs)
  have hco := (isCoatom_stabilizer_iff_preprimitive H (0 : Fin 56)).2 prim
  rw [hstab] at hco
  have hcard : Nat.card H = 56 := by
    have h1 := index_stabilizer_of_transitive H (0 : Fin 56)
    rw [hstab, Subgroup.index_bot] at h1; simpa using h1
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 7 (by rw [hcard]; norm_num)
  have hz : Subgroup.zpowers x = ⊤ := by
    refine hco.2 _ (bot_lt_iff_ne_bot.2 fun e => ?_)
    rw [Subgroup.zpowers_eq_bot] at e; rw [e, orderOf_one] at hx; omega
  have := Nat.card_zpowers x
  rw [hz, hx, Subgroup.card_top, hcard] at this
  omega
end graph
#print axioms loopGroup_primitive
#print axioms loopGroup_groups
#print axioms not_in_group_of_derangements
#print axioms exists_setup
end Holonomy
