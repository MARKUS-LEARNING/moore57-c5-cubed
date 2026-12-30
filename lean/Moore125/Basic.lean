import Moore.Fix
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.GroupAction.Quotient
/-! # Symmetries of order 5 of a degree 57 Moore graph, for any group -/
namespace Moore57
open Finset

/-- `g` is a symmetry of the graph -/
def Aut {V : Type*} (adj : V → V → Prop) (g : Equiv.Perm V) : Prop := ∀ u v, adj (g u) (g v) ↔ adj u v

section
variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

theorem Aut.one : Aut adj 1 := fun _ _ => Iff.rfl
theorem Aut.mul {g h : Equiv.Perm V} (hg : Aut adj g) (hh : Aut adj h) : Aut adj (g*h) := fun u v => by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg, hh]
theorem Aut.pow {g : Equiv.Perm V} (hg : Aut adj g) (n : ℕ) : Aut adj (g^n) := by
  induction n with
  | zero => exact Aut.one
  | succ n ih => rw [pow_succ]; exact ih.mul hg
theorem Aut.inv {g : Equiv.Perm V} (hg : Aut adj g) : Aut adj g⁻¹ := fun u v => by
  rw [← hg]; simp

/-- the fixed points of `g` -/
def fix (g : Equiv.Perm V) : Finset V := univ.filter fun v => g v = v
theorem mem_fix {g : Equiv.Perm V} {v : V} : v ∈ fix g ↔ g v = v := by simp [fix]

/-- moved points of an invariant set come in fives -/
theorem fix_mod {g : Equiv.Perm V} (h5 : g^5 = 1) (B : Finset V) (hB : ∀ v, g v ∈ B ↔ v ∈ B) :
    B.card % 5 = (B.filter fun v => g v = v).card % 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let f : Equiv.Perm {v // v ∈ B} := g.subtypePerm fun v => hB v
  have hf : f ^ (5^1) = 1 := by
    rw [pow_one, Equiv.Perm.subtypePerm_pow]; ext v; simp [h5]
  have := Equiv.Perm.card_fixedPoints_modEq (p := 5) (n := 1) (f := f) (by rw [← Equiv.Perm.coe_pow, hf]; rfl)
  rw [Fintype.card_coe] at this
  have e : Fintype.card (Function.fixedPoints f) = (B.filter fun v => g v = v).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x => ⟨x.1.1, mem_filter.2 ⟨x.1.2, congrArg Subtype.val x.2⟩⟩,
      fun x => ⟨⟨x.1, (mem_filter.1 x.2).1⟩, Subtype.ext (mem_filter.1 x.2).2⟩, fun x => rfl, fun x => rfl⟩
  rw [e] at this; exact this

theorem closed_fix {k} (h : IsMoore adj k) {g : Equiv.Perm V} (hg : Aut adj g) : Closed adj (fix g) := by
  intro u hu w hw hne c h1 h2
  rw [mem_fix] at *
  refine no4 h hne ?_ ?_ h1 h2
  · rw [← hu, hg]; exact h1
  · rw [← hw, hg]; exact h2

/-- **An order 5 symmetry fixes 0, 5 or 50 points**; in the last case they form a graph of degree 7. -/
theorem fix_size (h : IsMoore adj 57) (hV : Fintype.card V = 3250) {g : Equiv.Perm V} (hg : Aut adj g) (h5 : g^5 = 1) (h1 : g ≠ 1) :
    fix g = ∅ ∨ (fix g).card = 5 ∨ ((fix g).card = 50 ∧ ∀ u ∈ fix g, dg adj (fix g) u = 7) := by
  rcases (fix g).eq_empty_or_nonempty with e | hne
  · exact Or.inl e
  obtain ⟨d, hd, h2, h3⟩ := closed_size h hV (closed_fix h hg) hne (fun u hu => by
      have hu' := mem_fix.1 hu
      have := fix_mod h5 (univ.filter (adj u)) (fun v => by
        simp only [mem_filter, mem_univ, true_and]
        conv_lhs => rw [← hu']
        exact hg u v)
      rw [h.deg] at this
      rw [show dg adj (fix g) u = ((univ.filter (adj u)).filter fun v => g v = v).card from ?_, ← this]
      unfold dg; congr 1; ext v; simp only [mem_filter, mem_univ, true_and, mem_fix]; tauto)
    (fun e => h1 (by ext v; exact mem_fix.1 (e ▸ mem_univ v)))
  rcases hd with rfl | rfl
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨h2, h3⟩)

/-- a group acting freely on an invariant set: its order divides the size -/
theorem free_dvd (H : Subgroup (Equiv.Perm V)) (B : Finset V) (hB : ∀ g ∈ H, ∀ v ∈ B, g v ∈ B)
    (hfree : ∀ g ∈ H, ∀ v ∈ B, g v = v → g = 1) : Nat.card H ∣ B.card := by
  classical
  let act : MulAction H {v // v ∈ B} :=
    { smul := fun g v => ⟨g.1 v.1, hB g.1 g.2 v.1 v.2⟩
      one_smul := fun v => rfl
      mul_smul := fun g k v => rfl }
  have hst : ∀ v : {v // v ∈ B}, MulAction.stabilizer H v = ⊥ := by
    intro v; rw [eq_bot_iff]; intro g hg
    have : g.1 v.1 = v.1 := congrArg Subtype.val (MulAction.mem_stabilizer_iff.1 hg)
    exact Subgroup.mem_bot.2 (Subtype.ext (hfree g.1 g.2 v.1 v.2 this))
  have e := Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer H {v // v ∈ B})
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_sigma] at e
  rw [e]
  refine dvd_sum fun o _ => ?_
  rw [hst, ← Subgroup.index_eq_card, Subgroup.index_bot]

theorem pow5 {g : Equiv.Perm V} (h5 : g^5 = 1) {m n : ℕ} (h : m % 5 = n % 5) : g^m = g^n := by
  rw [pow_eq_pow_mod m h5, pow_eq_pow_mod n h5, h]
end
end Moore57
