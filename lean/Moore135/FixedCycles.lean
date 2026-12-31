import Std

/-! Pointwise fixation on the two central five-cycles. -/
namespace Moore57.OrbitDegree

variable {V : Type}

def power (f : V → V) : Nat → V → V
  | 0, v => v
  | n+1, v => f (power f n v)

private theorem commute (p x : V → V) (h : ∀ w, p (x w) = x (p w))
    (n : Nat) (w : V) : p (power x n w) = power x n (p w) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [power, h, ih]

private theorem add_power (x : V → V) (n k : Nat) (v : V) :
    power x (n+k) v = power x n (power x k v) := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [Nat.succ_add, power, ih, power]

/-- If p carries v along its x-cycle then p^5 fixes v. -/
private theorem rotation (x p : V → V) (v : V)
    (period : power x 5 v = v) (comm : ∀ w, p (x w) = x (p w))
    (k : Nat) (step : p v = power x k v) : power p 5 v = v := by
  have iter (n : Nat) : power p n v = power x (n*k) v := by
    induction n with
    | zero => simp [power]
    | succ n ih => rw [power, ih, commute p x comm, step, Nat.succ_mul, add_power]
  rw [iter, Nat.mul_comm]
  clear step iter
  induction k with
  | zero => simp [power]
  | succ k ih => rw [Nat.succ_mul, add_power, period, ih]

/-- A commuting element of order dividing nine fixes the union of two
five-cycles pointwise. The cycle label is a Boolean, constant on each
cycle and distinguishing the two cycles. -/
theorem fixed_on_cycles (F : V → Prop) (x p : V → V) (label : V → Bool)
    (period : ∀ v, F v → power x 5 v = v)
    (cycle : ∀ v w, F v → F w → label v = label w → ∃ k, w = power x k v)
    (stable : ∀ v, F v → F (p v)) (inj : Function.Injective p)
    (comm : ∀ w, p (x w) = x (p w)) (nine : ∀ w, power p 9 w = w)
    (v : V) (hv : F v) : p v = v := by
  have hp := stable v hv
  have hpp := stable _ hp
  have step : ∃ k, p (p v) = power x k v := by
    by_cases h : label v = label (p (p v))
    · exact cycle _ _ hv hpp h
    have same : label v = label (p v) ∨ label (p v) = label (p (p v)) := by
      cases a : label v <;> cases b : label (p v) <;> cases c : label (p (p v)) <;>
        simp_all only [Bool.false_eq_true, Bool.true_eq_false, or_true, true_or, not_true_eq_false]
    have first : ∃ k, p v = power x k v := by
      rcases same with h₁ | h₂
      · exact cycle _ _ hv hp h₁
      obtain ⟨k, e⟩ := cycle _ _ hp hpp h₂
      exact ⟨k, inj (by rw [commute p x comm, e])⟩
    obtain ⟨k, e⟩ := first
    exact ⟨k+k, by rw [e, commute p x comm, e, add_power]⟩
  obtain ⟨k, e⟩ := step
  have ten := rotation x (fun w => p (p w)) v (period v hv)
    (fun w => by simp only [comm]) k e
  change p (power p 9 v) = v at ten
  rwa [nine] at ten

/-- Numerical step proving that the central generator acts freely.
The overlap with the cubic graph is empty or full by propagation. -/
theorem free_five_count (f overlap : Nat) (options : f = 0 ∨ f = 5 ∨ f = 50)
    (propagation : overlap = 0 ∨ overlap = 10) (contained : overlap ≤ f)
    (mod_three : f % 3 = overlap % 3) : f = 0 := by omega

private theorem fixes_power (p : V → V) (v : V) (h : p v = v) (n : Nat) :
    power p n v = v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, ih, h]

/-- If a nonidentity p has order 3 or 9, the corresponding order-three
power has ten fixed points. Hence no exterior point can be fixed by p.
The list of fixed points is supplied for that power only. -/
theorem exterior_free [DecidableEq V] (F fixed : List V) (x p : V → V)
    (label : V → Bool) (size : F.length = 10) (nd : F.Nodup)
    (period : ∀ v, v ∈ F → power x 5 v = v)
    (cycle : ∀ v w, v ∈ F → w ∈ F → label v = label w → ∃ k, w = power x k v)
    (stable : ∀ v, v ∈ F → p v ∈ F) (inj : Function.Injective p)
    (comm : ∀ w, p (x w) = x (p w)) (nine : ∀ w, power p 9 w = w)
    (n : Nat) (fixedSize : fixed.length = 10)
    (fixedSet : ∀ w, w ∈ fixed ↔ power p n w = w)
    (v : V) (outside : v ∉ F) : p v ≠ v := by
  intro eq
  have inc : v :: F ⊆ fixed := by
    intro a ha
    apply (fixedSet a).mpr
    apply fixes_power
    rcases List.mem_cons.mp ha with rfl | h
    · exact eq
    · exact fixed_on_cycles (fun w => w ∈ F) x p label period cycle stable inj comm nine a h
  have bad := (List.nodup_cons.mpr ⟨outside, nd⟩).length_le_of_subset inc
  rw [List.length_cons, size, fixedSize] at bad
  omega

/-- A nontrivial five-component cannot be cancelled by a commuting
nine-torsion component at a vertex. -/
theorem mixed_free (x p : V → V) (comm : ∀ w, p (x w) = x (p w))
    (nine : ∀ w, power p 9 w = w) (v : V) (period : power x 5 v = v)
    (k : Nat) (moves : power x k v ≠ v) : p v ≠ power x k v := by
  intro h
  have five := rotation x p v period comm k h
  have ten : power p 10 v = v := by
    rw [show 10 = 5 + 5 from rfl, add_power, five, five]
  change p (power p 9 v) = v at ten
  rw [nine, h] at ten
  exact moves ten

end Moore57.OrbitDegree
