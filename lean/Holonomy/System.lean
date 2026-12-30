import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
open Finset
namespace Holonomy

/-- The matchings between the 57 branches, written as permutations of 56 labels: `g i j x` is the label in branch `j`
of the neighbour of the point labelled `x` in branch `i`. `cnt` says: two points of different branches are either joined
(and then have no common neighbour) or have exactly one common neighbour, lying in a third branch. -/
structure Sys (g : Fin 57 → Fin 57 → Equiv.Perm (Fin 56)) : Prop where
  inv : ∀ i j, i ≠ j → g j i = (g i j)⁻¹
  cnt : ∀ i j, i ≠ j → ∀ x y, (if g i j x = y then 1 else 0) +
    ∑ k, (if k ≠ i ∧ k ≠ j then (if g k j (g i k x) = y then 1 else 0) else 0) = 1

variable {g : Fin 57 → Fin 57 → Equiv.Perm (Fin 56)}

/-- Sum of `φ` over the 56 permutations leading from branch `i` to branch `j`: the direct one and the 55 through a third branch. -/
def S {M : Type*} [AddCommMonoid M] (g : Fin 57 → Fin 57 → Equiv.Perm (Fin 56)) (i j : Fin 57) (φ : Equiv.Perm (Fin 56) → M) : M :=
  φ (g i j) + ∑ k, if k ≠ i ∧ k ≠ j then φ (g k j * g i k) else 0

theorem S_const {R : Type*} [Semiring R] {i j : Fin 57} (h : i ≠ j) (c : R) : S g i j (fun _ => c) = 56 * c := by
  have : (univ.filter fun k : Fin 57 => k ≠ i ∧ k ≠ j).card = 55 := by
    have : (univ.filter fun k : Fin 57 => k ≠ i ∧ k ≠ j) = (univ.erase i).erase j := by
      ext k; simp [and_comm]
    rw [this, card_erase_of_mem (by simp [h.symm]), card_erase_of_mem (mem_univ _)]; simp
  rw [S, ← sum_filter, sum_const, this, nsmul_eq_mul, ← one_add_mul]; norm_num

theorem S_congr {M : Type*} [AddCommMonoid M] {i j : Fin 57} (hij : i ≠ j) {φ ψ : Equiv.Perm (Fin 56) → M}
    {H : Subgroup (Equiv.Perm (Fin 56))} (hH : ∀ i j, i ≠ j → g i j ∈ H) (h : ∀ s ∈ H, φ s = ψ s) :
    S g i j φ = S g i j ψ := by
  unfold S
  rw [h _ (hH _ _ hij)]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · exact h _ (H.mul_mem (hH _ _ hk.2) (hH _ _ (Ne.symm hk.1)))
  · rfl

theorem S_sum {M ι : Type*} [AddCommMonoid M] (t : Finset ι) (i j : Fin 57) (φ : ι → Equiv.Perm (Fin 56) → M) :
    S g i j (fun s => ∑ a ∈ t, φ a s) = ∑ a ∈ t, S g i j (φ a) := by
  unfold S
  rw [sum_add_distrib, sum_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem S_mul {R : Type*} [Semiring R] (i j : Fin 57) (c : R) (φ : Equiv.Perm (Fin 56) → R) :
    S g i j (fun s => φ s * c) = S g i j φ * c := by
  unfold S
  rw [add_mul, sum_mul]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem S_add {M : Type*} [AddCommMonoid M] (i j : Fin 57) (φ ψ : Equiv.Perm (Fin 56) → M) :
    S g i j (fun s => φ s + ψ s) = S g i j φ + S g i j ψ := by
  unfold S
  rw [add_add_add_comm, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- exactly one of the 56 permutations takes `x` to `y` -/
theorem S_one (hg : Sys g) {R : Type*} [Semiring R] {i j : Fin 57} (h : i ≠ j) (x y : Fin 56) :
    S g i j (fun s => if s x = y then (1:R) else 0) = 1 := by
  have := congrArg (Nat.cast (R := R)) (hg.cnt i j h x y)
  push_cast at this
  rw [S]; convert this using 4
  rfl

theorem S_eval (hg : Sys g) {R : Type*} [Semiring R] {i j : Fin 57} (h : i ≠ j) (x : Fin 56) (f : Fin 56 → R) :
    S g i j (fun s => f (s x)) = ∑ y, f y := by
  have : (fun s : Equiv.Perm (Fin 56) => f (s x)) = fun s => ∑ y, (if s x = y then (1:R) else 0) * f y := by
    funext s; simp
  rw [this, S_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [S_mul, S_one hg h, one_mul]

/-- **Modulo 3 test.** If `w` has sum 0 and pairs to 1 with every `f ∘ s`, `s ∈ H`, then `H` contains no such system. -/
theorem no_sys_mod3 (hg : Sys g) {H : Subgroup (Equiv.Perm (Fin 56))} (hH : ∀ i j, i ≠ j → g i j ∈ H)
    (w f : Fin 56 → ZMod 3) (hw : ∑ x, w x = 0) (h1 : ∀ s ∈ H, ∑ x, w x * f (s x) = 1) : False := by
  have h : (0 : Fin 57) ≠ 1 := by decide
  have a := S_congr (g := g) h hH h1
  rw [S_const h, S_sum] at a
  have b : ∀ x, S g 0 1 (fun s => w x * f (s x)) = w x * ∑ y, f y := by
    intro x
    have := S_mul (g := g) 0 1 (w x) (fun s => f (s x))
    rw [S_eval hg h] at this
    rw [mul_comm, ← this]; congr 1; funext s; ring
  rw [sum_congr rfl fun x _ => b x, ← sum_mul, hw, zero_mul] at a
  exact absurd a (by decide)

/-- the trace of an idempotent rational matrix is a natural number -/
theorem trace_idem {W : Type*} [Fintype W] [DecidableEq W] (E : Matrix W W ℚ) (h : E * E = E) :
    ∃ r : ℕ, E.trace = r := by
  have : IsIdempotentElem (Matrix.mulVecLin E) := by
    change _ * _ = _
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, h]
  refine ⟨Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin E)), ?_⟩
  rw [← Matrix.trace_mulVecLin_eq E, (LinearMap.IsIdempotentElem.isProj_range _ this).trace]

section trace
variable {Δ : Type*} [Fintype Δ] [DecidableEq Δ]
abbrev Mt (Δ : Type*) := Matrix (Fin 57 × Δ) (Fin 57 × Δ) ℚ
def Q (ρ : Fin 57 → Fin 57 → Equiv.Perm Δ) : Mt Δ := .of fun a b => if a.1 ≠ b.1 ∧ ρ a.1 b.1 a.2 = b.2 then 1 else 0
def J : Mt Δ := .of fun _ _ => 1
def K : Mt Δ := .of fun a b => if a.1 = b.1 then 1 else 0

theorem sum57 (i : Fin 57) : ∑ k : Fin 57, (if i ≠ k then (1:ℚ) else 0) = 56 := by
  rw [← sum_filter, sum_const, filter_ne, card_erase_of_mem (mem_univ _)]; simp

/-- **Divisibility by 5.** A system of permutations of `m` things in which any two different branches are linked evenly
(`c` times for each pair, `c m = 56`) forces `m ≡ 1` modulo 5. -/
theorem card_mod5 (ρ : Fin 57 → Fin 57 → Equiv.Perm Δ) (hinv : ∀ i j, i ≠ j → ρ j i = (ρ i j)⁻¹) (c : ℚ)
    (hc : c * Fintype.card Δ = 56)
    (hcnt : ∀ i j, i ≠ j → ∀ C D, (if ρ i j C = D then (1:ℚ) else 0) +
      ∑ k, (if k ≠ i ∧ k ≠ j then (if ρ k j (ρ i k C) = D then 1 else 0) else 0) = c) :
    Fintype.card Δ % 5 = 1 := by
  set m : ℚ := (Fintype.card Δ : ℚ) with hm
  have hm0 : m ≠ 0 := by rintro h; rw [h] at hc; norm_num at hc
  have hQQ : Q ρ * Q ρ = (56:ℚ) • (1 : Mt Δ) - Q ρ + c • (J - K) := by
    ext ⟨i, C⟩ ⟨j, D⟩
    have e : (Q ρ * Q ρ) (i, C) (j, D) = ∑ k, if i ≠ k ∧ k ≠ j then (if ρ k j (ρ i k C) = D then (1:ℚ) else 0) else 0 := by
      simp only [Matrix.mul_apply, Q, Matrix.of_apply, Fintype.sum_prod_type]
      refine sum_congr rfl fun k _ => ?_
      by_cases h1 : i = k
      · simp [h1]
      · by_cases h2 : k = j
        · simp [h2]
        · rw [sum_eq_single (ρ i k C)]
          · simp [h1, h2]
          · intro x _ hx; simp [h1, Ne.symm hx]
          · simp
    rw [e]
    by_cases hij : i = j
    · subst hij
      have : ∀ k, (if i ≠ k ∧ k ≠ i then (if ρ k i (ρ i k C) = D then (1:ℚ) else 0) else 0) = (if i ≠ k then 1 else 0) * (if C = D then 1 else 0) := by
        intro k
        by_cases h : i = k
        · simp [h]
        · simp [h, Ne.symm h, hinv i k h]
      rw [sum_congr rfl fun k _ => this k, ← sum_mul, sum57]
      simp [Q, J, K, Matrix.one_apply]
    · have := hcnt i j hij C D
      have e2 : ∀ k, (if i ≠ k ∧ k ≠ j then (if ρ k j (ρ i k C) = D then (1:ℚ) else 0) else 0) =
        (if k ≠ i ∧ k ≠ j then (if ρ k j (ρ i k C) = D then 1 else 0) else 0) := fun k => by simp only [ne_comm (a := i)]
      rw [sum_congr rfl fun k _ => e2 k]
      simp only [Q, J, K, Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        Prod.mk.injEq, hij, false_and, ite_false, ne_eq, not_false_eq_true, true_and]
      linarith
  have hQJ : Q ρ * J = (56:ℚ) • J := by
    ext ⟨i, C⟩ ⟨j, D⟩
    simp only [Matrix.mul_apply, Q, J, Matrix.of_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, mul_one]
    rw [← sum57 i]
    exact sum_congr rfl fun k _ => by by_cases h : i = k <;> simp [h]
  have hJQ : J * Q ρ = (56:ℚ) • J := by
    ext ⟨i, C⟩ ⟨j, D⟩
    simp only [Matrix.mul_apply, Q, J, Matrix.of_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, mul_one, one_mul]
    rw [← sum57 j]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : k = j
    · simp [h]
    · simp [h, Ne.symm h, ← Equiv.eq_symm_apply]
  have hQK : Q ρ * K = J - K := by
    ext ⟨i, C⟩ ⟨j, D⟩
    simp only [Matrix.mul_apply, Q, J, K, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sub_apply]
    rw [sum_eq_single j]
    · by_cases h : i = j <;> simp [h]
    · intro k _ hk; simp [hk]
    · simp
  have hKQ : K * Q ρ = J - K := by
    ext ⟨i, C⟩ ⟨j, D⟩
    simp only [Matrix.mul_apply, Q, J, K, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sub_apply]
    rw [sum_eq_single i]
    · by_cases h : i = j <;> simp [h, ← Equiv.eq_symm_apply]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have hJJ : (J : Mt Δ) * J = (57 * m) • J := by
    ext ⟨i, C⟩ ⟨j, D⟩; simp [Matrix.mul_apply, J, hm]
  have hJK : (J : Mt Δ) * K = m • J := by
    ext ⟨i, C⟩ ⟨j, D⟩; simp only [Matrix.mul_apply, J, K, Matrix.of_apply, Fintype.sum_prod_type, Matrix.smul_apply]; rw [sum_comm]; simp [hm]
  have hKJ : (K : Mt Δ) * J = m • J := by
    ext ⟨i, C⟩ ⟨j, D⟩; simp only [Matrix.mul_apply, J, K, Matrix.of_apply, Fintype.sum_prod_type, Matrix.smul_apply]; rw [sum_comm]; simp [hm]
  have hKK : (K : Mt Δ) * K = m • K := by
    ext ⟨i, C⟩ ⟨j, D⟩
    simp only [Matrix.mul_apply, K, Matrix.of_apply, Fintype.sum_prod_type, Matrix.smul_apply]
    rw [sum_eq_single i]
    · by_cases h : i = j <;> simp [h, hm]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  let E : Mt Δ := (1/15:ℚ) • (Q ρ + (8:ℚ) • 1 - (1/m) • (J + (7:ℚ) • K))
  have hE : E * E = E := by
    have hc' : c = 56 / m := by field_simp; exact hc
    simp only [E, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul,
      hQQ, hQJ, hJQ, hQK, hKQ, hJJ, hJK, hKJ, hKK, hc']
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  obtain ⟨r, hr⟩ := trace_idem E hE
  have tQ : (Q ρ).trace = 0 := by simp [Matrix.trace, Q]
  have tJ : (J : Mt Δ).trace = 57 * m := by simp [Matrix.trace, J, hm]
  have tK : (K : Mt Δ).trace = 57 * m := by simp [Matrix.trace, K, hm]
  have t1 : (1 : Mt Δ).trace = 57 * m := by simp [hm]
  have : (15:ℚ) * r = 456 * (m - 1) := by
    rw [← hr]
    simp only [E, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, tQ, tJ, tK, t1, smul_eq_mul]
    field_simp
    ring
  have h2 : 15 * r + 456 = 456 * Fintype.card Δ := by
    have : (15:ℚ) * r + 456 = 456 * (Fintype.card Δ : ℚ) := by rw [← hm]; linarith
    exact_mod_cast this
  omega
end trace
end Holonomy
