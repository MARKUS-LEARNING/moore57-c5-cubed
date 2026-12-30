import Holonomy.System
import Holonomy.Data
import Mathlib.GroupTheory.SpecificGroups.Alternating
open Finset
set_option maxRecDepth 100000
namespace Holonomy

/-- two-generator groups are generated without inverses, because everything is finite -/
theorem closure_ind {a b : Equiv.Perm (Fin 56)} {P : Equiv.Perm (Fin 56) → Prop} (h1 : P 1)
    (ha : ∀ s, P s → P (a * s)) (hb : ∀ s, P s → P (b * s)) {s} (hs : s ∈ Subgroup.closure {a, b}) : P s := by
  have : s ∈ Submonoid.closure ({a, b} : Set (Equiv.Perm (Fin 56))) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]; exact hs
  induction this using Submonoid.closure_induction_left with
  | one => exact h1
  | mul_left x hx y _ ih =>
    rcases hx with rfl | rfl
    · exact ha _ (ih (by
        rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite]; assumption))
    · exact hb _ (ih (by
        rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite]; assumption))

/-- base 4 digits as numbers modulo 3 -/
def dig (n : Nat) (x : Fin 56) : ZMod 3 := ((n / 4 ^ x.val % 4 : ℕ) : ZMod 3)

/-- checks a certificate: the listed functions are permuted by the generators and all pair to 1 with the weight -/
theorem cert {a b : Equiv.Perm (Fin 56)} (o ta tb : Array Nat) (w : Nat) (n : Nat) (hn : 0 < n)
    (hw : ∑ x, dig w x = 0)
    (h1 : ∀ k < n, ∑ x, dig w x * dig (o.getD k 0) x = 1)
    (ha : ∀ k < n, ta.getD k 0 < n ∧ ∀ x, dig (o.getD (ta.getD k 0) 0) x = dig (o.getD k 0) (a x))
    (hb : ∀ k < n, tb.getD k 0 < n ∧ ∀ x, dig (o.getD (tb.getD k 0) 0) x = dig (o.getD k 0) (b x))
    {g} (hg : Sys g) (hH : ∀ i j, i ≠ j → g i j ∈ Subgroup.closure {a, b}) : False := by
  refine no_sys_mod3 hg hH (dig w) (dig (o.getD 0 0)) hw fun s hs => ?_
  have key : ∀ k < n, ∃ l < n, ∀ x, dig (o.getD k 0) (s x) = dig (o.getD l 0) x := by
    refine closure_ind (P := fun s => ∀ k < n, ∃ l < n, ∀ x, dig (o.getD k 0) (s x) = dig (o.getD l 0) x)
      (fun k hk => ⟨k, hk, fun _ => rfl⟩) ?_ ?_ hs
    · intro s ih k hk
      obtain ⟨l, hl, h⟩ := ih _ (ha k hk).1
      exact ⟨l, hl, fun x => by rw [← h, (ha k hk).2]; rfl⟩
    · intro s ih k hk
      obtain ⟨l, hl, h⟩ := ih _ (hb k hk).1
      exact ⟨l, hl, fun x => by rw [← h, (hb k hk).2]; rfl⟩
  obtain ⟨l, hl, h⟩ := key 0 hn
  simp only [h]; exact h1 l hl

theorem no1 {g} (hg : Sys g) (hH : ∀ i j, i ≠ j → g i j ∈ Subgroup.closure {p1a, p1b}) : False :=
  cert orb1 tab1a tab1b wt1 21 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hg hH
theorem no2 {g} (hg : Sys g) (hH : ∀ i j, i ≠ j → g i j ∈ Subgroup.closure {p2a, p2b}) : False :=
  cert orb2 tab2a tab2b wt2 21 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hg hH
theorem no3 {g} (hg : Sys g) (hH : ∀ i j, i ≠ j → g i j ∈ Subgroup.closure {p3a, p3b}) : False :=
  cert orb3 tab3a tab3b wt3 315 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hg hH

/-- **Families.** `H` permutes `m` different sets of size `a`, any two meeting in `b < a` points, evenly: then `m ≡ 1` modulo 5. -/
theorem family {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → Finset (Fin 56)) (a b : ℚ) (hab : a ≠ b)
    (hT : ∀ p q, ((T p ∩ T q).card : ℚ) = if p = q then a else b)
    (hm : (a ^ 2 - 56 * b) / (a - b) * Fintype.card ι = 56)
    {H : Subgroup (Equiv.Perm (Fin 56))} (hP : ∀ s ∈ H, ∀ p, ∃ q, (T p).map s.toEmbedding = T q)
    {g} (hg : Sys g) (hH : ∀ i j, i ≠ j → g i j ∈ H) : Fintype.card ι % 5 = 1 := by
  have hinj : Function.Injective T := by
    intro p q h
    by_contra hne
    have h1 := hT p q; have h2 := hT p p
    rw [if_neg hne, ← h] at h1; rw [if_pos rfl, h1] at h2; exact hab h2.symm
  choose f hf using fun (s : H) p => hP s.1 s.2 p
  have fmul : ∀ s t : H, ∀ p, f (s * t) p = f s (f t p) := fun s t p => hinj (by
    rw [← hf, ← hf, ← hf, Finset.map_map]; rfl)
  have fone : ∀ p, f 1 p = p := fun p => hinj (by
    rw [← hf]; ext x; simp; exact Iff.rfl)
  let F : H → Equiv.Perm ι := fun s => ⟨f s, f s⁻¹, fun p => by rw [← fmul, inv_mul_cancel, fone],
    fun p => by rw [← fmul, mul_inv_cancel, fone]⟩
  have Finv : ∀ s : H, F s⁻¹ = (F s)⁻¹ := fun s => by
    ext p; simp [F, Equiv.Perm.inv_def, Equiv.symm]
  let G' : Fin 57 → Fin 57 → H := fun i j => if h : i ≠ j then ⟨g i j, hH i j h⟩ else 1
  have hG : ∀ i j, i ≠ j → (G' i j : Equiv.Perm (Fin 56)) = g i j := fun i j h => by simp [G', h]
  refine card_mod5 (fun i j => F (G' i j)) (fun i j h => ?_) ((a ^ 2 - 56 * b) / (a - b)) hm ?_
  · rw [← Finv]; congr 1; apply Subtype.ext
    rw [hG j i h.symm, Subgroup.coe_inv, hG i j h, hg.inv i j h]
  · intro i j hij C D
    -- the number of times C goes to D, read off from intersections
    have count : S g i j (fun s => (((T C).map s.toEmbedding ∩ T D).card : ℚ)) = a * a := by
      have e : ∀ s : Equiv.Perm (Fin 56), (((T C).map s.toEmbedding ∩ T D).card : ℚ) = ∑ x ∈ T C, if s x ∈ T D then 1 else 0 := by
        intro s
        rw [← Finset.filter_mem_eq_inter, Finset.filter_map, card_map, card_filter]; push_cast; rfl
      simp only [e]
      rw [S_sum, sum_congr rfl fun x _ => S_eval hg hij x (fun y => if y ∈ T D then (1:ℚ) else 0)]
      have hc : ∀ p, ((T p).card : ℚ) = a := fun p => by simpa using hT p p
      simp [hc]
    have val : ∀ s : H, (((T C).map s.1.toEmbedding ∩ T D).card : ℚ) = (if f s C = D then 1 else 0) * (a - b) + b := by
      intro s; rw [hf, hT]; split_ifs <;> ring
    classical
    let n : Equiv.Perm (Fin 56) → ℚ := fun s => if h : s ∈ H then (if f ⟨s, h⟩ C = D then 1 else 0) else 0
    have cong := S_congr (g := g) hij hH (φ := fun s => (((T C).map s.toEmbedding ∩ T D).card : ℚ)) (ψ := fun s => n s * (a - b) + b)
      (fun s hs => by have := val ⟨s, hs⟩; simp only [n, hs, dite_true]; exact this)
    rw [count, S_add, S_mul, S_const hij] at cong
    have hn : S g i j n = (a ^ 2 - 56 * b) / (a - b) := by
      rw [eq_div_iff (sub_ne_zero.2 hab)]; linarith
    rw [← hn, S]
    have nn : ∀ s (h : s ∈ H), n s = if f ⟨s, h⟩ C = D then 1 else 0 := fun s h => by simp [n, h]
    congr 1
    · rw [nn _ (hH i j hij)]; simp [F, G', hij]
    · refine sum_congr rfl fun k _ => ?_
      by_cases hk : k ≠ i ∧ k ≠ j
      · rw [if_pos hk, if_pos hk, nn _ (H.mul_mem (hH k j hk.2) (hH i k hk.1.symm))]
        have : (⟨g k j * g i k, H.mul_mem (hH k j hk.2) (hH i k hk.1.symm)⟩ : H) = G' k j * G' i k :=
          Subtype.ext (by rw [Subgroup.coe_mul, hG k j hk.2, hG i k hk.1.symm])
        rw [this, fmul]; rfl
      · rw [if_neg hk, if_neg hk]

theorem fam_closed {a b : Equiv.Perm (Fin 56)} (T : Fin 8 → Finset (Fin 56)) (ta tb : Fin 8 → Fin 8)
    (ha : ∀ p, (T p).map a.toEmbedding = T (ta p)) (hb : ∀ p, (T p).map b.toEmbedding = T (tb p)) :
    ∀ s ∈ Subgroup.closure {a, b}, ∀ p, ∃ q, (T p).map s.toEmbedding = T q := by
  intro s hs
  refine closure_ind (P := fun s => ∀ p, ∃ q, (T p).map s.toEmbedding = T q) (fun p => ⟨p, by ext; simp; exact Iff.rfl⟩) ?_ ?_ hs
  · intro s ih p
    obtain ⟨q, h⟩ := ih p
    exact ⟨ta q, by rw [← ha, ← h, Finset.map_map]; rfl⟩
  · intro s ih p
    obtain ⟨q, h⟩ := ih p
    exact ⟨tb q, by rw [← hb, ← h, Finset.map_map]; rfl⟩

theorem fam8 {a b : Equiv.Perm (Fin 56)} (T : Fin 8 → Finset (Fin 56)) (ta tb : Fin 8 → Fin 8)
    (hT : ∀ p q, (T p ∩ T q).card = if p = q then 21 else 6)
    (ha : ∀ p, (T p).map a.toEmbedding = T (ta p)) (hb : ∀ p, (T p).map b.toEmbedding = T (tb p))
    {g} (hg : Sys g) (hH : ∀ i j, i ≠ j → g i j ∈ Subgroup.closure {a, b}) : False := by
  have := family T 21 6 (by norm_num) (fun p q => by rw [hT]; split_ifs <;> norm_num) (by norm_num) (fam_closed T ta tb ha hb) hg hH
  simp at this

theorem no6 {g} (hg : Sys g) (hH : ∀ i j, i ≠ j → g i j ∈ Subgroup.closure {p6a, p6b}) : False :=
  fam8 (fun p => (fam6 p).toFinset) ftab6a ftab6b (by decide +kernel) (by decide +kernel) (by decide +kernel) hg hH
theorem no7 {g} (hg : Sys g) (hH : ∀ i j, i ≠ j → g i j ∈ Subgroup.closure {p7a, p7b}) : False :=
  fam8 (fun p => (fam7 p).toFinset) ftab7a ftab7b (by decide +kernel) (by decide +kernel) (by decide +kernel) hg hH

/-- renaming the 56 labels -/
theorem Sys.conj {g} (hg : Sys g) (σ : Equiv.Perm (Fin 56)) : Sys (fun i j => σ⁻¹ * g i j * σ) where
  inv i j h := by simp only [hg.inv i j h]; group
  cnt i j h x y := by
    have := hg.cnt i j h (σ x) (σ y)
    refine Eq.trans ?_ this
    have e : ∀ z, (σ⁻¹ z = y) = (z = σ y) := fun z => by rw [Equiv.Perm.inv_eq_iff_eq]
    have e2 : ∀ z, σ (σ⁻¹ z) = z := fun z => σ.apply_symm_apply z
    simp only [Equiv.Perm.mul_apply, e, e2]
end Holonomy
