import Mathlib

/-! Linear algebra over the field with 7 elements, used by `RegularSpread.Main`. -/

namespace RegularSpread
open Module Finset

/-- The field with 7 elements. -/
scoped notation "F" => ZMod 7

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The quintic used in the counting step. -/
def Phi (a m : F) : F := a * (a ^ 2 - 2 * m) * (a ^ 2 - 4 * m)

lemma seven : (7 : F) = 0 := by decide

lemma line_sum (a0 a1 m0 m1 m2 : F) :
    ∑ t : F, Phi (a0 + t * a1) (m0 + 2 * t * m1 + t ^ 2 * m2) = 0 := by
  have : ∀ f : F → F, ∑ t : F, f t = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 :=
    fun f => Fin.sum_univ_seven f
  rw [this]; unfold Phi; ring_nf; reduce_mod_char

lemma line_moment (a0 a1 m0 m1 m2 : F) :
    ∑ t : F, t * Phi (a0 + t * a1) (m0 + 2 * t * m1 + t ^ 2 * m2) = - Phi a1 m2 := by
  have : ∀ f : F → F, ∑ t : F, f t = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 :=
    fun f => Fin.sum_univ_seven f
  rw [this, ← sub_eq_zero]; unfold Phi; ring_nf; reduce_mod_char

def Sq (x : F) : Prop := x = 1 ∨ x = 2 ∨ x = 4
instance (x : F) : Decidable (Sq x) := by unfold Sq; infer_instance

lemma Sq.mul : ∀ x y : F, Sq x → Sq y → Sq (x * y) := by decide
lemma Sq.ne : ∀ x : F, Sq x → x ≠ 0 := by decide
lemma phi_zero : ∀ a m : F, Sq m → a ^ 2 ≠ m → Phi a m = 0 := by unfold Phi; decide
lemma phi_ne : ∀ b : F, b ≠ 0 → Phi b (b * b) ≠ 0 := by unfold Phi; decide
lemma disc_sq : ∀ H p g : F, ¬ Sq (g * H - p * p) →
    ∃ x y : F, (x ≠ 0 ∨ y ≠ 0) ∧ x * x * H + 2 * x * y * p + y * y * g = 0 := by
  decide +kernel

variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [FiniteDimensional F V] in
lemma span_pair_rank {u v : V} (hu : u ≠ 0) (hv : ∀ c : F, v ≠ c • u) :
    finrank F (Submodule.span F {u, v}) = 2 := by
  have h : LinearIndependent F ![u, v] :=
    (LinearIndependent.pair_iff' hu).2 (fun c h => hv c h.symm)
  have := finrank_span_eq_card h
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty] at this
  exact this

lemma eq_span {N : Submodule F V} (hN : finrank F N = 2) {u v : V} (hu : u ≠ 0)
    (hv : ∀ c : F, v ≠ c • u) (huN : u ∈ N) (hvN : v ∈ N) :
    Submodule.span F {u, v} = N := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
  · rw [span_pair_rank hu hv, hN]

/-- Two subspaces of a 4-dimensional `W` with dimensions adding to more than 4 meet. -/
lemma meet {W N M : Submodule F V} (hW : finrank F W = 4) (hN : N ≤ W) (hM : M ≤ W)
    (h : 4 < finrank F N + finrank F M) : ∃ x, x ≠ 0 ∧ x ∈ N ∧ x ∈ M := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq N M
  have h2 := Submodule.finrank_mono (sup_le hN hM)
  have h3 : N ⊓ M ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at h1; omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  exact ⟨x, hx0, hx.1, hx.2⟩

/-- **Mate lemma.** A family of anisotropic planes `N a` in a 4-space `W`, indexed by the 49
points of a plane, whose translates `φ a + N a` are pairwise disjoint: every plane is repeated. -/
theorem mate_abs (B : LinearMap.BilinForm F V) (hB : ∀ x y, B x y = B y x)
    (W : Submodule F V) (hW : finrank F W = 4)
    (φ : (F × F) →ₗ[F] V) (hφ : Function.Injective φ) (hφW : ∀ a, φ a ∈ W)
    (N : F × F → Submodule F V) (hN : ∀ a, N a ≤ W) (hN2 : ∀ a, finrank F (N a) = 2)
    (hinj : ∀ a a' n n', n ∈ N a → n' ∈ N a' → φ a + n = φ a' + n' → a = a')
    (aniso : ∀ a n, n ∈ N a → B n n = 0 → n = 0)
    (dual : ∀ a e, e ∈ W → (∀ n ∈ N a, B e n = 0) → B e e = 0 → e = 0)
    (a0 : F × F) : ∃ a, a ≠ a0 ∧ N a = N a0 := by
  classical
  by_contra hcon
  push Not at hcon
  set W0 : Submodule F V := LinearMap.range φ with hW0
  have hW0W : W0 ≤ W := by rintro _ ⟨a, rfl⟩; exact hφW a
  have hW02 : finrank F W0 = 2 := by
    rw [hW0, LinearMap.finrank_range_of_inj hφ]; simp
  -- each plane misses `W0`
  have miss : ∀ a x, x ∈ N a → x ∈ W0 → x = 0 := by
    rintro a x hx ⟨w, rfl⟩
    have := hinj a (a + w) (φ w) 0 hx (Submodule.zero_mem _) (by simp)
    have : w = 0 := by simpa using this
    simp [this]
  -- two planes always meet
  have pair : ∀ a a', ∃ x, x ≠ 0 ∧ x ∈ N a ∧ x ∈ N a' := by
    intro a a'
    by_cases haa : a = a'
    · subst haa
      have : N a ≠ ⊥ := by intro h; have := hN2 a; rw [h, finrank_bot] at this; omega
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
      exact ⟨x, hx0, hx, hx⟩
    by_contra h
    have h3 : N a ⊓ N a' = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x hx; by_contra hx0; exact h ⟨x, hx0, hx.1, hx.2⟩
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (N a) (N a')
    rw [h3, finrank_bot, hN2, hN2] at h1
    have h4 : N a ⊔ N a' = W :=
      Submodule.eq_of_le_of_finrank_eq (sup_le (hN a) (hN a')) (by omega)
    have h5 : φ a' - φ a ∈ N a ⊔ N a' := by rw [h4]; exact W.sub_mem (hφW _) (hφW _)
    obtain ⟨n, hn, n', hn', e⟩ := Submodule.mem_sup.1 h5
    exact haa (hinj a a' n (-n') hn ((N a').neg_mem hn') (by
      rw [← sub_eq_zero] at e ⊢; rw [← e]; abel))
  -- a second plane, and the common vector `h`
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 ≠ a0 := exists_ne a0
  have hN01 := hcon a1 ha1
  obtain ⟨h, h0, hh1, hh0⟩ := pair a1 a0
  have only : ∀ x, x ∈ N a1 → x ∈ N a0 → ∃ c : F, x = c • h := by
    intro x hx1 hx0
    by_contra hc
    push Not at hc
    exact hN01 ((eq_span (hN2 a1) h0 hc hh1 hx1).symm.trans (eq_span (hN2 a0) h0 hc hh0 hx0))
  by_cases typeB : ∀ a, h ∈ N a
  · -- all planes contain `h`
    have hhW0 : h ∉ W0 := fun hh => h0 (miss a0 h hh0 hh)
    obtain ⟨y, hyW, hy⟩ : ∃ y, y ∈ W ∧ y ∉ W0 ⊔ Submodule.span F {h} := by
      by_contra hc
      push Not at hc
      have h1 := Submodule.finrank_mono (show W ≤ W0 ⊔ Submodule.span F {h} from hc)
      have h2 := Submodule.finrank_add_le_finrank_add_finrank W0 (Submodule.span F {h})
      have h3 := finrank_span_singleton (K := F) h0
      omega
    have exd : ∀ a, ∃ d w, d ∈ N a ∧ d = y + φ w := by
      intro a
      have h3 : N a ⊓ W0 = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro x hx; exact miss a x hx.1 hx.2
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (N a) W0
      rw [h3, finrank_bot, hN2, hW02] at h1
      have h4 : N a ⊔ W0 = W :=
        Submodule.eq_of_le_of_finrank_eq (sup_le (hN a) hW0W) (by omega)
      have h5 : y ∈ N a ⊔ W0 := by rw [h4]; exact hyW
      obtain ⟨n, hn, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 h5
      exact ⟨n, -w, hn, by rw [map_neg, ← e]; abel⟩
    choose d w hdN hdw using exd
    have hdh : ∀ a (c : F), d a ≠ c • h := by
      intro a c hc
      apply hy
      have : y = φ (-w a) + c • h := by rw [← hc, hdw, map_neg]; abel
      rw [this]
      exact Submodule.add_mem_sup ⟨_, rfl⟩ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self h))
    set H := B h h with hH
    have hHne : H ≠ 0 := fun hz => h0 (aniso a0 h hh0 hz)
    let b : V → V → F := fun v u => B v u * H - B v h * B u h
    have bsq : ∀ a, Sq (b (d a) (d a)) := by
      intro a
      by_contra hns
      obtain ⟨x, z, hxz, e⟩ := disc_sq H (B (d a) h) (B (d a) (d a)) hns
      have hz : x • h + z • d a = 0 := by
        apply aniso a _ ((N a).add_mem ((N a).smul_mem _ (typeB a)) ((N a).smul_mem _ (hdN a)))
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hB h (d a)]; linear_combination e
      by_cases hz0 : z = 0
      · subst hz0
        simp only [zero_smul, add_zero, smul_eq_zero, h0, or_false] at hz
        simp [hz] at hxz
      · apply hdh a (-(z⁻¹ * x))
        have : z⁻¹ • (x • h + z • d a) = 0 := by rw [hz, smul_zero]
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hz0, one_smul] at this
        rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact this
    set d0 := d a0 with hd0
    set β := b d0 d0 with hβ
    have hβne : β ≠ 0 := Sq.ne _ (bsq a0)
    let G : V → F := fun v => Phi (b v d0) (b v v * β)
    have Gline : ∀ (v u : V) (t : F), G (v + t • u) =
        Phi (b v d0 + t * b u d0) (b v v * β + 2 * t * (b v u * β) + t ^ 2 * (b u u * β)) := by
      intro v u t
      simp only [G, b, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hB u v]
      congr 1 <;> ring
    -- the planes other than `N a0` contribute zero
    have Gzero : ∀ a, a ≠ a0 → G (d a) = 0 := by
      intro a ha
      refine phi_zero _ _ (Sq.mul _ _ (bsq a) (bsq a0)) ?_
      intro hsq
      set α := b (d a) d0 with hα
      set e' := β • d a - α • d0 with he'
      set e := H • e' - (B e' h) • h with he
      have e0 : e = 0 := by
        apply dual a0
        · have := hN a (hdN a); have := hN a0 (hdN a0); have := hN a0 hh0
          refine W.sub_mem (W.smul_mem _ (W.sub_mem (W.smul_mem _ ‹_›) (W.smul_mem _ ‹_›)))
            (W.smul_mem _ ‹_›)
        · intro n hn
          rw [← eq_span (hN2 a0) h0 (hdh a0) hh0 (hdN a0)] at hn
          obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hn
          have e1 : B e h = 0 := by
            simp only [he, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
              smul_eq_mul]; rw [← hH]; ring
          have e2 : B e d0 = 0 := by
            have : B e d0 = β * b (d a) d0 - α * b d0 d0 := by
              simp only [he, he', b, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
                smul_eq_mul]
              rw [hB h d0]; ring
            rw [this, ← hα, ← hβ]; ring
          rw [map_add, map_smul, map_smul, e1, ← hd0, e2]; simp
        · have : B e e = H * (β * β * b (d a) (d a) - 2 * α * β * b (d a) d0
              + α * α * b d0 d0) := by
            simp only [he, he', b, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
                smul_eq_mul]
            rw [hB h d0, hB h (d a), hB d0 (d a), ← hH]; ring
          rw [this, ← hα, ← hβ]
          linear_combination (-H * β) * hsq
      apply hcon a ha
      have hmem : d a ∈ N a0 := by
        have h1 : (H * β) • d a = (H * α) • d0 + (B e' h) • h := by
          have : e = (H * β) • d a - ((H * α) • d0 + (B e' h) • h) := by
            rw [he, he', smul_sub, smul_smul, smul_smul]; abel
          rw [this, sub_eq_zero] at e0; exact e0
        have h2 : (H * β) • d a ∈ N a0 := by
          rw [h1]; exact (N a0).add_mem ((N a0).smul_mem _ (hdN a0)) ((N a0).smul_mem _ hh0)
        exact ((N a0).smul_mem_iff (mul_ne_zero hHne hβne)).1 h2
      exact (eq_span (hN2 a) h0 (hdh a) (typeB a) (hdN a)).symm.trans
        (eq_span (hN2 a0) h0 (hdh a) hh0 hmem)
    -- the sum over every translate of the index plane is zero
    have plane : ∀ v : V, ∑ a : F × F, G (v + φ a) = 0 := by
      intro v
      rw [Fintype.sum_prod_type_right]
      apply Finset.sum_eq_zero
      intro z _
      have : ∀ x : F, G (v + φ (x, z)) = G ((v + φ (0, z)) + x • φ (1, 0)) := by
        intro x
        rw [add_assoc, ← map_smul, ← map_add]; simp
      simp_rw [this, Gline]
      exact line_sum _ _ _ _ _
    have shift : ∀ t : F, ∑ a : F × F, G (φ a + t • d a) = 0 := by
      intro t
      let f : F × F → F × F := fun a => a + t • w a
      have finj : Function.Injective f := by
        intro a a' haa
        apply hinj a a' (t • d a) (t • d a') ((N a).smul_mem _ (hdN a)) ((N a').smul_mem _ (hdN a'))
        have : φ (f a) = φ (f a') := by rw [haa]
        simp only [f, map_add, map_smul] at this
        rw [hdw a, hdw a', smul_add, smul_add, add_left_comm, this, add_left_comm]
      have fbij := Finite.injective_iff_bijective.1 finj
      rw [← plane (t • y)]
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
        (fbij.sum_comp (fun a => G (t • y + φ a)))
      have : φ a + t • d a = t • y + φ (f a) := by
        simp only [f, map_add, map_smul]
        conv_lhs => rw [hdw a, smul_add]
        abel
      rw [this]
    have total : ∑ a : F × F, G (d a) = 0 := by
      have h1 : ∑ t : F, t * ∑ a : F × F, G (φ a + t • d a) = 0 :=
        Finset.sum_eq_zero fun t _ => by rw [shift, mul_zero]
      simp_rw [Finset.mul_sum] at h1
      rw [Finset.sum_comm] at h1
      have h2 : ∀ a : F × F, ∑ t : F, t * G (φ a + t • d a) = - G (d a) := by
        intro a; simp_rw [Gline]; exact line_moment _ _ _ _ _
      simp_rw [h2, Finset.sum_neg_distrib] at h1
      simpa using h1
    rw [Finset.sum_eq_single a0 (fun a _ ha => Gzero a ha) (by simp)] at total
    exact phi_ne β hβne total
  · -- all planes lie in the 3-space `N a1 ⊔ N a0`
    push Not at typeB
    obtain ⟨a2, ha2⟩ := typeB
    set H := N a1 ⊔ N a0 with hH
    have hHW : H ≤ W := sup_le (hN _) (hN _)
    have inH : ∀ a, h ∉ N a → N a ≤ H := by
      intro a ha
      obtain ⟨x, hx0, hxa, hx1⟩ := pair a a1
      obtain ⟨z, hz0, hza, hz0'⟩ := pair a a0
      have hc : ∀ c : F, z ≠ c • x := by
        rintro c rfl
        obtain ⟨k, hk⟩ := only _ ((N a1).smul_mem c hx1) hz0'
        have hk0 : k ≠ 0 := by rintro rfl; rw [zero_smul] at hk; exact hz0 hk
        rw [hk] at hza
        exact ha (((N a).smul_mem_iff hk0).1 hza)
      rw [← eq_span (hN2 a) hx0 hc hxa hza, Submodule.span_le]
      rintro v (rfl | rfl)
      · exact Submodule.mem_sup_left hx1
      · exact Submodule.mem_sup_right hz0'
    have allH : ∀ a, N a ≤ H := by
      intro a
      by_cases ha : h ∈ N a
      · obtain ⟨s, hs0, hsa, hs2⟩ := pair a a2
        have hc : ∀ c : F, s ≠ c • h := by
          rintro c rfl
          have hk0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hs0; exact hs0 rfl
          exact ha2 (((N a2).smul_mem_iff hk0).1 hs2)
        rw [← eq_span (hN2 a) h0 hc ha hsa, Submodule.span_le]
        rintro v (rfl | rfl)
        · exact Submodule.mem_sup_left hh1
        · exact inH a2 ha2 hs2
      · exact inH a ha
    have rank3 : ∀ a, a ≠ a0 → 3 ≤ finrank F ↥(N a ⊔ N a0) := by
      intro a ha
      by_contra hlt
      have h1 : N a = N a ⊔ N a0 :=
        Submodule.eq_of_le_of_finrank_le le_sup_left (by rw [hN2]; omega)
      have h2 : N a0 = N a ⊔ N a0 :=
        Submodule.eq_of_le_of_finrank_le le_sup_right (by rw [hN2]; omega)
      exact hcon a ha (h1.trans h2.symm)
    have hH3 : finrank F H = 3 := by
      have h1 := rank3 a1 ha1
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq (N a1) (N a0)
      have h3 : 1 ≤ finrank F ↥(N a1 ⊓ N a0) := by
        rw [Submodule.one_le_finrank_iff]
        exact fun hb => h0 ((Submodule.eq_bot_iff _).1 hb h ⟨hh1, hh0⟩)
      rw [hN2, hN2] at h2
      rw [← hH] at h1 h2
      omega
    obtain ⟨_, hx0, hxH, ⟨v, rfl⟩⟩ := meet hW hHW hW0W (by omega)
    have hv : v ≠ 0 := by rintro rfl; simp at hx0
    have hne : a0 + v ≠ a0 := by simpa using hv
    have e : N (a0 + v) ⊔ N a0 = H :=
      Submodule.eq_of_le_of_finrank_le (sup_le (allH _) (allH _)) (by rw [hH3]; exact rank3 _ hne)
    rw [← e] at hxH
    obtain ⟨n, hn, n', hn', e⟩ := Submodule.mem_sup.1 hxH
    exact hne (hinj _ _ (-n) n' ((N _).neg_mem hn) hn' (by rw [map_add, ← e]; abel))

end RegularSpread
