import RegularSpread.Mate

namespace RegularSpread
open Module Finset

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- `p` is a nonzero singular vector: it represents a point of the quadric. -/
def Pt (B : LinearMap.BilinForm F V) (p : V) : Prop := p ≠ 0 ∧ B p p = 0

/-- `q` is orthogonal to the whole plane `M`. -/
def Perp (B : LinearMap.BilinForm F V) (q : V) (M : Submodule F V) : Prop := ∀ x ∈ M, B q x = 0

/-- The rules that a degree 57 Moore graph built on the lines of PG(3,7) with regular spreads
would impose. A line is a singular point `p` of a 6-dimensional quadratic space; its regular
spread is the set of singular points orthogonal to an anisotropic plane `L p`. -/
structure Rules (B : LinearMap.BilinForm F V) (L : V → Submodule F V) : Prop where
  /-- `L p` is a plane. -/
  rank : ∀ p, Pt B p → finrank F (L p) = 2
  /-- It has no singular point. -/
  aniso : ∀ p, Pt B p → ∀ x ∈ L p, B x x = 0 → x = 0
  /-- Each line lies in its own spread. -/
  self : ∀ p, Pt B p → Perp B p (L p)
  /-- Being joined is symmetric. -/
  symm : ∀ p q, Pt B p → Pt B q → Perp B q (L p) → Perp B p (L q)
  /-- Two different lines that meet have spreads with no common line. -/
  meet : ∀ p q, Pt B p → Pt B q → (∀ c : F, q ≠ c • p) → B p q = 0 →
    ∀ z, Pt B z → Perp B z (L p) → Perp B z (L q) → False
  /-- The spreads of two joined lines share only these two lines. -/
  joined : ∀ p q, Pt B p → Pt B q → (∀ c : F, q ≠ c • p) → Perp B q (L p) →
    ∀ z, Pt B z → Perp B z (L p) → Perp B z (L q) → ∃ c : F, z = c • p ∨ z = c • q
  /-- The spreads of two skew lines that are not joined share exactly one line. -/
  apart : ∀ p q, Pt B p → Pt B q → B p q ≠ 0 → ¬ Perp B q (L p) →
    ∃ z, Pt B z ∧ Perp B z (L p) ∧ Perp B z (L q) ∧
      ∀ z', Pt B z' → Perp B z' (L p) → Perp B z' (L q) → ∃ c : F, z' = c • z

/-- The singular vector on the line joining `E + v` to `P`. -/
def par (B : LinearMap.BilinForm F V) (P E v : V) : V := E + v + (3 * B v v) • P

lemma conic : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → ∃ s t : F, a * s ^ 2 + b * t ^ 2 + c = 0 := by
  decide +kernel

section
variable {B : LinearMap.BilinForm F V} {L : V → Submodule F V}

/-- An orthogonal basis of an anisotropic plane, starting from any nonzero vector. -/
lemma basis_of [FiniteDimensional F V] {M : Submodule F V}
    (h2 : finrank F M = 2)
    (han : ∀ x ∈ M, B x x = 0 → x = 0) {u : V} (hu : u ∈ M) (hu0 : u ≠ 0) :
    ∃ v ∈ M, v ≠ 0 ∧ B u v = 0 ∧ ∀ w ∈ M, ∃ s t : F, w = s • u + t • v := by
  have hn : B u u ≠ 0 := fun h => hu0 (han u hu h)
  have : ¬ M ≤ Submodule.span F {u} := by
    intro h
    have h1 := Submodule.finrank_mono h
    rw [h2, finrank_span_singleton hu0] at h1; omega
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.1 this
  have hc : ∀ c : F, y - ((B u u)⁻¹ * B u y) • u ≠ c • u := by
    intro c hc
    apply hy'
    rw [sub_eq_iff_eq_add, ← add_smul] at hc
    exact Submodule.mem_span_singleton.2 ⟨_, hc.symm⟩
  have hvM : y - ((B u u)⁻¹ * B u y) • u ∈ M := M.sub_mem hy (M.smul_mem _ hu)
  refine ⟨_, hvM, fun h => hc 0 (by rw [h, zero_smul]), ?_, ?_⟩
  · rw [map_sub, map_smul, smul_eq_mul]; field_simp; ring
  · intro w hw
    rw [← eq_span h2 hu0 hc hu hvM] at hw
    obtain ⟨s, t, e⟩ := Submodule.mem_span_pair.1 hw
    exact ⟨s, t, e.symm⟩

lemma exists_orth [FiniteDimensional F V] (h6 : finrank F V = 6) (g : Fin 5 → V) :
    ∃ z, z ≠ 0 ∧ ∀ i, B (g i) z = 0 := by
  let f : V →ₗ[F] (Fin 5 → F) := LinearMap.pi fun i => B (g i)
  have : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [h6])
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  exact ⟨z, hz0, fun i => congrFun (LinearMap.mem_ker.1 hz) i⟩

lemma par_self (hB : ∀ x y, B x y = B y x) {P E v : V} (hP : B P P = 0) (hE : B E E = 0)
    (hPE : B P E = 1) (h1 : B P v = 0) (h2 : B E v = 0) : B (par B P E v) (par B P E v) = 0 := by
  simp only [par, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hP, hE, hB E P, hPE, h1, h2, hB v P, hB v E, h1, h2]
  linear_combination B v v * seven

lemma par_left {P E v : V} (hP : B P P = 0)
    (hPE : B P E = 1) (h1 : B P v = 0) : B P (par B P E v) = 1 := by
  simp only [par, map_add, map_smul, smul_eq_mul]; rw [hP, hPE, h1]; ring

lemma ne_of_pair {P X : V} (h : B P X = 1) : X ≠ 0 := by
  rintro rfl; simp at h

/-- `par` determines its parameter. -/
lemma par_inj {P E v w : V} (hPE : B E P = 1) (h1 : B E v = 0) (h2 : B E w = 0)
    (h : par B P E v = par B P E w) : v = w := by
  unfold par at h
  have h3 : v + (3 * B v v) • P = w + (3 * B w w) • P := by
    rw [add_assoc, add_assoc] at h; exact add_left_cancel h
  have h4 := congrArg (B E) h3
  simp only [map_add, map_smul, smul_eq_mul, h1, h2, hPE, zero_add, mul_one] at h4
  rw [h4] at h3; exact add_right_cancel h3

lemma scale_one {P X Y : V} {c : F} (hX : B P X = 1) (hY : B P Y = 1) (h : Y = c • X) : Y = X := by
  rw [h, map_smul, hX, smul_eq_mul, mul_one] at hY; rw [h, hY, one_smul]

namespace Rules
variable (R : Rules B L)
include R

/-- No spread contains two different lines that meet. -/
lemma noorth {P X Y : V} (hP : Pt B P) (hX : Pt B X) (hY : Pt B Y)
    (h1 : Perp B X (L P)) (h2 : Perp B Y (L P)) (h : B X Y = 0) : ∃ c : F, Y = c • X := by
  by_contra hc
  push Not at hc
  exact R.meet X Y hX hY hc h P hP (R.symm _ _ hP hX h1) (R.symm _ _ hP hY h2)

lemma uniq {S T P X : V} (hS : Pt B S) (hT : Pt B T) (hP : Pt B P) (hX : Pt B X)
    (hST : ∀ c : F, T ≠ c • S)
    (h1 : Perp B P (L S)) (h2 : Perp B P (L T)) (h3 : Perp B X (L S)) (h4 : Perp B X (L T))
    (h5 : B P S ≠ 0) (h6 : B P T ≠ 0) : B P X = 0 := by
  by_cases h0 : B S T = 0
  · exact (R.meet S T hS hT hST h0 P hP h1 h2).elim
  by_cases ha : Perp B T (L S)
  · exfalso
    have no : ∀ (Y : V) (c : F), B P Y ≠ 0 → P ≠ c • Y := by
      intro Y c hY hc
      have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hP.1 hc
      have : B P (c • Y) = 0 := by rw [← hc]; exact hP.2
      rw [map_smul, smul_eq_mul, mul_eq_zero] at this
      exact this.elim hc0 hY
    obtain ⟨c, hc | hc⟩ := R.joined S T hS hT hST ha P hP h1 h2
    · exact no _ _ h5 hc
    · exact no _ _ h6 hc
  · obtain ⟨z, hz, -, -, hu⟩ := R.apart S T hS hT h0 ha
    obtain ⟨c, rfl⟩ := hu P hP h1 h2
    obtain ⟨d, rfl⟩ := hu X hX h3 h4
    simp [hz.2]

variable [FiniteDimensional F V]

/-- The plane orthogonal to `P`, `E` and `L P`. -/
lemma plane (hB : ∀ x y, B x y = B y x) (h6 : finrank F V = 6) {P E : V} (hP : Pt B P)
    (hPE : B P E = 1) :
    ∃ φ : (F × F) →ₗ[F] V, Function.Injective φ ∧
      ∀ a, B P (φ a) = 0 ∧ B E (φ a) = 0 ∧ Perp B (φ a) (L P) := by
  have hne : ∃ x ∈ L P, x ≠ 0 := by
    have : L P ≠ ⊥ := by intro h; have := R.rank P hP; rw [h, finrank_bot] at this; omega
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    exact ⟨x, hx, hx0⟩
  obtain ⟨x, hx, hx0⟩ := hne
  obtain ⟨y, hy, -, -, hs⟩ := basis_of (R.rank P hP) (R.aniso P hP) hx hx0
  obtain ⟨w1, h10, h1⟩ := exists_orth (B := B) h6 ![P, E, x, y, 0]
  obtain ⟨w2, h20, h2⟩ := exists_orth (B := B) h6 ![P, E, x, y, w1]
  have key : ∀ w, B x w = 0 → B y w = 0 → Perp B w (L P) := by
    intro w h3 h4 l hl
    obtain ⟨s, t, rfl⟩ := hs l hl
    rw [map_add, map_smul, map_smul, hB w x, hB w y, h3, h4]; simp
  have n1 : B w1 w1 ≠ 0 := by
    intro h
    obtain ⟨c, rfl⟩ := R.noorth hP hP ⟨h10, h⟩ (R.self P hP) (key w1 (h1 2) (h1 3)) (h1 0)
    have := h1 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_smul, smul_eq_mul] at this
    rw [hB E P, hPE, mul_one] at this
    rw [this, zero_smul] at h10; exact h10 rfl
  let φ : (F × F) →ₗ[F] V :=
    (LinearMap.fst F F F).smulRight w1 + (LinearMap.snd F F F).smulRight w2
  have hφ : ∀ a, φ a = a.1 • w1 + a.2 • w2 := fun a => rfl
  have e1 : ∀ z, B z w1 = 0 → B z w2 = 0 → ∀ a, B z (φ a) = 0 := by
    intro z h3 h4 a; rw [hφ, map_add, map_smul, map_smul, h3, h4]; simp
  refine ⟨φ, ?_, fun a => ⟨e1 _ (h1 0) (h2 0) a, e1 _ (h1 1) (h2 1) a,
    key _ (e1 _ (h1 2) (h2 2) a) (e1 _ (h1 3) (h2 3) a)⟩⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨s, t⟩ h
  rw [hφ] at h
  have h3 := congrArg (B w1) h
  have h4 : B w1 w2 = 0 := h2 4
  simp only [map_add, map_smul, smul_eq_mul, h4, mul_zero, add_zero, map_zero, mul_eq_zero, n1,
    or_false] at h3
  subst h3
  simp only [zero_smul, zero_add, smul_eq_zero, h20, or_false] at h
  simp [h]

/-- **Every neighbour has a mate.** -/
theorem mate (hB : ∀ x y, B x y = B y x) (hnd : B.Nondegenerate) (h6 : finrank F V = 6)
    {P T : V} (hP : Pt B P) (hT : Pt B T) (hPT : B P T = 1) (hadj : Perp B P (L T)) :
    ∃ T', Pt B T' ∧ B P T' = 1 ∧ Perp B P (L T') ∧ T' ≠ T ∧
      ∀ l ∈ L T', ∃ s : F, ∃ l0 ∈ L T, l = l0 + s • P := by
  have hrefl : B.IsRefl := fun x y h => by rw [hB]; exact h
  have hTP : B T P = 1 := by rw [hB]; exact hPT
  have hTLP : Perp B T (L P) := R.symm _ _ hT hP hadj
  obtain ⟨φ, hφ, hφo⟩ := R.plane hB h6 hP hPT
  let τ : F × F → V := fun a => par B P T (φ a)
  have τ1 : ∀ a, B P (τ a) = 1 := fun a => par_left hP.2 hPT (hφo a).1
  have τp : ∀ a, Pt B (τ a) := fun a =>
    ⟨ne_of_pair (τ1 a), par_self hB hP.2 hT.2 hPT (hφo a).1 (hφo a).2.1⟩
  have τL : ∀ a, Perp B (τ a) (L P) := by
    intro a x hx
    simp only [τ, par, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hTLP x hx, (hφo a).2.2 x hx, R.self P hP x hx]; ring
  have τA : ∀ a, Perp B P (L (τ a)) := fun a => R.symm _ _ hP (τp a) (τL a)
  have τ0 : τ 0 = T := by simp [τ, par]
  let D : Submodule F V := Submodule.span F {P, T}
  have hDW : ∀ z, z ∈ B.orthogonal D ↔ B P z = 0 ∧ B T z = 0 := by
    intro z
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h
      exact ⟨h P (Submodule.subset_span (by simp)), h T (Submodule.subset_span (by simp))⟩
    · rintro ⟨h1, h2⟩ n hn
      obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hn
      show B _ z = 0
      simp [h1, h2]
  have hD2 : finrank F D = 2 := by
    apply span_pair_rank hP.1
    rintro c rfl
    rw [map_smul, hP.2, smul_zero] at hPT; exact zero_ne_one hPT
  let S : F × F → Submodule F V := fun a => D ⊔ L (τ a)
  have hS4 : ∀ a, finrank F (S a) = 4 := by
    intro a
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq D (L (τ a))
    have h2 : D ⊓ L (τ a) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro x ⟨hx, hx'⟩
      obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hx
      have h3 := τA a _ hx'
      rw [map_add, map_smul, map_smul, hP.2, hPT] at h3
      have h4 : t = 0 := by simpa using h3
      subst h4
      apply R.aniso _ (τp a) _ hx'
      simp [hP.2]
    rw [h2, finrank_bot, hD2, R.rank _ (τp a)] at h1
    exact h1
  have hSN : ∀ a z, z ∈ B.orthogonal (S a) ↔ (B P z = 0 ∧ B T z = 0) ∧ Perp B z (L (τ a)) := by
    intro a z
    rw [← hDW]
    simp only [LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h
      exact ⟨fun n hn => h n (Submodule.mem_sup_left hn), fun x hx => by
        rw [hB]; exact h x (Submodule.mem_sup_right hx)⟩
    · rintro ⟨h1, h2⟩ n hn
      obtain ⟨d, hd, l, hl, rfl⟩ := Submodule.mem_sup.1 hn
      have e1 : B d z = 0 := h1 d hd
      have e2 : B l z = 0 := by rw [hB]; exact h2 l hl
      show B (d + l) z = 0
      rw [map_add, LinearMap.add_apply, e1, e2, add_zero]
  have hSS : ∀ a, B.orthogonal (B.orthogonal (S a)) = S a := fun a =>
    LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl _
  have hSdec : ∀ a x, x ∈ S a → B P x = 0 → ∃ s : F, ∃ l0 ∈ L (τ a), x = l0 + s • P := by
    intro a x hx h
    obtain ⟨d, hd, l, hl, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hd
    simp only [map_add, map_smul, hP.2, hPT, τA a l hl] at h
    have h4 : t = 0 := by simpa using h
    subst h4
    exact ⟨s, l, hl, by rw [zero_smul, add_zero, add_comm]⟩
  -- the points `par P T (φ a + n)` with `n ∈ N a` lie in the spread of `τ a`
  have hX : ∀ a n, n ∈ B.orthogonal (S a) → Pt B (par B P T (φ a + n)) ∧
      B P (par B P T (φ a + n)) = 1 ∧ Perp B (par B P T (φ a + n)) (L (τ a)) := by
    intro a n hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := (hSN a n).1 hn
    have e1 : B P (φ a + n) = 0 := by rw [map_add, (hφo a).1, h1, add_zero]
    have e2 : B T (φ a + n) = 0 := by rw [map_add, (hφo a).2.1, h2, add_zero]
    have e3 := par_left (E := T) hP.2 hPT e1
    refine ⟨⟨ne_of_pair e3, par_self hB hP.2 hT.2 hPT e1 e2⟩, e3, fun l hl => ?_⟩
    have h4 := R.self _ (τp a) l hl
    have h5 := τA a l hl
    have h6 := h3 l hl
    simp only [τ, par, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h5, mul_zero, add_zero] at h4 ⊢
    rw [h6, add_zero]; exact h4
  obtain ⟨a, ha, hNa⟩ := mate_abs B hB (B.orthogonal D)
    (by rw [LinearMap.BilinForm.finrank_orthogonal hnd, h6, hD2]) φ hφ
    (fun a => (hDW _).2 ⟨(hφo a).1, (hφo a).2.1⟩)
    (fun a => B.orthogonal (S a))
    (fun a z hz => (hDW z).2 ((hSN a z).1 hz).1)
    (fun a => by rw [LinearMap.BilinForm.finrank_orthogonal hnd, h6, hS4])
    (by
      intro a a' n n' hn hn' e
      by_contra hne
      obtain ⟨x1, x2, x3⟩ := hX a n hn
      obtain ⟨-, -, x3'⟩ := hX a' n' hn'
      rw [← e] at x3'
      have h := R.uniq (τp a) (τp a') hP x1 (by
        intro c hc
        exact hne (hφ (par_inj hTP (hφo a).2.1 (hφo a').2.1
          (scale_one (τ1 a) (τ1 a') hc).symm)))
        (τA a) (τA a') x3 x3' (by rw [τ1]; exact one_ne_zero) (by rw [τ1]; exact one_ne_zero)
      rw [x2] at h; exact one_ne_zero h)
    (by
      intro a n hn h0
      obtain ⟨x1, x2, x3⟩ := hX a n hn
      obtain ⟨⟨h1, h2⟩, h3⟩ := (hSN a n).1 hn
      have h4 : B (τ a) (par B P T (φ a + n)) = 0 := by
        simp only [τ, par, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul]
        rw [hP.2, hT.2, hPT, hTP, hB (φ a) P, hB (φ a) T, hB n (φ a), (hφo a).1, (hφo a).2.1,
          h1, h2, h0]
        linear_combination (B (φ a) (φ a) + B (φ a) n) * seven
      obtain ⟨c, hc⟩ := R.noorth (τp a) (τp a) x1 (R.self _ (τp a)) x3 h4
      have := par_inj hTP (by rw [map_add, (hφo a).2.1, h2, add_zero]) (hφo a).2.1
        (scale_one (τ1 a) x2 hc)
      simpa using this)
    (by
      intro a e heW hen hee
      obtain ⟨h1, h2⟩ := (hDW e).1 heW
      have h3 : e ∈ S a := by
        rw [← hSS a, LinearMap.BilinForm.mem_orthogonal_iff]
        intro n hn
        show B n e = 0
        rw [hB]; exact hen n hn
      obtain ⟨s, l, hl, rfl⟩ := hSdec a e h3 h1
      have h4 : B l l = 0 := by
        have h5 := τA a l hl
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hB l P, h5, hP.2] at hee
        simpa using hee
      have := R.aniso _ (τp a) l hl h4
      subst this
      rw [zero_add, map_smul, hTP, smul_eq_mul, mul_one] at h2
      rw [h2]; simp) 0
  have hSa : S a = S 0 := by
    rw [← hSS a, ← hSS 0]; exact congrArg _ hNa
  refine ⟨τ a, τp a, τ1 a, τA a, ?_, ?_⟩
  · intro h
    apply ha
    apply hφ
    exact par_inj hTP (hφo a).2.1 (hφo 0).2.1 (h.trans τ0.symm)
  · intro l hl
    have h1 : l ∈ S 0 := by rw [← hSa]; exact Submodule.mem_sup_right hl
    have := hSdec 0 l h1 (τA a l hl)
    rwa [τ0] at this

/-- A mate shares a vector of `L T`, and its other direction is moved along `P`. -/
theorem mate_vector (hB : ∀ x y, B x y = B y x) {P T T' : V} (hP : Pt B P) (hT : Pt B T)
    (hT' : Pt B T') (hPT : B P T = 1) (hPT' : B P T' = 1) (hadj : Perp B P (L T))
    (hadj' : Perp B P (L T')) (hne : T' ≠ T)
    (hdec : ∀ l ∈ L T', ∃ s : F, ∃ l0 ∈ L T, l = l0 + s • P) :
    ∃ u, u ≠ 0 ∧ u ∈ L T ∧ u ∈ L T' ∧
      ∀ v ∈ L T, v ≠ 0 → B u v = 0 → ∃ b : F, b ≠ 0 ∧ v + b • P ∈ L T' := by
  have hTP : B T P = 1 := by rw [hB]; exact hPT
  have hnp : ∀ c : F, T' ≠ c • T := fun c hc => hne (scale_one hPT hPT' hc)
  -- a nonzero vector of `L T'` orthogonal to `T`
  obtain ⟨u, hu0, hu', huT⟩ : ∃ u, u ≠ 0 ∧ u ∈ L T' ∧ B T u = 0 := by
    have : L T' ≠ ⊥ := by intro h; have := R.rank T' hT'; rw [h, finrank_bot] at this; omega
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    by_cases h : B T x = 0
    · exact ⟨x, hx0, hx, h⟩
    obtain ⟨y, hy, hy0, hxy, -⟩ := basis_of (R.rank T' hT') (R.aniso T' hT') hx hx0
    refine ⟨B T x • y - B T y • x, ?_, (L T').sub_mem ((L T').smul_mem _ hy)
      ((L T').smul_mem _ hx), ?_⟩
    · intro h0
      have h1 := congrArg (B y) h0
      rw [map_sub, map_smul, map_smul, hB y x, hxy, smul_zero, sub_zero, map_zero, smul_eq_mul,
        mul_eq_zero] at h1
      exact h1.elim h (fun h => hy0 (R.aniso T' hT' y hy h))
    · simp only [map_sub, map_smul, smul_eq_mul]; ring
  have huL : u ∈ L T := by
    obtain ⟨s, l0, hl0, h⟩ := hdec u hu'
    have : B T u = s := by
      rw [h, map_add, map_smul, R.self T hT l0 hl0, hTP]; simp
    rw [huT] at this; subst this
    rw [h]; simpa using hl0
  refine ⟨u, hu0, huL, hu', fun v hv hv0 huv => ?_⟩
  obtain ⟨y, hy, hy0, huy, -⟩ := basis_of (R.rank T' hT') (R.aniso T' hT') hu' hu0
  obtain ⟨s, l0, hl0, h⟩ := hdec y hy
  obtain ⟨v', hv', hv0', huv', hsp⟩ := basis_of (R.rank T hT) (R.aniso T hT) huL hu0
  have huu : B u u ≠ 0 := fun h => hu0 (R.aniso T hT u huL h)
  have ort : ∀ w ∈ L T, B u w = 0 → ∃ t : F, w = t • v' := by
    intro w hw hw0
    obtain ⟨p, t, rfl⟩ := hsp w hw
    rw [map_add, map_smul, map_smul, huv', smul_zero, add_zero, smul_eq_mul, mul_eq_zero] at hw0
    exact ⟨t, by rw [hw0.resolve_right huu]; simp⟩
  have hl0u : B u l0 = 0 := by
    have h1 : B u P = 0 := by rw [hB]; exact hadj u huL
    rw [h, map_add, map_smul, h1] at huy; simpa using huy
  obtain ⟨k, hk⟩ := ort v hv huv
  obtain ⟨m, hm⟩ := ort l0 hl0 hl0u
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [hm, zero_smul, zero_add] at h
    apply hy0
    apply R.aniso T' hT' y hy
    rw [h]; simp [hP.2]
  have hk0 : k ≠ 0 := by rintro rfl; rw [zero_smul] at hk; exact hv0 hk
  have hmem : v + (k * m⁻¹ * s) • P ∈ L T' := by
    have : v + (k * m⁻¹ * s) • P = (k * m⁻¹) • y := by
      rw [h, smul_add, smul_smul, hm, smul_smul, inv_mul_cancel_right₀ hm0, ← hk]
    rw [this]; exact (L T').smul_mem _ hy
  refine ⟨_, ?_, hmem⟩
  intro hb
  rw [hb, zero_smul, add_zero] at hmem
  -- otherwise the two planes agree, and `T`, `T'`, `P` are all common to `T` and `T'`
  have hvu : ∀ c : F, v ≠ c • u := by
    rintro c rfl
    rw [map_smul, smul_eq_mul, mul_eq_zero] at huv
    rcases huv with h | h
    · rw [h, zero_smul] at hv0; exact hv0 rfl
    · exact huu h
  have hLL : L T = L T' := (eq_span (R.rank T hT) hu0 hvu huL hv).symm.trans
    (eq_span (R.rank T' hT') hu0 hvu hu' hmem)
  have h1 := R.uniq hT hT' hP hT hnp hadj hadj' (R.self T hT) (by rw [← hLL]; exact R.self T hT)
    (by rw [hPT]; exact one_ne_zero) (by rw [hPT']; exact one_ne_zero)
  rw [hPT] at h1; exact one_ne_zero h1

/-- Two planes `⟨u, v + P₁⟩` and `⟨u, v + P₂⟩` of different lines force `B P₁ P₂ = -2 B v v`. -/
theorem gram (hB : ∀ x y, B x y = B y x) (hnd : B.Nondegenerate) (h6 : finrank F V = 6)
    {u v P Q S T : V} (hu : B u u ≠ 0) (hv : B v v ≠ 0) (huv : B u v = 0)
    (hP : Pt B P) (hQ : Pt B Q) (huP : B u P = 0) (huQ : B u Q = 0) (hvP : B v P = 0)
    (hvQ : B v Q = 0) (hPQ : B P Q ≠ 0)
    (hS : Pt B S) (hT : Pt B T) (hST : ∀ c : F, T ≠ c • S)
    (h1 : u ∈ L S) (h2 : v + P ∈ L S) (h3 : u ∈ L T) (h4 : v + Q ∈ L T) :
    B P Q = - 2 * B v v := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hrefl : B.IsRefl := fun x y h => by rw [hB]; exact h
  have gen : ∀ X Z, Pt B X → Pt B Z → B u X = 0 → B v X = 0 → u ∈ L Z → v + X ∈ L Z →
      ∀ m, B u m = 0 → B (v + X) m = 0 → Perp B m (L Z) := by
    intro X Z hX hZ h1 h2 h3 h4 m hm1 hm2 l hl
    have hnc : ∀ c : F, v + X ≠ c • u := by
      intro c hc
      have e1 := congrArg (B v) hc
      rw [map_add, map_smul, hB v u, huv, h2, smul_zero, add_zero] at e1
      exact hv e1
    rw [← eq_span (R.rank Z hZ) hu0 hnc h3 h4] at hl
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hl
    rw [map_add, map_smul, map_smul, hB m u, hB m (v + X), hm1, hm2]; simp
  have gS := gen P S hP hS huP hvP h1 h2
  have gT := gen Q T hQ hT huQ hvQ h3 h4
  -- a common singular point always exists
  obtain ⟨z, hz, z1, z2, z3⟩ : ∃ z, Pt B z ∧ B u z = 0 ∧ B (v + P) z = 0 ∧ B (v + Q) z = 0 := by
    obtain ⟨x, x0, hx⟩ := exists_orth (B := B) h6 ![u, v + P, v + Q, 0, 0]
    obtain ⟨y, y0, hy⟩ := exists_orth (B := B) h6 ![u, v + P, v + Q, x, 0]
    obtain ⟨w, w0, hw⟩ := exists_orth (B := B) h6 ![u, v + P, v + Q, x, y]
    by_cases nx : B x x = 0
    · exact ⟨x, ⟨x0, nx⟩, hx 0, hx 1, hx 2⟩
    by_cases ny : B y y = 0
    · exact ⟨y, ⟨y0, ny⟩, hy 0, hy 1, hy 2⟩
    by_cases nw : B w w = 0
    · exact ⟨w, ⟨w0, nw⟩, hw 0, hw 1, hw 2⟩
    obtain ⟨s, t, e⟩ := conic _ _ _ nx ny nw
    have xy : B x y = 0 := hy 3
    have xw : B x w = 0 := hw 3
    have yw : B y w = 0 := hw 4
    have lin : ∀ g, B g x = 0 → B g y = 0 → B g w = 0 → B g (s • x + t • y + w) = 0 := by
      intro g g1 g2 g3
      rw [map_add, map_add, map_smul, map_smul, g1, g2, g3]; simp
    refine ⟨s • x + t • y + w, ⟨?_, ?_⟩, lin _ (hx 0) (hy 0) (hw 0), lin _ (hx 1) (hy 1) (hw 1),
      lin _ (hx 2) (hy 2) (hw 2)⟩
    · intro h
      have := congrArg (B w) h
      simp only [map_add, map_smul, hB w x, hB w y, xw, yw, map_zero, smul_zero, zero_add] at this
      exact nw this
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hB w x, hB w y, hB y x, xy, xw, yw]
      linear_combination e
  have hSTo : B S T ≠ 0 := fun h => R.meet S T hS hT hST h z hz (gS z z1 z2) (gT z z1 z3)
  have hna : ¬ Perp B T (L S) := by
    intro ha
    have hb : Perp B S (L T) := R.symm _ _ hS hT ha
    obtain ⟨m, m0, hm⟩ := exists_orth (B := B) h6 ![u, v + P, v + Q, S, T]
    have mS : B S m = 0 := hm 3
    have mT : B T m = 0 := hm 4
    have pS := gS m (hm 0) (hm 1)
    have pT := gT m (hm 0) (hm 2)
    by_cases nm : B m m = 0
    · obtain ⟨c, rfl | rfl⟩ := R.joined S T hS hT hST ha m ⟨m0, nm⟩ pS pT
      · rw [map_smul, hB T S, smul_eq_mul, mul_eq_zero] at mT
        rcases mT with h | h
        · rw [h, zero_smul] at m0; exact m0 rfl
        · exact hSTo h
      · rw [map_smul, smul_eq_mul, mul_eq_zero] at mS
        rcases mS with h | h
        · rw [h, zero_smul] at m0; exact m0 rfl
        · exact hSTo h
    · let k : F := 3 * B m m * (B S T)⁻¹
      have hk : k * B S T = 3 * B m m := by simp only [k]; field_simp
      have y1 : B (S + k • T + m) m = B m m := by
        simp [mS, mT]
      have y2 : B (S + k • T + m) (S + k • T + m) = 0 := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hB m S, hB m T, hB T S, mS, mT, hS.2, hT.2]
        linear_combination 2 * hk + B m m * seven
      have y3 : S + k • T + m ≠ 0 := by
        intro h; rw [h] at y1; simp at y1; exact nm y1.symm
      have y4 : Perp B (S + k • T + m) (L S) := by
        intro l hl
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
        rw [R.self S hS l hl, ha l hl, pS l hl]; simp
      have y5 : Perp B (S + k • T + m) (L T) := by
        intro l hl
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
        rw [R.self T hT l hl, hb l hl, pT l hl]; simp
      obtain ⟨c, h | h⟩ := R.joined S T hS hT hST ha _ ⟨y3, y2⟩ y4 y5
      · rw [h, map_smul, LinearMap.smul_apply, mS, smul_zero] at y1; exact nm y1.symm
      · rw [h, map_smul, LinearMap.smul_apply, mT, smul_zero] at y1; exact nm y1.symm
  obtain ⟨z0, -, -, -, hun⟩ := R.apart S T hS hT hSTo hna
  -- `z` is orthogonal to everything orthogonal to `u`, `v + P`, `v + Q`
  have hrad : ∀ m, B u m = 0 → B (v + P) m = 0 → B (v + Q) m = 0 → B m z = 0 := by
    intro m m1 m2 m3
    by_contra hmz
    let k : F := 3 * B m m * (B m z)⁻¹
    have hk : k * B m z = 3 * B m m := by simp only [k]; field_simp
    have y2 : B (m + k • z) (m + k • z) = 0 := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hB z m, hz.2]
      linear_combination 2 * hk + B m m * seven
    have y3 : B (m + k • z) z = B m z := by simp [hz.2]
    have y0 : m + k • z ≠ 0 := by intro h; rw [h] at y3; simp at y3; exact hmz y3.symm
    have lin : ∀ g, B g m = 0 → B g z = 0 → B g (m + k • z) = 0 := by
      intro g g1 g2; rw [map_add, map_smul, g1, g2]; simp
    obtain ⟨c, hc⟩ := hun _ ⟨y0, y2⟩ (gS _ (lin _ m1 z1) (lin _ m2 z2))
      (gT _ (lin _ m1 z1) (lin _ m3 z3))
    obtain ⟨d, hd⟩ := hun z hz (gS z z1 z2) (gT z z1 z3)
    have hzz := hz.2
    have d0 : d ≠ 0 := by rintro rfl; rw [zero_smul] at hd; exact hz.1 hd
    have : B z0 z0 = 0 := by
      rw [hd] at hzz
      simpa [d0] using hzz
    rw [hc, hd] at y3
    rw [← hd] at y3
    apply hmz; rw [← y3, hd]; simp [this]
  -- so `z` is a combination of these three vectors
  have hzs : z ∈ Submodule.span F {u, v + P, v + Q} := by
    rw [← LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl (Submodule.span F {u, v + P, v + Q}),
      LinearMap.BilinForm.mem_orthogonal_iff]
    intro m hm
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hm
    exact hrad m (hm _ (Submodule.subset_span (by simp))) (hm _ (Submodule.subset_span (by simp)))
      (hm _ (Submodule.subset_span (by simp)))
  obtain ⟨a, b, c, rfl⟩ := Submodule.mem_span_triple.1 hzs
  simp only [map_add, map_smul, LinearMap.add_apply, smul_eq_mul, hB P v, hB Q v, hB v u, hB P u, hB Q u,
    hB Q P, huv, huP, huQ, hvP, hvQ, hP.2, hQ.2] at z1 z2 z3
  have ha : a = 0 := by
    have : a * B u u = 0 := by linear_combination z1
    exact (mul_eq_zero.1 this).resolve_right hu
  have e2 : b * B v v + c * (B v v + B P Q) = 0 := by linear_combination z2
  have e3 : b * (B v v + B P Q) + c * B v v = 0 := by linear_combination z3
  have hg : B P Q * (B P Q + 2 * B v v) = 0 := by
    have f1 : b * (B P Q * (B P Q + 2 * B v v)) = 0 := by
      linear_combination (B v v + B P Q) * e3 - B v v * e2
    have f2 : c * (B P Q * (B P Q + 2 * B v v)) = 0 := by
      linear_combination (B v v + B P Q) * e2 - B v v * e3
    by_contra hne
    have hb := (mul_eq_zero.1 f1).resolve_right hne
    have hc := (mul_eq_zero.1 f2).resolve_right hne
    apply hz.1; rw [ha, hb, hc]; simp
  have := (mul_eq_zero.1 hg).resolve_left hPQ
  linear_combination this

/-- **Main theorem, abstract form.** -/
theorem impossible (hB : ∀ x y, B x y = B y x) (hnd : B.Nondegenerate) (h6 : finrank F V = 6)
    (hex : ∃ T, Pt B T) : False := by
  classical
  obtain ⟨T, hT⟩ := hex
  have hbot : L T ≠ ⊥ := by intro h; have := R.rank T hT; rw [h, finrank_bot] at this; omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨y, hy, hy0, hxy, hsp⟩ := basis_of (R.rank T hT) (R.aniso T hT) hx hx0
  have nx : B x x ≠ 0 := fun h => hx0 (R.aniso T hT x hx h)
  have ny : B y y ≠ 0 := fun h => hy0 (R.aniso T hT y hy h)
  have Tx := R.self T hT x hx
  have Ty := R.self T hT y hy
  -- a neighbour `E` of `T`
  obtain ⟨E, hE, hTE, hEL⟩ : ∃ E, Pt B E ∧ B T E = 1 ∧ Perp B E (L T) := by
    obtain ⟨f, hf⟩ : ∃ f, B T f ≠ 0 := by
      by_contra h
      push Not at h
      exact hT.1 (hnd.1 T h)
    let e := f - ((B x x)⁻¹ * B f x) • x - ((B y y)⁻¹ * B f y) • y
    have e1 : B T e = B T f := by simp [e, Tx, Ty]
    have e2 : B e x = 0 := by
      simp only [e, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hB y x, hxy]
      field_simp; ring
    have e3 : B e y = 0 := by
      simp only [e, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hxy]
      field_simp; ring
    let E0 := (B T f)⁻¹ • e
    have f1 : B T E0 = 1 := by simp only [E0, map_smul, e1, smul_eq_mul]; field_simp
    have f2 : B T (E0 + (3 * B E0 E0) • T) = 1 := by simp [f1, hT.2]
    refine ⟨E0 + (3 * B E0 E0) • T, ⟨ne_of_pair f2, ?_⟩, f2, ?_⟩
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hB E0 T, f1, hT.2]
      linear_combination B E0 E0 * seven
    · intro l hl
      obtain ⟨s, t, rfl⟩ := hsp l hl
      simp [E0, e2, e3, Tx, Ty]
  have hET : B E T = 1 := by rw [hB]; exact hTE
  obtain ⟨φ, hφ, hφo⟩ := R.plane hB h6 hT hTE
  let ρ : F × F → V := fun a => par B T E (φ a)
  have ρ1 : ∀ a, B T (ρ a) = 1 := fun a => par_left hT.2 hTE (hφo a).1
  have ρ1' : ∀ a, B (ρ a) T = 1 := fun a => by rw [hB]; exact ρ1 a
  have ρp : ∀ a, Pt B (ρ a) := fun a =>
    ⟨ne_of_pair (ρ1 a), par_self hB hT.2 hE.2 hTE (hφo a).1 (hφo a).2.1⟩
  have ρL : ∀ a, Perp B (ρ a) (L T) := by
    intro a l hl
    simp only [ρ, par, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hEL l hl, (hφo a).2.2 l hl, R.self T hT l hl]; ring
  have ρne : ∀ a b, a ≠ b → ∀ c : F, ρ b ≠ c • ρ a := by
    intro a b hab c hc
    exact hab (hφ (par_inj hET (hφo a).2.1 (hφo b).2.1 (scale_one (ρ1 a) (ρ1 b) hc).symm))
  -- the eight directions of `L T`
  let rep : Option F → V := fun k => k.elim x (fun t => t • x + y)
  have rep0 : ∀ k, rep k ≠ 0 := by
    rintro (_ | t) h
    · exact hx0 h
    · have := congrArg (B y) (show t • x + y = 0 from h)
      rw [map_add, map_smul, hB y x, hxy, smul_zero, zero_add, map_zero] at this
      exact ny this
  have repL : ∀ k, rep k ∈ L T := by
    rintro (_ | t)
    · exact hx
    · exact (L T).add_mem ((L T).smul_mem _ hx) hy
  have all : ∀ a, ∃ k : Option F, ∃ T', Pt B T' ∧ B (ρ a) T' = 1 ∧ Perp B (ρ a) (L T') ∧
      T' ≠ T ∧ rep k ∈ L T' ∧
      ∀ v ∈ L T, v ≠ 0 → B (rep k) v = 0 → ∃ b : F, b ≠ 0 ∧ v + b • ρ a ∈ L T' := by
    intro a
    obtain ⟨T', t1, t2, t3, t4, t5⟩ := R.mate hB hnd h6 (ρp a) hT (ρ1' a) (ρL a)
    obtain ⟨u, u0, u1, u2, u3⟩ :=
      R.mate_vector hB (ρp a) hT t1 (ρ1' a) t2 (ρL a) t3 t4 t5
    obtain ⟨k, m, hm, hk⟩ : ∃ k : Option F, ∃ m : F, m ≠ 0 ∧ u = m • rep k := by
      obtain ⟨s, t, rfl⟩ := hsp u u1
      by_cases ht : t = 0
      · subst ht
        refine ⟨none, s, ?_, by simp [rep]⟩
        rintro rfl; simp at u0
      · refine ⟨some (t⁻¹ * s), t, ht, ?_⟩
        show _ = t • ((t⁻¹ * s) • x + y)
        rw [smul_add, smul_smul, mul_inv_cancel_left₀ ht]
    subst hk
    exact ⟨k, T', t1, t2, t3, t4, ((L T').smul_mem_iff hm).1 u2, fun v v1 v2 v3 =>
      u3 v v1 v2 (by rw [map_smul, LinearMap.smul_apply, v3, smul_zero])⟩
  choose κ M M1 M2 M3 M4 M5 M6 using all
  -- five of the 49 neighbours use the same direction
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (Finset.univ : Finset (F × F))) (t := (Finset.univ : Finset (Option F))) (f := κ) (n := 4)
    (fun _ _ => Finset.mem_univ _) (by simp [ZMod.card])
  obtain ⟨g⟩ : Nonempty (Fin 5 ↪ {a // κ a = k}) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_subtype]; exact hk
  obtain ⟨v, hv, hv0, huv, -⟩ := basis_of (R.rank T hT) (R.aniso T hT) (repL k) (rep0 k)
  set u := rep k with hu
  have nu : B u u ≠ 0 := fun h => rep0 k (R.aniso T hT u (repL k) h)
  have nv : B v v ≠ 0 := fun h => hv0 (R.aniso T hT v hv h)
  have hb : ∀ i : Fin 5, ∃ b : F, b ≠ 0 ∧ v + b • ρ (g i) ∈ L (M (g i)) := fun i =>
    M6 (g i) v hv hv0 (by rw [(g i).2]; exact huv)
  choose b b0 hbL using hb
  let p : Fin 5 → V := fun i => b i • ρ (g i)
  have pu : ∀ i, B u (p i) = 0 := fun i => by
    simp only [p]; rw [map_smul, hB u, ρL _ u (repL k), smul_zero]
  have pv : ∀ i, B v (p i) = 0 := fun i => by
    simp only [p]; rw [map_smul, hB v, ρL _ v hv, smul_zero]
  have pp : ∀ i, Pt B (p i) := fun i =>
    ⟨smul_ne_zero (b0 i) (ρp _).1, by simp [p, (ρp _).2]⟩
  have pg : ∀ i j, i ≠ j → B (p i) (p j) = -2 * B v v := by
    intro i j hij
    have hgij : (g i).1 ≠ (g j).1 := fun h => hij (g.injective (Subtype.ext h))
    have hρ : B (ρ (g i)) (ρ (g j)) ≠ 0 := by
      intro h
      obtain ⟨c, hc⟩ := R.noorth hT (ρp _) (ρp _) (ρL _) (ρL _) h
      exact ρne _ _ hgij c hc
    have mu : ∀ i, u ∈ L (M (g i)) := fun i => by
      have := M5 (g i); rw [(g i).2] at this; exact this
    refine R.gram hB hnd h6 nu nv huv (pp i) (pp j) (pu i) (pu j) (pv i) (pv j) ?_
      (M1 (g i)) (M1 (g j)) ?_ (mu i) (hbL i) (mu j) (hbL j)
    · simp [p, b0 i, b0 j, hρ]
    · -- the two mates are different lines
      intro c hc
      have a1 : Perp B T (L (ρ (g i))) := R.symm _ _ hT (ρp _) (ρL _)
      have a2 : Perp B T (L (ρ (g j))) := R.symm _ _ hT (ρp _) (ρL _)
      have a3 : Perp B (M (g j)) (L (ρ (g j))) := R.symm _ _ (M1 _) (ρp _) (M3 _)
      have a4 : Perp B (M (g j)) (L (ρ (g i))) := by
        intro l hl
        rw [hc, map_smul, LinearMap.smul_apply, R.symm _ _ (M1 _) (ρp _) (M3 (g i)) l hl, smul_zero]
      have a5 := R.uniq (ρp (g i)) (ρp (g j)) hT (M1 (g j)) (ρne _ _ hgij) a1 a2 a4 a3
        (by rw [ρ1]; exact one_ne_zero) (by rw [ρ1]; exact one_ne_zero)
      obtain ⟨d, hd⟩ := R.noorth (ρp (g j)) hT (M1 (g j)) a2 a3 a5
      exact M4 (g j) (scale_one (ρ1' _) (M2 _) hd)
  -- but `u`, `v` and the five points would be seven independent vectors
  have hli : LinearIndependent F (Fin.cons u (Fin.cons v p) : Fin 7 → V) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • u + (c 1 • v + ∑ i : Fin 5, c i.succ.succ • p i) = 0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hc; exact hc
    have cu : c 0 = 0 := by
      have := congrArg (B u) hc'
      simp only [map_add, map_smul, map_sum, pu, huv, smul_zero, Finset.sum_const_zero, add_zero,
        map_zero, smul_eq_mul, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_right nu
    have cv : c 1 = 0 := by
      have := congrArg (B v) hc'
      simp only [map_add, map_smul, map_sum, pv, hB v u, huv, smul_zero, Finset.sum_const_zero,
        add_zero, zero_add, map_zero, smul_eq_mul, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_right nv
    rw [cu, cv, zero_smul, zero_smul, zero_add, zero_add] at hc'
    have cj : ∀ j : Fin 5, ∑ i : Fin 5, c i.succ.succ = c j.succ.succ := by
      intro j
      have h1 := congrArg (B (p j)) hc'
      rw [map_sum, map_zero] at h1
      have h2 : ∀ i, B (p j) (c i.succ.succ • p i) =
          (-2 * B v v) * (c i.succ.succ - if i = j then c j.succ.succ else 0) := by
        intro i
        rw [map_smul, smul_eq_mul]
        split_ifs with h
        · subst h; rw [(pp i).2]; ring
        · rw [pg j i (Ne.symm h)]; ring
      simp_rw [h2] at h1
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j] at h1
      have h3 : (-2 * B v v : F) ≠ 0 := mul_ne_zero (by decide) nv
      have := (mul_eq_zero.1 h1).resolve_left h3
      simpa [sub_eq_zero] using this
    have tot : ∑ i : Fin 5, c i.succ.succ = 0 := by
      have h1 : ∑ j : Fin 5, ∑ i : Fin 5, c i.succ.succ = ∑ j : Fin 5, c j.succ.succ :=
        Finset.sum_congr rfl fun j _ => cj j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have : ∀ s : F, ((5 : ℕ) : F) * s = s → s = 0 := by decide
      exact this _ h1
    intro i
    refine Fin.cases cu (fun i => Fin.cases cv (fun i => ?_) i) i
    rw [← cj i, tot]
  have := hli.fintype_card_le_finrank
  rw [h6] at this; simp at this

end Rules
end
end RegularSpread
