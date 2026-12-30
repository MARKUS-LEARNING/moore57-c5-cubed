import Moore125Search.Search
import Moore125.Pattern
/-! # The search is correct: if every part is dead, there is no five-step table -/
namespace Moore57.Search

theorem tb (n i j : Nat) : (n ||| 1 <<< i).testBit j = (n.testBit j || decide (i = j)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem mem_add (m : M) {a b c d : Nat} (hb : b < 10) (hd : d < 10) :
    (m.add a b).mem c d = true ↔ m.mem c d = true ∨ (c = a ∧ d = b) := by
  unfold M.add M.mem
  by_cases h1 : a < 5 <;> by_cases h2 : c < 5 <;> simp only [h1, h2, ite_true, ite_false, tb, Bool.or_eq_true, decide_eq_true_eq]
  · exact or_congr_right (by omega)
  · exact (or_iff_left (by omega)).symm
  · exact (or_iff_left (by omega)).symm
  · exact or_congr_right (by omega)

/-- five-step rules on the numbers below 10 -/
structure Good (op : Nat → Nat → Nat) : Prop where
  lt : ∀ a < 10, ∀ b < 10, op a b < 10
  e1 : ∀ a < 10, ∀ b < 10, op (op b (op a b)) (op (op a b) (op b (op a b))) = a
  e2 : ∀ a < 10, ∀ b < 10, op (op (op a b) (op b (op a b))) a = b
  inj : ∀ a < 10, ∀ b < 10, ∀ b' < 10, op a b = op a b' → b = b'
  anti : ∀ a < 10, op a a ≠ a

/-- the used pairs are closed under the five steps, and only involve named symbols -/
structure Inv (op : Nat → Nat → Nat) (s : St) : Prop where
  k10 : s.k ≤ 10
  i1 : ∀ a < 10, ∀ b < 10, s.u1.mem a b = true → a < s.k ∧ b < s.k ∧ op a b < s.k ∧ s.u1.mem b (op a b) = true
  i2 : ∀ a < 10, ∀ c < 10, s.u2.mem a c = true → ∃ b < 10, s.u1.mem a b = true ∧ op a b = c

/-- rename one symbol -/
theorem rename {op : Nat → Nat → Nat} (G : Good op) {s : St} (I : Inv op s) {x y : Nat} (hx : x < s.k) (hy : y < s.k) :
    ∃ op', Good op' ∧ Inv op' { s with k := max s.k (op' x y + 1) } ∧ op' x y ≤ s.k ∧ op' x y < 10 ∧
      ∀ a < s.k, ∀ b < s.k, op a b < s.k → op' a b = op a b := by
  have hk := I.k10
  have hv := G.lt x (by omega) y (by omega)
  by_cases h : op x y < s.k
  · refine ⟨op, G, ?_, by omega, by omega, fun _ _ _ _ _ => rfl⟩
    rw [max_eq_left (by omega)]; exact I
  let σ := Equiv.swap (op x y) s.k
  have hσ : ∀ a < s.k, σ a = a := fun a ha => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hσσ : ∀ a, σ (σ a) = a := fun a => Equiv.swap_apply_self _ _ a
  have hlt : ∀ a < 10, σ a < 10 := by
    intro a ha
    by_cases e1 : a = op x y
    · rw [e1, show σ (op x y) = s.k from Equiv.swap_apply_left _ _]; omega
    by_cases e2 : a = s.k
    · rw [e2, show σ s.k = op x y from Equiv.swap_apply_right _ _]; omega
    rw [show σ a = a from Equiv.swap_apply_of_ne_of_ne e1 e2]; exact ha
  let op' : Nat → Nat → Nat := fun a b => σ (op (σ a) (σ b))
  have hxy : op' x y = s.k := by
    change σ (op (σ x) (σ y)) = _
    rw [hσ x hx, hσ y hy]; exact Equiv.swap_apply_left _ _
  have ag : ∀ a < s.k, ∀ b < s.k, op a b < s.k → op' a b = op a b := by
    intro a ha b hb hab
    change σ (op (σ a) (σ b)) = _
    rw [hσ a ha, hσ b hb, hσ _ hab]
  refine ⟨op', ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, by omega, by omega, ag⟩
  · intro a ha b hb; exact hlt _ (G.lt _ (hlt a ha) _ (hlt b hb))
  · intro a ha b hb; simp only [op', hσσ]; rw [G.e1 _ (hlt a ha) _ (hlt b hb), hσσ]
  · intro a ha b hb; simp only [op', hσσ]; rw [G.e2 _ (hlt a ha) _ (hlt b hb), hσσ]
  · intro a ha b hb b' hb' e
    exact σ.injective (G.inj _ (hlt a ha) _ (hlt b hb) _ (hlt b' hb') (σ.injective e))
  · intro a ha e
    apply G.anti _ (hlt a ha)
    apply σ.injective; rw [hσσ]; exact e
  · simp only [hxy]; omega
  · intro a ha b hb hm
    obtain ⟨h1, h2, h3, h4⟩ := I.i1 a ha b hb hm
    simp only [ag a h1 b h2 h3]; exact ⟨by omega, by omega, by omega, h4⟩
  · intro a ha c hc hm
    obtain ⟨b, hb, h1, h2⟩ := I.i2 a ha c hc hm
    obtain ⟨g1, g2, g3, -⟩ := I.i1 a ha b hb h1
    exact ⟨b, hb, h1, by rw [ag a g1 b g2 g3, h2]⟩

theorem mem_digs {k a : Nat} (h1 : a ≤ k) (h2 : a < 10) : a ∈ digs k := by
  unfold digs; rw [List.mem_range]; omega

section
variable {op : Nat → Nat → Nat} (G : Good op) {x y z u w : Nat}
  (hx : x < 10) (hy : y < 10) (hz : z < 10) (hu : u < 10) (hw : w < 10)
  (h1 : op x y = z) (h2 : op y z = u) (h3 : op z u = w) (h4 : op u w = x) (h5 : op w x = y)
include G hx hy hz hu hw h1 h2 h3 h4 h5

/-- a cycle of a table without `x·x = x` uses each pair once -/
theorem not_rep : rep x y z u w = false := by
  have an := G.anti
  have inj := G.inj
  by_contra hr
  rw [Bool.not_eq_false] at hr
  simp only [rep, Bool.or_eq_true, beq_iff_eq] at hr
  have L1 : ∀ {a b c d e : Nat}, a < 10 → b < 10 → c < 10 → d < 10 → e < 10 → op a b = c → op b c = d → op c d = e → op d e = a → op e a = b →
      10*a+b = 10*b+c → False := by
    intro a b c d e ha hb hc hd he k1 k2 k3 k4 k5 h
    have e1 : a = b := by omega
    have e2 : b = c := by omega
    subst e1; subst e2; exact an a ha k1
  have L2 : ∀ {a b c d e : Nat}, a < 10 → b < 10 → c < 10 → d < 10 → e < 10 → op a b = c → op b c = d → op c d = e → op d e = a → op e a = b →
      10*a+b = 10*c+d → False := by
    intro a b c d e ha hb hc hd he k1 k2 k3 k4 k5 h
    have e1 : a = c := by omega
    have e2 : b = d := by omega
    subst e1; subst e2
    rw [k1] at k3; subst k3
    -- a b a b a : op a a = b, op b a = b
    rw [k2] at k4; subst k4; exact an b hb k5
  have Q1 : ∀ {a b c d e : Nat}, a < 10 → b < 10 → c < 10 → d < 10 → e < 10 → op a b = c → op b c = d → op c d = e → op d e = a → op e a = b →
      10*a+c = 10*b+d → False := by
    intro a b c d e ha hb hc hd he k1 k2 k3 k4 k5 h
    have e1 : a = b := by omega
    have e2 : c = d := by omega
    subst e1
    have := inj a ha a ha c hc (by rw [k1, k2, e2])
    subst this; exact an a ha k1
  have Q2 : ∀ {a b c d e : Nat}, a < 10 → b < 10 → c < 10 → d < 10 → e < 10 → op a b = c → op b c = d → op c d = e → op d e = a → op e a = b →
      10*a+c = 10*c+e → False := by
    intro a b c d e ha hb hc hd he k1 k2 k3 k4 k5 h
    have e1 : a = c := by omega
    have e2 : c = e := by omega
    subst e1; subst e2
    have := inj a ha b hb d hd (by rw [k1, k3])
    subst this
    rw [k2] at k4; subst k4; exact an b hb k5
  rcases hr with ((((((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h
  · exact L1 hx hy hz hu hw h1 h2 h3 h4 h5 h
  · exact L2 hx hy hz hu hw h1 h2 h3 h4 h5 h
  · exact L2 hu hw hx hy hz h4 h5 h1 h2 h3 h.symm
  · exact L1 hw hx hy hz hu h5 h1 h2 h3 h4 h.symm
  · exact L1 hy hz hu hw hx h2 h3 h4 h5 h1 h
  · exact L2 hy hz hu hw hx h2 h3 h4 h5 h1 h
  · exact L2 hw hx hy hz hu h5 h1 h2 h3 h4 h.symm
  · exact L1 hz hu hw hx hy h3 h4 h5 h1 h2 h
  · exact L2 hz hu hw hx hy h3 h4 h5 h1 h2 h
  · exact L1 hu hw hx hy hz h4 h5 h1 h2 h3 h
  · exact Q1 hx hy hz hu hw h1 h2 h3 h4 h5 h
  · exact Q2 hx hy hz hu hw h1 h2 h3 h4 h5 h
  · exact Q2 hu hw hx hy hz h4 h5 h1 h2 h3 h.symm
  · exact Q1 hw hx hy hz hu h5 h1 h2 h3 h4 h.symm
  · exact Q1 hy hz hu hw hx h2 h3 h4 h5 h1 h
  · exact Q2 hy hz hu hw hx h2 h3 h4 h5 h1 h
  · exact Q2 hw hx hy hz hu h5 h1 h2 h3 h4 h.symm
  · exact Q1 hz hu hw hx hy h3 h4 h5 h1 h2 h
  · exact Q2 hz hu hw hx hy h3 h4 h5 h1 h2 h
  · exact Q1 hu hw hx hy hz h4 h5 h1 h2 h3 h

variable {s : St} (I : Inv op s) (ho : s.u1.mem x y = false)
include I ho

/-- the pairs of a cycle through an unused pair are all unused -/
theorem fresh1 : s.u1.mem y z = false ∧ s.u1.mem z u = false ∧ s.u1.mem u w = false ∧ s.u1.mem w x = false := by
  have n5 : s.u1.mem w x = false := by
    by_contra h; rw [Bool.not_eq_false] at h
    have := (I.i1 w hw x hx h).2.2.2; rw [h5, ho] at this; exact Bool.false_ne_true this
  have n4 : s.u1.mem u w = false := by
    by_contra h; rw [Bool.not_eq_false] at h
    have := (I.i1 u hu w hw h).2.2.2; rw [h4, n5] at this; exact Bool.false_ne_true this
  have n3 : s.u1.mem z u = false := by
    by_contra h; rw [Bool.not_eq_false] at h
    have := (I.i1 z hz u hu h).2.2.2; rw [h3, n4] at this; exact Bool.false_ne_true this
  refine ⟨?_, n3, n4, n5⟩
  by_contra h; rw [Bool.not_eq_false] at h
  have := (I.i1 y hy z hz h).2.2.2; rw [h2, n3] at this; exact Bool.false_ne_true this

theorem fresh2 : s.u2.mem x z = false ∧ s.u2.mem y u = false ∧ s.u2.mem z w = false ∧ s.u2.mem u x = false ∧ s.u2.mem w y = false := by
  obtain ⟨n2, n3, n4, n5⟩ := fresh1 G hx hy hz hu hw h1 h2 h3 h4 h5 I ho
  have key : ∀ {a b c}, a < 10 → b < 10 → c < 10 → op a b = c → s.u1.mem a b = false → s.u2.mem a c = false := by
    intro a b c ha hb hc e n
    by_contra h; rw [Bool.not_eq_false] at h
    obtain ⟨b', hb', g1, g2⟩ := I.i2 a ha c hc h
    have := G.inj a ha b' hb' b hb (by rw [g2, e]); subst this
    rw [n] at g1; exact Bool.false_ne_true g1
  exact ⟨key hx hy hz h1 ho, key hy hz hu h2 n2, key hz hu hw h3 n3, key hu hw hx h4 n4, key hw hx hy h5 n5⟩

theorem inv_add (kx : x < s.k) (ky : y < s.k) (kz : z < s.k) (ku : u < s.k) (kw : w < s.k) : Inv op (addb s x y z u w s.k) := by
  have m1 : ∀ {a b}, a < 10 → b < 10 → ((addb s x y z u w s.k).u1.mem a b = true ↔ s.u1.mem a b = true ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = z) ∨
      (a = z ∧ b = u) ∨ (a = u ∧ b = w) ∨ (a = w ∧ b = x)) := by
    intro a b ha hb
    simp only [addb]; rw [mem_add _ hx hb, mem_add _ hw hb, mem_add _ hu hb, mem_add _ hz hb, mem_add _ hy hb]; simp only [or_assoc]
  have m2 : ∀ {a b}, a < 10 → b < 10 → ((addb s x y z u w s.k).u2.mem a b = true ↔ s.u2.mem a b = true ∨ (a = x ∧ b = z) ∨ (a = y ∧ b = u) ∨
      (a = z ∧ b = w) ∨ (a = u ∧ b = x) ∨ (a = w ∧ b = y)) := by
    intro a b ha hb
    simp only [addb]; rw [mem_add _ hy hb, mem_add _ hx hb, mem_add _ hw hb, mem_add _ hu hb, mem_add _ hz hb]; simp only [or_assoc]
  refine ⟨I.k10, ?_, ?_⟩
  · intro a ha b hb h
    change a < s.k ∧ b < s.k ∧ op a b < s.k ∧ _
    rw [m1 hb (G.lt a ha b hb)]
    rcases (m1 ha hb).1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨g1, g2, g3, g4⟩ := I.i1 a ha b hb h; exact ⟨g1, g2, g3, Or.inl g4⟩
    · rw [h1]; exact ⟨kx, ky, kz, by simp⟩
    · rw [h2]; exact ⟨ky, kz, ku, by simp⟩
    · rw [h3]; exact ⟨kz, ku, kw, by simp⟩
    · rw [h4]; exact ⟨ku, kw, kx, by simp⟩
    · rw [h5]; exact ⟨kw, kx, ky, by simp⟩
  · intro a ha c hc h
    rcases (m2 ha hc).1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨b, hb, g1, g2⟩ := I.i2 a ha c hc h; exact ⟨b, hb, (m1 ha hb).2 (Or.inl g1), g2⟩
    · exact ⟨y, hy, (m1 ha hy).2 (by simp), h1⟩
    · exact ⟨z, hz, (m1 ha hz).2 (by simp), h2⟩
    · exact ⟨u, hu, (m1 ha hu).2 (by simp), h3⟩
    · exact ⟨w, hw, (m1 ha hw).2 (by simp), h4⟩
    · exact ⟨x, hx, (m1 ha hx).2 (by simp), h5⟩
end

/-- **Completeness of one step.** -/
theorem children_ok {op : Nat → Nat → Nat} (G : Good op) {s : St} (I : Inv op s) {l : List St} (hl : children s = some l) :
    ∃ s' ∈ l, ∃ op', Good op' ∧ Inv op' s' := by
  unfold children at hl
  simp only at hl
  split_ifs at hl with hp hk
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    obtain ⟨⟨kx, ky⟩, ho⟩ := hp
    generalize pick s / 10 = x at *
    generalize pick s % 10 = y at *
    have k10 := I.k10
    injection hl with hl
    -- first new symbol
    obtain ⟨op1, G1, I1, z1, z2, -⟩ := rename G I kx ky
    generalize hz : op1 x y = z at *
    -- second
    obtain ⟨op2, G2, I2, u1, u2, a2⟩ := rename G1 I1 (x := y) (y := z) (by simp only; omega) (by simp only; omega)
    simp only at I2 u1 a2
    generalize hu : op2 y z = u at *
    have hz2 : op2 x y = z := by rw [a2 x (by omega) y (by omega) (by omega), hz]
    -- third
    obtain ⟨op3, G3, I3, w1, w2, a3⟩ := rename G2 I2 (x := z) (y := u) (by simp only; omega) (by simp only; omega)
    simp only at I3 w1 a3
    generalize hw : op3 z u = w at *
    have hz3 : op3 x y = z := by rw [a3 x (by omega) y (by omega) (by omega), hz2]
    have hu3 : op3 y z = u := by rw [a3 y (by omega) z (by omega) (by omega), hu]
    have h4 : op3 u w = x := by have := G3.e1 x (by omega) y (by omega); rwa [hz3, hu3, hw] at this
    have h5 : op3 w x = y := by have := G3.e2 x (by omega) y (by omega); rwa [hz3, hu3, hw] at this
    have hx : x < 10 := by omega
    have hy : y < 10 := by omega
    have r := not_rep G3 hx hy z2 u2 w2 hz3 hu3 hw h4 h5
    have f1 := fresh1 G3 hx hy z2 u2 w2 hz3 hu3 hw h4 h5 I3 ho
    have f2 := fresh2 G3 hx hy z2 u2 w2 hz3 hu3 hw h4 h5 I3 ho
    have ia := inv_add G3 hx hy z2 u2 w2 hz3 hu3 hw h4 h5 I3 ho (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega)
    simp only at f1 f2
    refine ⟨_, ?_, op3, G3, ia⟩
    rw [← hl, List.mem_flatMap]
    refine ⟨z, mem_digs z1 z2, ?_⟩
    rw [ite_eq_left (by simp [ok1, f1.1, f2.1]), List.mem_flatMap]
    refine ⟨u, mem_digs u1 u2, ?_⟩
    rw [ite_eq_left (by simp [ok2, f1.2.1, f2.2.1, f2.2.2.2.1]), List.mem_flatMap]
    refine ⟨w, mem_digs w1 w2, ?_⟩
    rw [ite_eq_left (by simp [ok3, f1.2.2.1, f1.2.2.2, f2.2.2.1, f2.2.2.2.2, r]), List.mem_singleton]
    rfl
  · injection hl with hl
    refine ⟨_, by rw [← hl]; exact List.mem_singleton.2 rfl, op, G, ?_, ?_, ?_⟩
    · simp only; omega
    · intro a ha b hb h
      obtain ⟨g1, g2, g3, g4⟩ := I.i1 a ha b hb h; simp only; exact ⟨by omega, by omega, by omega, g4⟩
    · exact I.i2

theorem dead_ok : ∀ n {s : St}, dead n s = true → ∀ {op}, Good op → Inv op s → False := by
  intro n
  induction n with
  | zero => intro s h; simp [dead] at h
  | succ n ih =>
    intro s h op G I
    unfold dead at h
    split at h
    · exact Bool.false_ne_true h
    · next l hl =>
      obtain ⟨s', hs, op', G', I'⟩ := children_ok G I hl
      exact ih (List.all_eq_true.1 h s' hs) G' I'

theorem mapM_mem {l : List St} {ll : List (List St)} (h : l.mapM children = some ll) {s : St} (hs : s ∈ l) :
    ∃ t ∈ ll, children s = some t := by
  induction l generalizing ll with
  | nil => simp at hs
  | cons a l ih =>
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨t, ht, ll', hl', rfl⟩ := h
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨t, by simp, ht⟩
    · obtain ⟨t', h1, h2⟩ := ih hl' hs; exact ⟨t', by simp [h1], h2⟩

theorem layer_ok : ∀ n {l l' : List St}, layer n l = some l' → (∃ s ∈ l, ∃ op, Good op ∧ Inv op s) → ∃ s ∈ l', ∃ op, Good op ∧ Inv op s := by
  intro n
  induction n with
  | zero => intro l l' h; simp only [layer, Option.some.injEq] at h; rw [h]; exact id
  | succ n ih =>
    rintro l l' h ⟨s, hs, op, G, I⟩
    unfold layer at h
    split at h
    · simp at h
    · next ll hll =>
      obtain ⟨t, ht, e⟩ := mapM_mem hll hs
      obtain ⟨s', hs', r⟩ := children_ok G I e
      exact ih h ⟨s', List.mem_flatten.2 ⟨t, ht, hs'⟩, r⟩

theorem inv0 (op : Nat → Nat → Nat) : Inv op st0 := by
  have : ∀ a b, (⟨0,0⟩ : M).mem a b = false := by intro a b; unfold M.mem; split_ifs <;> simp
  refine ⟨by decide, ?_, ?_⟩
  · intro a _ b _ h; rw [show st0.u1 = ⟨0,0⟩ from rfl, this] at h; exact absurd h Bool.false_ne_true
  · intro a _ b _ h; rw [show st0.u2 = ⟨0,0⟩ from rfl, this] at h; exact absurd h Bool.false_ne_true

theorem parts_ok (h : ∀ r < parts, part r = true) {op : Nat → Nat → Nat} (G : Good op) : False := by
  have h0 := h 0 (by decide)
  unfold part at h0
  split at h0
  · exact Bool.false_ne_true h0
  · next l hl =>
    obtain ⟨s, hs, op', G', I'⟩ := layer_ok 4 hl ⟨st0, by simp, op, G, inv0 op⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
    have h1 := h (i % parts) (Nat.mod_lt _ (by decide))
    unfold part at h1
    rw [hl] at h1
    simp only [List.all_eq_true] at h1
    have h2 := h1 (l[i], i) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hi])
    simp only [bne_self_eq_false, Bool.false_or] at h2
    exact dead_ok _ h2 G' I'

end Moore57.Search

namespace Moore57
open Search
/-- there is no five-step table of size 10 with one-to-one rows and no `x·x = x` -/
def NoTable0 : Prop := ∀ op, FiveStep op → RowInj op → ∃ x, op x x = x

/-- **Correctness of the search.** -/
theorem noTable0_of_parts (h : ∀ r < parts, part r = true) : NoTable0 := by
  intro op h5 hi
  by_contra hn
  push Not at hn
  let F : Nat → Fin 10 := fun a => ⟨a % 10, Nat.mod_lt _ (by norm_num)⟩
  have hF : ∀ v : Fin 10, F v.val = v := fun v => Fin.ext (Nat.mod_eq_of_lt v.2)
  have hF' : ∀ a < 10, (F a).val = a := fun a ha => Nat.mod_eq_of_lt ha
  refine parts_ok h (op := fun a b => (op (F a) (F b)).val) ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a _ b _; exact (op _ _).2
  · intro a ha b hb; simp only [hF]; rw [(h5 _ _).1, hF' a ha]
  · intro a ha b hb; simp only [hF]; rw [(h5 _ _).2, hF' b hb]
  · intro a ha b hb b' hb' e
    have := hi _ (Fin.ext e)
    rw [← hF' b hb, ← hF' b' hb', this]
  · intro a ha e; apply hn (F a); apply Fin.ext; rw [hF' a ha]; exact e
end Moore57
