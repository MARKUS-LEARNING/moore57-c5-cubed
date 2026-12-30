import Moore135.Graph
/-!
# Trace facts and orbits, for an action of any finite commutative group `T`

The graph facts (`IsMoore`, `adj_sq`, ...) come from `Moore135.Graph`.
-/
namespace Moore57.Ab
open Finset Matrix

/-- An action of `T` on the points of a graph by symmetries. -/
structure IsAct {T : Type*} [AddCommGroup T] {W : Type*} (adj : W → W → Prop) (s : T → W → W) : Prop where
  zero : ∀ v, s 0 v = v
  add : ∀ x y v, s (x + y) v = s x (s y v)
  adj_iff : ∀ x u v, adj (s x u) (s x v) ↔ adj u v

section
variable {T : Type*} [AddCommGroup T] [Fintype T] [DecidableEq T] {W : Type*} [Fintype W] [DecidableEq W] {adj : W → W → Prop} [DecidableRel adj] {k : ℕ} {s : T → W → W}
def a0 (s : T → W → W) (x : T) : ℕ := (univ.filter fun v => s x v = v).card
def a1 (adj : W → W → Prop) [DecidableRel adj] (s : T → W → W) (x : T) : ℕ := (univ.filter fun v => adj (s x v) v).card

variable (R : Type*) [CommRing R]
def Per (s : T → W → W) (x : T) : Matrix W W R := of fun u v => if s x v = u then 1 else 0
variable {R}

theorem act_inv (hs : IsAct adj s) (x : T) (v : W) : s (-x) (s x v) = v := by
  rw [← hs.add, neg_add_cancel, hs.zero]
theorem act_inv' (hs : IsAct adj s) (x : T) (v : W) : s x (s (-x) v) = v := by
  rw [← hs.add, add_neg_cancel, hs.zero]
theorem act_inj (hs : IsAct adj s) (x : T) : Function.Injective (s x) := fun u v e => by
  rw [← act_inv hs x u, e, act_inv hs]
theorem act_eq (hs : IsAct adj s) (x : T) (u v : W) : s x v = u ↔ v = s (-x) u :=
  ⟨fun e => by rw [← e, act_inv hs], fun e => by rw [e, act_inv' hs]⟩

theorem per_mul (hs : IsAct adj s) (x y : T) : Per R s x * Per R s y = Per R s (x+y) := by
  ext u v
  simp only [Matrix.mul_apply, Per, of_apply, hs.add]
  rw [sum_eq_single (s y v)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
theorem per_zero (hs : IsAct adj s) : Per R s 0 = 1 := by
  ext u v; simp [Per, hs.zero, Matrix.one_apply, eq_comm]
theorem per_J (hs : IsAct adj s) (x : T) : Per R s x * J R W = J R W := by
  ext u v
  simp only [Matrix.mul_apply, Per, J, of_apply, mul_one, act_eq hs]
  simp
theorem J_per (hs : IsAct adj s) (x : T) : J R W * Per R s x = J R W := by
  ext u v
  simp only [Matrix.mul_apply, Per, J, of_apply, one_mul]
  simp
theorem per_adj (hs : IsAct adj s) (x : T) : Per R s x * Adj R adj = Adj R adj * Per R s x := by
  ext u v
  simp only [Matrix.mul_apply, Per, Adj, of_apply, act_eq hs]
  have h2 : ∀ c, (v = s (-x) c) ↔ (c = s x v) := fun c => by rw [← act_eq hs]; exact eq_comm
  simp only [h2]
  rw [sum_eq_single (s (-x) u) (by intro b _ hb; simp [hb]) (by simp),
    sum_eq_single (s x v) (by intro b _ hb; simp [hb]) (by simp)]
  have : adj (s (-x) u) v ↔ adj u (s x v) := by
    rw [← hs.adj_iff x, act_inv' hs]
  simp [this]

theorem trace_per (x : T) : (Per R s x).trace = a0 s x := by
  simp [Matrix.trace, Per, a0]
theorem trace_adj_per (h : IsMoore adj k) (x : T) : (Adj R adj * Per R s x).trace = a1 adj s x := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Adj, Per, of_apply, a1, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_eq_single (s x v)]
  · by_cases e : adj v (s x v)
    · simp [e, h.symm _ _ e]
    · have : ¬ adj (s x v) v := fun h' => e (h.symm _ _ h')
      simp [e, this]
  · intro b _ hb; simp [Ne.symm hb]
  · simp
/-- **Integrality.** For a subgroup `Q` of `T`, the sum over `Q` of `a₁ + (1+θ)a₀ - (k+1+θ)` is a multiple of
`|Q|(2θ+1)`; here `θ` is the positive eigenvalue. -/
theorem trace_dvd (h : IsMoore adj k) (hs : IsAct adj s) (θ : ℕ) (hθ : k = θ*θ + θ + 1) (hkθ : θ < k)
    (hW : Fintype.card W = k*k+1) (Q : Finset T) (hQ0 : 0 ∈ Q) (hQ : ∀ x ∈ Q, ∀ y, x + y ∈ Q ↔ y ∈ Q) :
    ((Q.card * (2*θ+1) : ℕ) : ℤ) ∣ ∑ x ∈ Q, ((a1 adj s x : ℤ) + (1+θ) * a0 s x - (k+1+θ)) := by
  let A := Adj ℚ adj
  let j := J ℚ W
  let M := ∑ x ∈ Q, Per ℚ s x
  let c : ℚ := 1 / ((k:ℚ) - θ)
  have hkθ' : (k:ℚ) - θ ≠ 0 := by
    have : (θ:ℚ) < k := by exact_mod_cast hkθ
    linarith
  have hc : c * ((k:ℚ) - θ) = 1 := by simp only [c]; field_simp
  have hk : (k:ℚ) = θ*θ+θ+1 := by rw [hθ]; push_cast; ring
  let q : ℚ := Q.card
  have hq : q ≠ 0 := by
    have : 0 < Q.card := card_pos.2 ⟨0, hQ0⟩
    simp only [q]; positivity
  let t : ℚ := 2*θ+1
  have ht : t ≠ 0 := by simp only [t]; positivity
  have hMM : M * M = q • M := by
    simp only [M, sum_mul_sum, per_mul hs]
    have : ∀ x ∈ Q, ∑ y ∈ Q, Per ℚ s (x+y) = ∑ y ∈ Q, Per ℚ s y := by
      intro x hx
      refine sum_equiv (Equiv.addLeft x) (fun y => ?_) (fun y _ => rfl)
      exact (hQ x hx y).symm
    rw [sum_congr rfl this, sum_const]
    simp only [q]; rw [← Nat.cast_smul_eq_nsmul ℚ]
  have hAA : A * A = ((k:ℚ) - 1) • (1 : Matrix W W ℚ) + j - A := adj_sq h
  have hAj : A * j = (k:ℚ) • j := adj_J h
  have hjA : j * A = (k:ℚ) • j := J_adj h
  have hjj : j * j = ((k:ℚ)*k+1) • j := by
    have := J_J (R := ℚ) (W := W); rw [hW] at this; push_cast at this; exact this
  let B := A + (1+(θ:ℚ)) • (1 : Matrix W W ℚ) - c • j
  have hMA : M * A = A * M := by simp only [M, sum_mul, mul_sum]; exact sum_congr rfl fun x _ => per_adj hs x
  have hMj : M * j = q • j := by
    simp only [M, sum_mul]; rw [sum_congr rfl fun x _ => per_J hs x, sum_const]; simp only [q]; rw [← Nat.cast_smul_eq_nsmul ℚ]
  have hjM : j * M = q • j := by
    simp only [M, mul_sum]; rw [sum_congr rfl fun x _ => J_per hs x, sum_const]; simp only [q]; rw [← Nat.cast_smul_eq_nsmul ℚ]
  have hBM : M * B = B * M := by
    simp only [B, mul_add, mul_sub, add_mul, sub_mul, hMA, Matrix.mul_smul, Matrix.smul_mul, hMj, hjM, mul_one, one_mul]
  have hBB : B * B = t • B := by
    simp only [B, mul_add, mul_sub, add_mul, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hAA, hAj, hjA, hjj, mul_one, one_mul,
      smul_add, smul_sub, smul_smul, t]
    have hc' : c * (θ*θ+1) = 1 := by have := hc; rw [hk] at this; linear_combination this
    match_scalars
    all_goals first
      | ring1
      | (rw [hk]; ring1)
      | (rw [hk]; linear_combination (-1 + c*(θ*θ+2*θ+2)) * hc')
  have hE : (((1/(q*t)) • (M * B)) * ((1/(q*t)) • (M * B))) = (1/(q*t)) • (M * B) := by
    have : (M * B) * (M * B) = (q*t) • (M * B) := by
      calc (M * B) * (M * B) = M * (B * M) * B := by simp only [mul_assoc]
        _ = (M * M) * (B * B) := by rw [← hBM]; simp only [mul_assoc]
        _ = _ := by rw [hMM, hBB, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Matrix.smul_mul, Matrix.mul_smul, this, smul_smul, smul_smul]
    congr 1; field_simp
  obtain ⟨r, hr⟩ := trace_idem _ hE
  refine ⟨r, ?_⟩
  have htr : (M * B).trace = ∑ x ∈ Q, ((a1 adj s x : ℚ) + (1+θ) * a0 s x - (k+1+θ)) := by
    rw [hBM]
    simp only [M, mul_sum, trace_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [B, sub_mul, add_mul, Matrix.smul_mul, one_mul, trace_sub, trace_add, trace_smul, smul_eq_mul]
    have e1 := trace_adj_per (R := ℚ) (s := s) h x
    have e2 := trace_per (R := ℚ) (s := s) x
    have e3 : (j * Per ℚ s x).trace = (k:ℚ)*k+1 := by
      rw [show j * Per ℚ s x = j from J_per hs x]
      have := trace_J (R := ℚ) (W := W); rw [hW] at this; push_cast at this; exact this
    rw [e2, e3]
    change (Adj ℚ adj * Per ℚ s x).trace + _ - _ = _
    rw [e1]
    have : c * ((k:ℚ)*k+1) = k+1+θ := by
      have : (k:ℚ)*k+1 = (k+1+θ)*(k-θ) := by rw [hk]; ring
      rw [this]; linear_combination ((k:ℚ)+1+θ) * hc
    rw [this]
  rw [trace_smul, htr, smul_eq_mul] at hr
  have : ∑ x ∈ Q, ((a1 adj s x : ℚ) + (1+θ) * a0 s x - (k+1+θ)) = (q*t) * r := by
    rw [← hr]; field_simp
  have h2 : ((∑ x ∈ Q, ((a1 adj s x : ℤ) + (1+θ) * a0 s x - (k+1+θ)) : ℤ) : ℚ)
      = (((Q.card * (2*θ+1) : ℕ) : ℤ) * (r:ℤ) : ℤ) := by
    push_cast; rw [this]
  exact_mod_cast h2

instance : Fact (Nat.Prime 3271) := ⟨by norm_num⟩

/-- `a₁` takes the same value on `x` and on `31x`. -/
theorem a1_galois (h : IsMoore adj 57) (hs : IsAct adj s) (hW : Fintype.card W = 3250) (x : T) (hx : (3271:ℕ) • x = (31:ℕ) • x) :
    a1 adj s ((31:ℕ) • x) = a1 adj s x := by
  let F := ZMod 3271
  let A := Adj F adj
  let j := J F W
  have hAA : A * A = (((57:ℕ):F) - 1) • (1 : Matrix W W F) + j - A := adj_sq h
  have hAj : A * j = ((57:ℕ):F) • j := adj_J h
  have hpow : A ^ 3271 = A := by
    let f : Polynomial F := (Polynomial.X - Polynomial.C 7) * (Polynomial.X - Polynomial.C (-8)) * (Polynomial.X - Polynomial.C 57)
    have hf : Polynomial.aeval A f = 0 := by
      simp only [f, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      have e1 : (A - (7:F) • (1 : Matrix W W F)) * (A - (-8:F) • (1 : Matrix W W F)) = j := by
        simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hAA, mul_one, one_mul, smul_smul]
        push_cast
        module
      rw [e1, mul_sub, show j * A = ((57:ℕ):F) • j from J_adj h, Matrix.mul_smul, mul_one]
      push_cast; simp
    have hroot : ∀ a : F, (Polynomial.X - Polynomial.C a) ∣ (Polynomial.X ^ 3271 - Polynomial.X : Polynomial F) := by
      intro a
      rw [Polynomial.dvd_iff_isRoot]
      simp [Polynomial.IsRoot, F, ZMod.pow_card]
    have hdvd : f ∣ (Polynomial.X ^ 3271 - Polynomial.X : Polynomial F) := by
      have c1 : IsCoprime (Polynomial.X - Polynomial.C (7:F)) (Polynomial.X - Polynomial.C (-8:F)) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (by decide +kernel))
      have c2 : IsCoprime (Polynomial.X - Polynomial.C (7:F)) (Polynomial.X - Polynomial.C (57:F)) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (by decide +kernel))
      have c3 : IsCoprime (Polynomial.X - Polynomial.C (-8:F)) (Polynomial.X - Polynomial.C (57:F)) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (by decide +kernel))
      exact (c2.mul_left c3).mul_dvd (c1.mul_dvd (hroot _) (hroot _)) (hroot _)
    obtain ⟨g, hg⟩ := hdvd
    have := congrArg (Polynomial.aeval A) hg
    rw [map_mul, hf, zero_mul] at this
    simpa [sub_eq_zero] using this
  have hper : ∀ n : ℕ, (Per F s x) ^ n = Per F s (n • x) := by
    intro n
    induction n with
    | zero => rw [pow_zero, zero_smul, per_zero hs]
    | succ n ih => rw [pow_succ, ih, per_mul hs, succ_nsmul]
  have key := ZMod.trace_pow_card (A * Per F s x)
  have hcomm : Commute A (Per F s x) := (per_adj hs x).symm
  rw [hcomm.mul_pow, hpow, hper, hx, ZMod.pow_card] at key
  rw [show (A * Per F s ((31:ℕ) • x)).trace = _ from trace_adj_per h ((31:ℕ) • x), show (A * Per F s x).trace = _ from trace_adj_per h x] at key
  have b : ∀ y, a1 adj s y < 3271 := by
    intro y
    have : a1 adj s y ≤ 3250 := by rw [← hW]; exact card_le_univ _
    omega
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 key
  rwa [Nat.mod_eq_of_lt (b _), Nat.mod_eq_of_lt (b _)] at this

instance : Fact (Nat.Prime 3257) := ⟨by norm_num⟩

/-- `a₁` takes the same value on `x` and on `2x`, when `15x = 0`. -/
theorem a1_double (h : IsMoore adj 57) (hs : IsAct adj s) (hW : Fintype.card W = 3250) (x : T) (hx : (3257:ℕ) • x = (2:ℕ) • x) :
    a1 adj s ((2:ℕ) • x) = a1 adj s x := by
  let F := ZMod 3257
  let A := Adj F adj
  let j := J F W
  have hAA : A * A = (((57:ℕ):F) - 1) • (1 : Matrix W W F) + j - A := adj_sq h
  have hAj : A * j = ((57:ℕ):F) • j := adj_J h
  have hpow : A ^ 3257 = A := by
    let f : Polynomial F := (Polynomial.X - Polynomial.C 7) * (Polynomial.X - Polynomial.C (-8)) * (Polynomial.X - Polynomial.C 57)
    have hf : Polynomial.aeval A f = 0 := by
      simp only [f, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      have e1 : (A - (7:F) • (1 : Matrix W W F)) * (A - (-8:F) • (1 : Matrix W W F)) = j := by
        simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hAA, mul_one, one_mul, smul_smul]
        push_cast
        module
      rw [e1, mul_sub, show j * A = ((57:ℕ):F) • j from J_adj h, Matrix.mul_smul, mul_one]
      push_cast; simp
    have hroot : ∀ a : F, (Polynomial.X - Polynomial.C a) ∣ (Polynomial.X ^ 3257 - Polynomial.X : Polynomial F) := by
      intro a
      rw [Polynomial.dvd_iff_isRoot]
      simp [Polynomial.IsRoot, F, ZMod.pow_card]
    have hdvd : f ∣ (Polynomial.X ^ 3257 - Polynomial.X : Polynomial F) := by
      have c1 : IsCoprime (Polynomial.X - Polynomial.C (7:F)) (Polynomial.X - Polynomial.C (-8:F)) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (by decide +kernel))
      have c2 : IsCoprime (Polynomial.X - Polynomial.C (7:F)) (Polynomial.X - Polynomial.C (57:F)) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (by decide +kernel))
      have c3 : IsCoprime (Polynomial.X - Polynomial.C (-8:F)) (Polynomial.X - Polynomial.C (57:F)) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (by decide +kernel))
      exact (c2.mul_left c3).mul_dvd (c1.mul_dvd (hroot _) (hroot _)) (hroot _)
    obtain ⟨g, hg⟩ := hdvd
    have := congrArg (Polynomial.aeval A) hg
    rw [map_mul, hf, zero_mul] at this
    simpa [sub_eq_zero] using this
  have hper : ∀ n : ℕ, (Per F s x) ^ n = Per F s (n • x) := by
    intro n
    induction n with
    | zero => rw [pow_zero, zero_smul, per_zero hs]
    | succ n ih => rw [pow_succ, ih, per_mul hs, succ_nsmul]
  have key := ZMod.trace_pow_card (A * Per F s x)
  have hcomm : Commute A (Per F s x) := (per_adj hs x).symm
  rw [hcomm.mul_pow, hpow, hper, hx, ZMod.pow_card] at key
  rw [show (A * Per F s ((2:ℕ) • x)).trace = _ from trace_adj_per h ((2:ℕ) • x), show (A * Per F s x).trace = _ from trace_adj_per h x] at key
  have b : ∀ y, a1 adj s y < 3257 := by
    intro y
    have : a1 adj s y ≤ 3250 := by rw [← hW]; exact card_le_univ _
    omega
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 key
  rwa [Nat.mod_eq_of_lt (b _), Nat.mod_eq_of_lt (b _)] at this

structure Sub {T : Type*} [AddCommGroup T] (Q : Finset T) : Prop where
  zero : (0:T) ∈ Q
  add : ∀ x ∈ Q, ∀ y ∈ Q, x + y ∈ Q


theorem Sub.neg {Q : Finset T} (h : Sub Q) {x : T} (hx : x ∈ Q) : -x ∈ Q := by
  have hn : ∀ n : ℕ, n • x ∈ Q := by
    intro n; induction n with
    | zero => rw [zero_smul]; exact h.zero
    | succ n ih => rw [succ_nsmul]; exact h.add _ ih _ hx
  have := hn (addOrderOf x - 1)
  have e : -x = (addOrderOf x - 1) • x := by
    rw [neg_eq_iff_add_eq_zero, ← succ_nsmul', Nat.sub_add_cancel (addOrderOf_pos x), addOrderOf_nsmul_eq_zero]
  rw [e]; exact this

def St (s : T → W → W) (v : W) : Finset T := univ.filter fun x => s x v = v

theorem mem_St (v : W) (x : T) : x ∈ St s v ↔ s x v = v := by simp [St]

theorem sub_St (hs : IsAct adj s) (v : W) : Sub (St s v) := by
  constructor
  · rw [mem_St, hs.zero]
  · intro x hx y hy; rw [mem_St] at *; rw [hs.add, hy, hx]

theorem act_comm (hs : IsAct adj s) (x y : T) (v : W) : s x (s y v) = s y (s x v) := by
  rw [← hs.add, add_comm, hs.add]
theorem St_act (hs : IsAct adj s) (x : T) (v : W) : St s (s x v) = St s v := by
  ext y; rw [mem_St, mem_St, act_comm hs]
  exact ⟨fun e => act_inj hs x e, fun e => by rw [e]⟩

/-- the orbit under `Q` -/
def orb (s : T → W → W) (Q : Finset T) (v : W) : Finset W := Q.image fun x => s x v

theorem self_mem_orb (hs : IsAct adj s) {Q : Finset T} (hQ : Sub Q) (v : W) : v ∈ orb s Q v :=
  mem_image.2 ⟨0, hQ.zero, hs.zero v⟩

theorem orb_eq (hs : IsAct adj s) {Q : Finset T} (hQ : Sub Q) {u v : W} (h : u ∈ orb s Q v) : orb s Q u = orb s Q v := by
  obtain ⟨x, hx, rfl⟩ := mem_image.1 h
  ext w; simp only [orb, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y+x, hQ.add _ hy _ hx, hs.add _ _ _⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y + -x, hQ.add _ hy _ (hQ.neg hx), by rw [← hs.add]; simp⟩

theorem card_orb (hs : IsAct adj s) {Q : Finset T} (hQ : Sub Q) (v : W) :
    (orb s Q v).card * (Q ∩ St s v).card = Q.card := by
  rw [card_eq_sum_card_image (fun x => s x v) Q, orb]
  rw [sum_const_nat (m := (Q ∩ St s v).card)]
  intro w hw
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
  refine card_bij (fun y _ => -x + y) ?_ ?_ ?_
  · intro y hy
    rw [mem_filter] at hy; rw [mem_inter, mem_St]
    exact ⟨hQ.add _ (hQ.neg hx) _ hy.1, by rw [hs.add, hy.2, act_inv hs]⟩
  · intro y _ z _ e; exact add_left_cancel e
  · intro z hz
    rw [mem_inter, mem_St] at hz
    exact ⟨x + z, by rw [mem_filter]; exact ⟨hQ.add _ hx _ hz.1, by simp only [hs.add, hz.2]⟩, by simp⟩

/-- the number of points of an invariant set is (number of orbits) × (orbit size) -/
theorem card_orbits (hs : IsAct adj s) {Q : Finset T} (hQ : Sub Q) (B : Finset W) (hB : ∀ v ∈ B, ∀ x ∈ Q, s x v ∈ B)
    (k : ℕ) (hk : ∀ v ∈ B, (orb s Q v).card = k) : B.card = (B.image (orb s Q)).card * k := by
  rw [card_eq_sum_card_image (orb s Q) B]
  apply sum_const_nat
  intro O hO
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hO
  rw [← hk v hv]
  congr 1
  ext u; rw [mem_filter]
  constructor
  · rintro ⟨_, e⟩; rw [← e]; exact self_mem_orb hs hQ u
  · intro hu
    refine ⟨?_, orb_eq hs hQ hu⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hu; exact hB v hv x hx
end
end Moore57.Ab
