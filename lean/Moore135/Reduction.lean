import Moore135.OrbitDegree

/-! From labelled regular orbits and spectral data to the global degree bound. -/
namespace Moore57.OrbitDegree

variable {m : MulTable}

private theorem central (model : m = heis ∨ m = m27) (a : Nat)
    (ha : a = 1 ∨ a = 2) (b : Nat) (hb : b < 135) :
    m a b = m b a ∧ (m a b = 0 → b = 5 - a) := by
  rcases model with rfl | rfl <;> rcases ha with rfl | rfl <;>
    simp [heis, m27] <;> omega

/-- A central generator and its inverse exhaust the internal neighbours. -/
theorem central_pair (model : m = heis ∨ m = m27) {s : List Nat}
    (h : Local m s) {a : Nat} (ha : a = 1 ∨ a = 2) (mem : a ∈ s) :
    s ⊆ [a, 5 - a] := by
  intro b hb
  have c := central model a ha b (h.labels b hb).1
  by_cases z : m a b = 0
  · simp [c.2 z]
  · have eq := (h.unique a mem b hb b hb a mem z c.1).1
    simp [eq]

variable {V : Type} {adj : V → V → Prop} [DecidableRel adj]

abbrev Family (m : MulTable) (adj : V → V → Prop) := List (Orbit m adj)

def total (L : Family m adj) := (L.map fun o => o.neighbours.length).sum

def hits (L : Family m adj) (a : Nat) :=
  (L.filter fun o => decide (a ∈ o.neighbours)).length

/-- Charge four lost degree slots to each occurrence of step 1 or 2. -/
theorem budget (model : m = heis ∨ m = m27) (L : Family m adj) :
    total L + 4 * (hits L 1 + hits L 2) ≤ 6 * L.length := by
  induction L with
  | nil => simp [total, hits]
  | cons o L ih =>
    have h := o.localConditions
    have d := orbit_degree model o
    by_cases one : 1 ∈ o.neighbours
    · have sub := central_pair model h (a := 1) (.inl rfl) one
      have small : o.neighbours.length ≤ 2 := h.distinct.length_le_of_subset sub
      have two : 2 ∉ o.neighbours := fun he => by simpa using sub he
      simp [total, hits, one, two] at ih ⊢
      omega
    · by_cases two : 2 ∈ o.neighbours
      · have sub := central_pair model h (a := 2) (.inr rfl) two
        have small : o.neighbours.length ≤ 2 := h.distinct.length_le_of_subset sub
        simp [total, hits, one, two] at ih ⊢
        omega
      · simp [total, hits, one, two] at ih ⊢
        omega

/-- Numerical inputs for the central generator. The five contributions
from the fixed graph and 135 per regular orbit are built into h. -/
def Spectral (n : Nat) : Prop :=
  let h := 5 + 135*n
  2*h*3250 + 8*h*3250 ≥ 65*h*h ∧ (9*n + 1) % 5 = 1729 % 5

theorem twice {n : Nat} (h : Spectral n) : n = 2 := by
  unfold Spectral at h
  dsimp only at h
  have le : 5 + 135*n ≤ 500 := by
    apply Nat.le_of_not_gt
    intro gt
    have bad := Nat.mul_lt_mul_of_pos_right gt (show 0 < 5 + 135*n by omega)
    rw [Nat.mul_assoc 65] at h
    omega
  omega

theorem reduction (model : m = heis ∨ m = m27) (L : Family m adj)
    (size : 10 + 135 * L.length = 3250)
    (one : Spectral (hits L 1)) (two : Spectral (hits L 2)) :
    L.length = 24 ∧ total L ≤ 128 := by
  have := budget model L
  have h₁ := twice one
  have h₂ := twice two
  omega

theorem total_even (model : m = heis ∨ m = m27) (L : Family m adj) :
    total L % 2 = 0 := by
  induction L with
  | nil => rfl
  | cons o L ih =>
    have e := even_degree model o.localConditions
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The quotient has trace 4+N and spectrum 57, 7 (r times), −8 (25−r times). -/
theorem totals (model : m = heis ∨ m = m27) (L : Family m adj)
    (size : 10 + 135 * L.length = 3250)
    (one : Spectral (hits L 1)) (two : Spectral (hits L 2))
    (traceEq : ∃ r : Nat, total L + 147 = 15*r) :
    total L = 18 ∨ total L = 48 ∨ total L = 78 ∨ total L = 108 := by
  have cap := (reduction model L size one two).2
  have even := total_even model L
  obtain ⟨r, hr⟩ := traceEq
  omega

private def squares (xs : List Nat) := (xs.map fun x => x*x).sum

private theorem gap (x : Nat) : 9*x ≤ x*x + 20 ∧
    (9*x = x*x + 20 → x = 4 ∨ x = 5) := by
  by_cases h : x ≤ 8
  · have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨
        x = 7 ∨ x = 8 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · have := Nat.mul_le_mul_right x (show 9 ≤ x by omega)
    omega

private theorem gaps (xs : List Nat) :
    9*xs.sum ≤ squares xs + 20*xs.length ∧
    (9*xs.sum = squares xs + 20*xs.length → ∀ x ∈ xs, x = 4 ∨ x = 5) := by
  induction xs with
  | nil => simp [squares]
  | cons x xs ih =>
    have hx := gap x
    simp only [List.sum_cons, List.length_cons, squares, List.map_cons] at ih ⊢
    refine ⟨by omega, ?_⟩
    intro eq a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact hx.2 (by omega)
    · exact ih.2 (by omega) a h

/-- Add the two quotient rows for degree-six orbits away from the fixed graph.
Remove their two diagonal columns (each sum is 6+b). -/
theorem compatibility (b : Nat) (xs : List Nat) (size : xs.length = 22)
    (row : xs.sum + 2*b = 102)
    (norm : (xs.map fun x => x*x).sum + 26*b + 2*(b*b) = 568) :
    b ≤ 5 ∧ (b = 5 → ∀ x ∈ xs, x = 4 ∨ x = 5) := by
  have g := gaps xs
  unfold squares at g
  constructor
  · apply Nat.le_of_not_gt
    intro gt
    have := Nat.mul_le_mul (show 6 ≤ b by omega) (show 6 ≤ b by omega)
    omega
  · rintro rfl
    exact g.2 (by omega)

/-- The two lists of 22 remaining entries are paired by column. -/
def combined (rows : List (Nat × Nat)) := rows.map fun (a,b) => a+b

private theorem moments (rows : List (Nat × Nat)) :
    (combined rows).sum = (rows.map Prod.fst).sum + (rows.map Prod.snd).sum ∧
    squares (combined rows) = squares (rows.map Prod.fst) + squares (rows.map Prod.snd) +
      2 * (rows.map fun (a,b) => a*b).sum := by
  induction rows with
  | nil => simp [combined, squares]
  | cons p rows ih =>
    rcases p with ⟨a,b⟩
    simp only [squares, combined, List.map_cons, List.sum_cons,
      Nat.add_mul, Nat.mul_add, Nat.mul_comm b a] at ih ⊢
    omega

private theorem count_fives (xs : List Nat) (h : ∀ x ∈ xs, x = 4 ∨ x = 5) :
    xs.sum = 4*xs.length + (xs.filter (· == 5)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases h x List.mem_cons_self with rfl | rfl <;> simp <;> omega

/-- Quotient row sums and scalar products imply the bound. At equality the
22 column sums have multiplicities 18 and 4, so no orbit has two tight partners. -/
theorem pair_bound (b : Nat) (rows : List (Nat × Nat)) (size : rows.length = 22)
    (left : 6 + b + (rows.map Prod.fst).sum = 57)
    (right : 6 + b + (rows.map Prod.snd).sum = 57)
    (sqL : 36 + b*b + ((rows.map Prod.fst).map fun x => x*x).sum = 185)
    (sqR : 36 + b*b + ((rows.map Prod.snd).map fun x => x*x).sum = 185)
    (dot : 12*b + (rows.map fun (a,c) => a*c).sum + b = 135) :
    b ≤ 5 ∧ (b = 5 →
      (∀ x ∈ combined rows, x = 4 ∨ x = 5) ∧
      ((combined rows).filter (· == 5)).length = 4) := by
  have len : (combined rows).length = 22 := by simp [combined, size]
  have mom := moments rows
  unfold squares at mom
  have g := compatibility b (combined rows) len (by omega) (by omega)
  refine ⟨g.1, fun eq => ⟨g.2 eq, ?_⟩⟩
  have := count_fives _ (g.2 eq)
  omega

omit [DecidableRel adj] in
/-- The vertices in a labelled orbit, in code order. -/
def vertices (o : Orbit m adj) := (List.range 135).map o.point

omit [DecidableRel adj] in
theorem vertices_nodup (o : Orbit m adj) : (vertices o).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro a b ha hb ne eq
  exact ne (o.free _ _ (List.mem_range.mp ha) (List.mem_range.mp hb) eq)

/-- Local charts for one action on the exterior. No transversal or
orbit count is supplied. The chart at v is used only for exterior v. -/
structure Charts (m : MulTable) (adj : V → V → Prop) (outside : List V) where
  chart : V → Orbit m adj
  base : ∀ v ∈ outside, (chart v).point 0 = v
  stays : ∀ v ∈ outside, vertices (chart v) ⊆ outside
  same : ∀ u ∈ outside, ∀ v ∈ outside, (chart u).shift = (chart v).shift
  inverse : ∀ a, a < 135 → ∃ b, b < 135 ∧ m b a = 0

omit [DecidableRel adj] in
theorem Charts.overlap {outside : List V} (C : Charts m adj outside)
    (u : V) (hu : u ∈ outside) (v : V) (hv : v ∈ outside)
    (w : V) (hw : w ∈ vertices (C.chart u)) (hw' : w ∈ vertices (C.chart v)) :
    u ∈ vertices (C.chart v) := by
  obtain ⟨a, ha, ea⟩ := List.mem_map.mp hw
  obtain ⟨c, hc, ec⟩ := List.mem_map.mp hw'
  have la := List.mem_range.mp ha
  have lc := List.mem_range.mp hc
  obtain ⟨b, lb, inv⟩ := C.inverse a la
  refine List.mem_map.mpr ⟨m b c, List.mem_range.mpr ((C.chart v).closed b c lb lc), ?_⟩
  rw [← (C.chart v).act b c lb lc, ec, ← C.same u hu v hv, ← ea,
    (C.chart u).act b a lb la, inv, C.base u hu]

omit [DecidableRel adj] in
private theorem partition_aux [DecidableEq V] {outside : List V}
    (C : Charts m adj outside) (xs : List V) (nd : xs.Nodup) (sub : xs ⊆ outside)
    (stable : ∀ v ∈ xs, vertices (C.chart v) ⊆ xs) :
    ∃ reps : List V, reps ⊆ xs ∧ ((reps.map C.chart).flatMap vertices).Perm xs := by
  cases xs with
  | nil => exact ⟨[], fun _ h => h, .nil⟩
  | cons v xs =>
    let block := vertices (C.chart v)
    let rest := (v :: xs).filter fun x => decide (x ∉ block)
    have inc : block ⊆ v :: xs := stable v List.mem_cons_self
    have mem (x : V) : x ∈ rest ↔ x ∈ v :: xs ∧ x ∉ block := by simp [rest]
    have perm : (block ++ rest).Perm (v :: xs) := by
      apply (List.perm_ext_iff_of_nodup _ nd).mpr
      · intro x
        rw [List.mem_append, mem]
        by_cases h : x ∈ block
        · simp [h, inc h]
        · simp [h]
      · refine List.nodup_append.mpr ⟨vertices_nodup _, List.filter_sublist.nodup nd, ?_⟩
        intro a ha b hb eq
        exact ((mem b).mp hb).2 (eq ▸ ha)
    have smaller : rest.length < (v :: xs).length := by
      have e := perm.length_eq
      simp [block, vertices] at e
      simp only [List.length_cons]
      omega
    have restSub : rest ⊆ v :: xs := List.filter_sublist.subset
    have st : ∀ u ∈ rest, vertices (C.chart u) ⊆ rest := by
      intro u hu w hw
      have uin := restSub hu
      exact (mem w).mpr ⟨stable u uin hw, fun hb =>
        ((mem u).mp hu).2 (C.overlap u (sub uin) v (sub List.mem_cons_self) w hw hb)⟩
    obtain ⟨rs, hrs, hp⟩ := partition_aux C rest (List.filter_sublist.nodup nd)
      (fun _ h => sub (restSub h)) st
    refine ⟨v :: rs, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact List.mem_cons_self
      · exact restSub (hrs h)
    · exact (hp.append_left block).trans perm
termination_by xs.length

omit [DecidableRel adj] in
theorem partition [DecidableEq V] {outside : List V} (C : Charts m adj outside)
    (nd : outside.Nodup) (size : 10 + outside.length = 3250) :
    ∃ reps : List V, reps ⊆ outside ∧ ((reps.map C.chart).flatMap vertices).Perm outside ∧
      (reps.map C.chart).length = 24 := by
  obtain ⟨rs, sub, hp⟩ := partition_aux C outside nd (fun _ h => h) C.stays
  refine ⟨rs, sub, hp, ?_⟩
  have len (L : Family m adj) : (L.flatMap vertices).length = 135 * L.length := by
    induction L with
    | nil => rfl
    | cons o os ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp [vertices, Nat.mul_add, Nat.add_comm]
  have e := hp.length_eq
  rw [len] at e
  omega

/-- Choose representatives and apply the reduction. Spectral inputs must
hold for a transversal, with no assumption on its size. -/
theorem global_reduction [DecidableEq V] {outside : List V} (C : Charts m adj outside)
    (model : m = heis ∨ m = m27) (nd : outside.Nodup) (size : 10 + outside.length = 3250)
    (spectra : ∀ reps : List V, reps ⊆ outside →
      ((reps.map C.chart).flatMap vertices).Perm outside →
      let L := reps.map C.chart
      Spectral (hits L 1) ∧ Spectral (hits L 2) ∧ (∃ r : Nat, total L + 147 = 15*r)) :
    ∃ L : Family m adj, (L.flatMap vertices).Perm outside ∧ L.length = 24 ∧
      hits L 1 = 2 ∧ hits L 2 = 2 ∧
      (total L = 18 ∨ total L = 48 ∨ total L = 78 ∨ total L = 108) := by
  obtain ⟨rs, sub, perm, len⟩ := partition C nd size
  obtain ⟨one, two, tr⟩ := spectra rs sub perm
  exact ⟨_, perm, len, twice one, twice two, totals model _ (by rw [len]) one two tr⟩

end Moore57.OrbitDegree
