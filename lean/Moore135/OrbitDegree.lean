import Std

/-! Local degree in the two noncommutative order-135 models.
The input is a selection of inverse pairs. Only the local walk condition
is assumed. The two finite computations use Lean's native compiler. -/
namespace Moore57.OrbitDegree

abbrev MulTable := Nat → Nat → Nat

/-- Mixed radix code x + 5*a + 15*b + 45*c for C5 times UT(3,3). -/
def heis (g h : Nat) : Nat :=
  (g + h) % 5 + 5 * ((g / 5 + h / 5) % 3) + 15 * ((g / 15 + h / 15) % 3) +
    45 * ((g / 45 + h / 45 + (g / 5) * (h / 15)) % 3)

/-- Code x + 5*a + 45*b for C5 times C9 ⋊ C3, with action by 4. -/
def m27 (g h : Nat) : Nat :=
  (g + h) % 5 + 5 * ((g / 5 + 4 ^ (g / 45) * (h / 5)) % 9) +
    45 * ((g / 45 + h / 45) % 3)

/-- Enumerate unordered inverse pairs once, in increasing code order. -/
def pairs (m : MulTable) : List (List Nat) :=
  (List.range 135).flatMap fun a =>
    ((List.range 135).filter fun b => a < b && m a b == 0).map fun b => [a,b]

/-- Endpoint list for one step and then two steps without returning to zero. -/
def walks (m : MulTable) (s : List Nat) : List Nat :=
  s ++ (s.flatMap fun a => (s.map (m a)).filter (· != 0))

def check (m : MulTable) (s : List Nat) : List (List Nat) → Bool
  | [] => decide (s.length ≤ 6)
  | p :: ps =>
    let t := s ++ p
    (if (walks m t).Nodup then check m t ps else true) && check m s ps

private theorem flat_mono {α β : Type} {f g : α → List β}
    (h : ∀ a, (f a).Sublist (g a)) {xs ys : List α} (s : xs.Sublist ys) :
    (xs.flatMap f).Sublist (ys.flatMap g) := by
  induction s with
  | slnil => exact .refl []
  | cons a _ ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a).append ih

private theorem walks_mono (m : MulTable) {s t : List Nat} (h : s.Sublist t) :
    (walks m s).Sublist (walks m t) :=
  h.append (flat_mono (fun a => (h.map (m a)).filter (· != 0)) h)

/-- A collision persists under extension. Therefore pruning cannot discard a
selection with distinct endpoints. -/
theorem check_sound (m : MulTable) {chosen pool : List (List Nat)}
    (sub : chosen.Sublist pool) (s : List Nat) (ok : check m s pool = true)
    (clean : (walks m (s ++ chosen.flatten)).Nodup) :
    (s ++ chosen.flatten).length ≤ 6 := by
  induction sub generalizing s with
  | slnil => simpa [check] using ok
  | cons p _ ih =>
    rw [check, Bool.and_eq_true] at ok
    exact ih s ok.2 clean
  | @cons_cons xs ys p _ ih =>
    rw [List.flatten_cons, ← List.append_assoc] at clean ⊢
    have good := (walks_mono m (List.sublist_append_left (s ++ p) xs.flatten)).nodup clean
    rw [check, Bool.and_eq_true, ite_eq_left good] at ok
    exact ih (s ++ p) ok.1 clean

/-- Hypotheses on the labels of the neighbours inside a regular orbit.
The last two fields express triangle exclusion and unique two-step paths. -/
structure Local (m : MulTable) (s : List Nat) : Prop where
  distinct : s.Nodup
  labels : ∀ a ∈ s, a < 135 ∧ a ≠ 0
  inverse : ∀ a b, a < 135 → b < 135 → m a b = 0 → (a ∈ s ↔ b ∈ s)
  triangle : ∀ a ∈ s, ∀ b ∈ s, m a b ∉ s
  unique : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s,
    m a b ≠ 0 → m a b = m c d → a = c ∧ b = d

private theorem clean_subset {m : MulTable} {s t : List Nat}
    (h : Local m s) (sub : t ⊆ s) (nd : t.Nodup) : (walks m t).Nodup := by
  refine List.nodup_append.mpr ⟨nd, List.pairwise_flatMap.mpr ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    rw [List.pairwise_filter, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nd
    intro b c hb hc ne nz _ eq
    exact ne (h.unique a (sub ha) b (sub hb) a (sub ha) c (sub hc)
      (by simpa using nz) eq).2
  · apply List.Pairwise.imp_of_mem _ nd
    intro a c ha hc ne x hx y hy eq
    obtain ⟨hx, nz⟩ := List.mem_filter.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
    exact ne (h.unique a (sub ha) b (sub hb) c (sub hc) d (sub hd)
      (by simpa using nz) eq).1
  · intro x hx y hy eq
    obtain ⟨a, ha, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
    exact h.triangle a (sub ha) b (sub hb) (eq ▸ sub hx)

private def certificate (m : MulTable) : Prop :=
  (pairs m).flatten.Nodup ∧
  (∀ a : Fin 135, a.val ≠ 0 → a.val ∈ (pairs m).flatten) ∧
  check m [] (pairs m) = true

private theorem pair_length {m : MulTable} (ps : List (List Nat))
    (sub : ps ⊆ pairs m) : ps.flatten.length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
    obtain ⟨a, _, hp⟩ := List.mem_flatMap.mp (sub (List.mem_cons_self (a := p) (l := ps)))
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
    simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem bound {m : MulTable} (cert : certificate m)
    {s : List Nat} (h : Local m s) : s.length ≤ 6 ∧ s.length % 2 = 0 := by
  let chosen := (pairs m).filter fun p => p.all fun x => decide (x ∈ s)
  have sub : chosen.Sublist (pairs m) := List.filter_sublist
  have nd : chosen.flatten.Nodup := by
    have inc := flat_mono (f := id) (g := id) (fun a => .refl a) sub
    simp only [List.flatMap_id] at inc
    exact inc.nodup cert.1
  have inside : chosen.flatten ⊆ s := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatten.mp hx
    exact of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hp).2 x hx)
  have covers : s ⊆ chosen.flatten := by
    intro x hx
    obtain ⟨lt, nz⟩ := h.labels x hx
    obtain ⟨p, hp, mem⟩ := List.mem_flatten.mp (cert.2.1 ⟨x, lt⟩ nz)
    refine List.mem_flatten.mpr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, mem⟩
    obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hb
    have iff := h.inverse a b (List.mem_range.mp ha) hb.1 hb.2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp [hx, iff.mp hx]
    · simp [hx, iff.mpr hx]
  have ok := check_sound m sub [] cert.2.2 (by simpa using clean_subset h inside nd)
  have eq := Nat.le_antisymm (h.distinct.length_le_of_subset covers)
    (nd.length_le_of_subset inside)
  rw [eq]
  exact ⟨by simpa using ok, by rw [pair_length chosen sub.subset]; omega⟩

private theorem certHeis : certificate heis := by unfold certificate; native_decide
private theorem certM27 : certificate m27 := by unfold certificate; native_decide

theorem even_degree {m : MulTable} (model : m = heis ∨ m = m27)
    {s : List Nat} (h : Local m s) : s.length % 2 = 0 := by
  rcases model with rfl | rfl
  · exact (bound certHeis h).2
  · exact (bound certM27 h).2

/-- Internal degree bound for the exponent-three model. -/
theorem heis_degree {s : List Nat} (h : Local heis s) : s.length ≤ 6 :=
  (bound certHeis h).1

/-- Internal degree bound for the exponent-nine model. -/
theorem m27_degree {s : List Nat} (h : Local m27 s) : s.length ≤ 6 :=
  (bound certM27 h).1

/-- A regular orbit labelled by codes 0 through 134. Only the action laws
needed on this orbit and the local girth hypotheses are required. -/
structure Orbit {V : Type} (m : MulTable) (adj : V → V → Prop) where
  point : Nat → V
  shift : Nat → V → V
  closed : ∀ a b, a < 135 → b < 135 → m a b < 135
  free : ∀ a b, a < 135 → b < 135 → point a = point b → a = b
  act : ∀ a b, a < 135 → b < 135 → shift a (point b) = point (m a b)
  base : ∀ a, a < 135 → shift a (point 0) = point a
  injective : ∀ a, a < 135 → ∀ u v, shift a u = shift a v → u = v
  automorphism : ∀ a, a < 135 → ∀ u v, adj (shift a u) (shift a v) ↔ adj u v
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬adj u u
  triangleFree : ∀ u v w, adj u v → adj v w → ¬adj u w
  uniqueMiddle : ∀ u v w z, u ≠ z → adj u v → adj v z → adj u w → adj w z → v = w

variable {V : Type} {m : MulTable} {adj : V → V → Prop}

def Orbit.neighbours (o : Orbit m adj) [DecidableRel adj] : List Nat :=
  (List.range 135).filter fun a => decide (adj (o.point 0) (o.point a))

theorem Orbit.localConditions (o : Orbit m adj) [DecidableRel adj] :
    Local m o.neighbours := by
  have mem (a : Nat) : a ∈ o.neighbours ↔ a < 135 ∧ adj (o.point 0) (o.point a) := by
    simp [neighbours]
  have step (a b : Nat) (ha : a < 135) (hb : b < 135) :
      adj (o.point a) (o.point (m a b)) ↔ adj (o.point 0) (o.point b) := by
    simpa only [o.base a ha, o.act a b ha hb] using
      o.automorphism a ha (o.point 0) (o.point b)
  refine ⟨List.filter_sublist.nodup List.nodup_range, ?_, ?_, ?_, ?_⟩
  · intro a ha
    refine ⟨((mem a).mp ha).1, ?_⟩
    rintro rfl
    exact o.loopless _ ((mem 0).mp ha).2
  · intro a b ha hb eq
    have e := step a b ha hb
    rw [eq] at e
    rw [mem, mem, and_iff_right ha, and_iff_right hb, ← e]
    exact ⟨o.symm _ _, o.symm _ _⟩
  · intro a ha b hb hab
    obtain ⟨la, ea⟩ := (mem a).mp ha
    obtain ⟨lb, eb⟩ := (mem b).mp hb
    exact o.triangleFree _ _ _ ea ((step a b la lb).mpr eb) ((mem _).mp hab).2
  · intro a ha b hb c hc d hd nz eq
    obtain ⟨la, ea⟩ := (mem a).mp ha
    obtain ⟨lb, eb⟩ := (mem b).mp hb
    obtain ⟨lc, ec⟩ := (mem c).mp hc
    obtain ⟨ld, ed⟩ := (mem d).mp hd
    have diff : o.point 0 ≠ o.point (m a b) := by
      intro same
      exact nz (o.free _ _ (o.closed a b la lb) (by decide) same.symm)
    have ac := o.uniqueMiddle _ _ _ _ diff ea ((step a b la lb).mpr eb) ec
      (by rw [eq]; exact (step c d lc ld).mpr ed)
    have ac' := o.free _ _ la lc ac
    subst c
    exact ⟨rfl, o.free _ _ lb ld (o.injective a la _ _ (by
      rw [o.act a b la lb, o.act a d la ld, eq]))⟩

theorem orbit_degree (model : m = heis ∨ m = m27) (o : Orbit m adj)
    [DecidableRel adj] : o.neighbours.length ≤ 6 := by
  rcases model with rfl | rfl
  · exact heis_degree o.localConditions
  · exact m27_degree o.localConditions

end Moore57.OrbitDegree
