import Moore.Grp
/-! # What a subgroup can fix -/
set_option linter.all false
set_option linter.deprecated false
namespace Moore57
open Finset

/-- A graph on 3250 points, of degree 57 and diameter 2 without triangles or 4-cycles, with a faithful action
of `T` = C5×C5×C5. -/
structure Sys {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (s : T → V → V) : Prop where
  moore : IsMoore adj 57
  act : IsAct adj s
  card : Fintype.card V = 3250
  faith : ∀ x, x ≠ 0 → ∃ v, s x v ≠ v

section
variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {s : T → V → V}

/-- number of neighbours of `u` in `F` -/
def dg (adj : V → V → Prop) [DecidableRel adj] (F : Finset V) (u : V) : ℕ := (F.filter (adj u)).card

/-- `F` contains the common neighbours of its points -/
def Closed (adj : V → V → Prop) (F : Finset V) : Prop :=
  ∀ u ∈ F, ∀ w ∈ F, u ≠ w → ∀ c, adj u c → adj w c → c ∈ F

theorem no4 {k} (h : IsMoore adj k) {u v a b : V} (huv : u ≠ v) (h1 : adj u a) (h2 : adj v a) (h3 : adj u b) (h4 : adj v b) : a = b := by
  by_cases e : adj u v
  · exact absurd h2 (h.tri u v a e h1)
  · obtain ⟨c, -, hc⟩ := h.uniq u v huv e
    rw [hc a h1 h2, hc b h3 h4]

/-- a point outside a closed set has at most one neighbour in it -/
theorem outside {k} (h : IsMoore adj k) {F : Finset V} (hF : Closed adj F) {v : V} (hv : v ∉ F) {a b : V} (ha : a ∈ F) (hb : b ∈ F)
    (h1 : adj v a) (h2 : adj v b) : a = b := by
  by_contra hne
  exact hv (hF a ha b hb hne v (h.symm _ _ h1) (h.symm _ _ h2))

theorem common_card {k} (h : IsMoore adj k) {F : Finset V} (hF : Closed adj F) {u b : V} (hu : u ∈ F) (hb : b ∈ F) :
    ((F.filter fun a => adj u a ∧ adj a b).card : ℤ) = (if b = u then (dg adj F u : ℤ) - 1 else 0) + 1 - (if adj u b then 1 else 0) := by
  by_cases e : b = u
  · subst e
    have : (F.filter fun a => adj b a ∧ adj a b) = F.filter (adj b) := by
      ext a; simp only [mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h' => ⟨h'.1, h'.2, h.symm _ _ h'.2⟩⟩
    rw [this]; simp [dg, h.irr]
  · by_cases ha : adj u b
    · have : (F.filter fun a => adj u a ∧ adj a b) = ∅ := by
        ext a; simp only [mem_filter, notMem_empty, iff_false]
        rintro ⟨-, h1, h2⟩; exact h.tri u b a ha h1 (h.symm _ _ h2)
      rw [this]; simp [e, ha]
    · obtain ⟨c, hc, hc'⟩ := h.uniq u b (Ne.symm e) ha
      have : (F.filter fun a => adj u a ∧ adj a b) = {c} := by
        ext a; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨-, h1, h2⟩; exact hc' a h1 (h.symm _ _ h2)
        · rintro rfl; exact ⟨hF u hu b hb (Ne.symm e) a hc.1 hc.2, hc.1, h.symm _ _ hc.2⟩
      rw [this]; simp [e, ha]

theorem walk {k} (h : IsMoore adj k) {F : Finset V} (hF : Closed adj F) {u : V} (hu : u ∈ F) (g : V → ℤ) :
    ∑ a ∈ F.filter (adj u), ∑ b ∈ F.filter (adj a), g b
      = ((dg adj F u : ℤ) - 1) * g u + ∑ b ∈ F, g b - ∑ b ∈ F.filter (adj u), g b := by
  have e1 : ∑ a ∈ F.filter (adj u), ∑ b ∈ F.filter (adj a), g b
      = ∑ b ∈ F, ((F.filter fun a => adj u a ∧ adj a b).card : ℤ) * g b := by
    simp only [sum_filter, card_filter]
    push_cast
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : adj u a
    · simp only [h1, if_true, true_and]
      simp [ite_mul]
    · simp [h1]
  rw [e1, sum_congr rfl fun b hb => by rw [common_card h hF hu hb]]
  simp only [sub_mul, add_mul, one_mul, ite_mul, zero_mul, sum_sub_distrib, sum_add_distrib]
  rw [sum_ite_eq' F u, if_pos hu, ← sum_filter]

theorem closed_size (h : IsMoore adj 57) (hV : Fintype.card V = 3250) {F : Finset V} (hF : Closed adj F)
    (hne : F.Nonempty) (hd : ∀ u ∈ F, dg adj F u % 5 = 2) (hprop : F ≠ univ) :
    ∃ d, (d = 2 ∨ d = 7) ∧ F.card = d*d+1 ∧ ∀ u ∈ F, dg adj F u = d := by
  have E1 : ∀ u ∈ F, ∑ a ∈ F.filter (adj u), (dg adj F a : ℤ) = F.card - 1 := by
    intro u hu
    have := walk h hF hu (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    have e : ((F.filter (adj u)).card : ℤ) = dg adj F u := rfl
    rw [e] at this
    change ∑ a ∈ F.filter (adj u), ((F.filter (adj a)).card : ℤ) = _
    rw [this]; ring
  let S : ℤ := ∑ b ∈ F, (dg adj F b : ℤ)
  have E2 : ∀ u ∈ F, (dg adj F u : ℤ) * (F.card - 1) = ((dg adj F u : ℤ) - 1) * dg adj F u + S - (F.card - 1) := by
    intro u hu
    have := walk h hF hu (fun b => (dg adj F b : ℤ))
    rw [E1 u hu, sum_congr rfl fun a ha => E1 a (mem_filter.1 ha).1, sum_const, nsmul_eq_mul] at this
    exact this
  have E3 : ∀ u ∈ F, 2 * (dg adj F u : ℤ) ≤ F.card - 1 := by
    intro u hu
    rw [← E1 u hu]
    have : ∑ a ∈ F.filter (adj u), (2:ℤ) ≤ ∑ a ∈ F.filter (adj u), (dg adj F a : ℤ) := by
      refine sum_le_sum fun a ha => ?_
      have := hd a (mem_filter.1 ha).1; omega
    rw [sum_const, nsmul_eq_mul] at this
    have e : ((F.filter (adj u)).card : ℤ) = dg adj F u := rfl
    rw [e] at this; linarith
  obtain ⟨u, hu⟩ := hne
  have reg : ∀ w ∈ F, dg adj F w = dg adj F u := by
    intro w hw
    have h1 := E2 u hu
    have h2 := E2 w hw
    have h3 := E3 u hu
    have h4 := E3 w hw
    have h5 : ((dg adj F w : ℤ) - dg adj F u) * (dg adj F w + dg adj F u - F.card) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 h5 with e | e
    · have : (dg adj F w : ℤ) = dg adj F u := by linarith
      exact_mod_cast this
    · exfalso; linarith
  refine ⟨dg adj F u, ?_, ?_, reg⟩
  all_goals
    have hcard : F.card = dg adj F u * dg adj F u + 1 := by
      have := E1 u hu
      rw [sum_congr rfl fun a ha => by rw [reg a (mem_filter.1 ha).1], sum_const, nsmul_eq_mul] at this
      have e : ((F.filter (adj u)).card : ℤ) = dg adj F u := rfl
      rw [e] at this
      have : (F.card : ℤ) = ((dg adj F u * dg adj F u + 1 : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
  · -- edges leaving F
    have h57 : ∀ w ∈ F, dg adj F w + (Fᶜ.filter (adj w)).card = 57 := by
      intro w _
      rw [← h.deg w, dg, ← card_union_of_disjoint]
      · congr 1; ext a; simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]; tauto
      · rw [disjoint_left]; intro a ha hb
        exact (mem_compl.1 (mem_filter.1 hb).1) (mem_filter.1 ha).1
    have hout : ∑ w ∈ F, (Fᶜ.filter (adj w)).card ≤ Fᶜ.card := by
      simp only [card_filter]
      rw [sum_comm]
      calc _ ≤ ∑ a ∈ Fᶜ, 1 := by
            refine sum_le_sum fun a ha => ?_
            rw [← card_filter]
            refine card_le_one.2 fun b hb c hc => ?_
            rw [mem_filter] at hb hc
            exact outside h hF (mem_compl.1 ha) hb.1 hc.1 (h.symm _ _ hb.2) (h.symm _ _ hc.2)
        _ = _ := by simp
    have hsum : ∑ w ∈ F, (Fᶜ.filter (adj w)).card = F.card * (57 - dg adj F u) := by
      rw [sum_const_nat (m := 57 - dg adj F u)]
      intro w hw; have := h57 w hw; rw [reg w hw] at this; omega
    have hc : F.card + Fᶜ.card = 3250 := by rw [card_add_card_compl, hV]
    have hF' : F.card ≠ 3250 := by
      intro e; apply hprop; rw [← card_eq_iff_eq_univ, e, hV]
    have hdu := hd u hu
    have hle := h57 u hu
    rw [hsum] at hout
    generalize dg adj F u = d at *
    have : d ≤ 57 := by omega
    interval_cases d <;> first | (left; rfl) | (right; rfl) | (exfalso; omega)
  · exact hcard

/-! ## Fixed points of subgroups -/
/-- points fixed by all of `Q` -/
def Fx (s : T → V → V) (Q : Finset T) : Finset V := univ.filter fun v => ∀ x ∈ Q, s x v = v

theorem mem_Fx {Q : Finset T} {v : V} : v ∈ Fx s Q ↔ Q ⊆ St s v := by
  simp only [Fx, mem_filter, mem_univ, true_and, subset_iff, mem_St]

theorem closed_Fx {k} (h : IsMoore adj k) (hs : IsAct adj s) (Q : Finset T) : Closed adj (Fx s Q) := by
  intro u hu w hw hne c h1 h2
  rw [mem_Fx] at *
  intro x hx
  rw [mem_St]
  have e1 := (mem_St _ _).1 (hu hx)
  have e2 := (mem_St _ _).1 (hw hx)
  refine no4 h hne ?_ ?_ h1 h2
  · rw [← e1, hs.adj_iff]; exact h1
  · rw [← e2, hs.adj_iff]; exact h2

theorem Fx_inv (hs : IsAct adj s) (Q : Finset T) (x : T) {v : V} (hv : v ∈ Fx s Q) : s x v ∈ Fx s Q := by
  rw [mem_Fx] at *; rwa [St_act hs]

/-- points of an invariant set that are moved by `x` come in fives -/
theorem moved_div (hs : IsAct adj s) (j : Fin 31) (B : Finset V) (hB : ∀ v ∈ B, ∀ x ∈ line j, s x v ∈ B)
    (hm : ∀ v ∈ B, pt j ∉ St s v) : 5 ∣ B.card := by
  have := card_orbits hs (sub_line j) B hB 5 ?_
  · rw [this]; exact dvd_mul_left _ _
  · intro v hv
    have := card_orb hs (sub_line j) v
    have h1 : (line j ∩ St s v) = {0} := by
      ext x; rw [mem_inter, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra h0
        obtain ⟨j', h3, h4⟩ := on_line' (sub_inter (sub_line j) (sub_St hs v)) h0 (mem_inter.2 ⟨h1, h2⟩)
        rw [mem_inter] at h4
        have := line_inj _ _ h4.1; subst this
        exact hm v hv h4.2
      · rintro rfl; exact ⟨(sub_line j).zero, (sub_St hs v).zero⟩
    rw [h1, card_singleton, card_line, mul_one] at this; exact this

theorem dg_step (hs : IsAct adj s) (j : Fin 31) (B : Finset V) (hB : ∀ v ∈ B, ∀ x ∈ line j, s x v ∈ B) :
    (B.filter fun v => pt j ∈ St s v).card % 5 = B.card % 5 := by
  have h1 := card_filter_add_card_filter_not (s := B) (fun v => pt j ∈ St s v)
  have h2 : 5 ∣ (B.filter fun v => ¬ pt j ∈ St s v).card := by
    refine moved_div hs j _ ?_ ?_
    · intro v hv x hx
      rw [mem_filter] at *; rw [St_act hs]; exact ⟨hB v hv.1 x hx, hv.2⟩
    · intro v hv; exact (mem_filter.1 hv).2
  omega

variable (S : Sys adj s)
include S

theorem nbr_inv {u : V} {x : T} (hx : x ∈ St s u) {v : V} (hv : adj u v) : adj u (s x v) := by
  have := (S.act.adj_iff x u v).2 hv
  rwa [(mem_St _ _).1 hx] at this

theorem Fx_line_deg (j : Fin 31) {u : V} (hu : pt j ∈ St s u) : dg adj (Fx s (line j)) u % 5 = 2 := by
  have := dg_step S.act j (univ.filter (adj u)) ?_
  · rw [S.moore.deg] at this
    rw [show dg adj (Fx s (line j)) u = ((univ.filter (adj u)).filter fun v => pt j ∈ St s v).card from ?_, this]
    unfold dg; congr 1; ext v
    simp only [mem_filter, mem_Fx, mem_univ, true_and, line_sub (sub_St S.act v)]; tauto
  · intro v hv x hx
    simp only [mem_filter, mem_univ, true_and] at *
    exact nbr_inv S ((line_sub (sub_St S.act u) j).2 hu hx) hv

theorem Fx_plane_deg (i : Fin 31) {u : V} (hu : plane i ⊆ St s u) : dg adj (Fx s (plane i)) u % 5 = 2 := by
  obtain ⟨j, j', hne, h1, h2⟩ : ∃ j j', j ≠ j' ∧ inc i j ∧ inc i j' := by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (show 1 < (univ.filter fun j => inc i j).card by rw [six]; norm_num)
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact ⟨a, b, hab, ha, hb⟩
  have hj : pt j ∈ St s u := hu ((pt_mem_plane _ _).2 h1)
  have hj' : pt j' ∈ St s u := hu ((pt_mem_plane _ _).2 h2)
  have := dg_step S.act j' ((Fx s (line j)).filter (adj u)) ?_
  · rw [← Fx_line_deg S j hj]
    rw [show dg adj (Fx s (plane i)) u = (((Fx s (line j)).filter (adj u)).filter fun v => pt j' ∈ St s v).card from ?_, this]
    · rfl
    unfold dg; congr 1; ext v
    simp only [mem_filter, mem_Fx, line_sub (sub_St S.act v)]
    constructor
    · rintro ⟨h3, h4⟩; exact ⟨⟨h3 ((pt_mem_plane _ _).2 h1), h4⟩, h3 ((pt_mem_plane _ _).2 h2)⟩
    · rintro ⟨⟨h3, h4⟩, h5⟩; exact ⟨span_plane (sub_St S.act v) h1 h2 hne h3 h5, h4⟩
  · intro v hv x hx
    rw [mem_filter] at *
    exact ⟨Fx_inv S.act _ _ hv.1, nbr_inv S ((line_sub (sub_St S.act u) j').2 hj' hx) hv.2⟩

theorem Fx_prop {Q : Finset T} {x : T} (hx : x ∈ Q) (h0 : x ≠ 0) : Fx s Q ≠ univ := by
  intro e
  obtain ⟨v, hv⟩ := S.faith x h0
  apply hv
  have : v ∈ Fx s Q := by rw [e]; exact mem_univ _
  exact (mem_St _ _).1 (mem_Fx.1 this hx)

/-- a line fixes nothing, a graph of degree 2 on 5 points, or a graph of degree 7 on 50 points -/
theorem Fx_line_size (j : Fin 31) (hne : (Fx s (line j)).Nonempty) :
    ∃ d, (d = 2 ∨ d = 7) ∧ (Fx s (line j)).card = d*d+1 ∧ ∀ u ∈ Fx s (line j), dg adj (Fx s (line j)) u = d :=
  closed_size S.moore S.card (closed_Fx S.moore S.act _) hne
    (fun u hu => Fx_line_deg S j (mem_Fx.1 hu (pt_mem_line j))) (Fx_prop S (pt_mem_line j) (pt_ne j))

theorem Fx_plane_size (i : Fin 31) (hne : (Fx s (plane i)).Nonempty) :
    ∃ d, (d = 2 ∨ d = 7) ∧ (Fx s (plane i)).card = d*d+1 ∧ ∀ u ∈ Fx s (plane i), dg adj (Fx s (plane i)) u = d := by
  obtain ⟨j, hj⟩ : ∃ j, inc i j := by
    obtain ⟨j, hj⟩ := card_pos.1 (show 0 < (univ.filter fun j => inc i j).card by rw [six]; norm_num)
    exact ⟨j, by simpa using hj⟩
  exact closed_size S.moore S.card (closed_Fx S.moore S.act _) hne
    (fun u hu => Fx_plane_deg S i (mem_Fx.1 hu)) (Fx_prop S ((pt_mem_plane _ _).2 hj) (pt_ne j))

/-- **Separation.** If `w` is outside `Fx Q`, its neighbours in `Fx Q` are fixed by all that fixes `w`. -/
theorem separation {Q : Finset T} {v w : V} (hv : v ∈ Fx s Q) (hw : w ∉ Fx s Q) (h : adj v w) : St s w ⊆ St s v := by
  intro x hx
  rw [mem_St]
  have h1 := nbr_inv S hx (S.moore.symm _ _ h)
  exact outside S.moore (closed_Fx S.moore S.act Q) hw (Fx_inv S.act Q x hv) hv h1 (S.moore.symm _ _ h)

/-- neighbours have comparable stabilisers -/
theorem comparable {v w : V} (h : adj v w) : St s v ⊆ St s w ∨ St s w ⊆ St s v := by
  by_cases hw : w ∈ Fx s (St s v)
  · exact Or.inl (mem_Fx.1 hw)
  · exact Or.inr (separation S (mem_Fx.2 (Subset.refl _)) hw h)

/-- at most 7 neighbours of a point are fixed by a nonzero element -/
theorem nbr_fixed_le {u : V} {x : T} (hx : x ≠ 0) (hu : x ∈ St s u) :
    ((univ.filter (adj u)).filter fun v => x ∈ St s v).card ≤ 7 := by
  obtain ⟨j, hj, hjQ⟩ := on_line' (sub_St S.act u) hx hu
  have hF : u ∈ Fx s (line j) := mem_Fx.2 ((line_sub (sub_St S.act u) j).2 hjQ)
  obtain ⟨d, hd, -, h2⟩ := Fx_line_size S j ⟨u, hF⟩
  have := h2 u hF
  have h3 : ((univ.filter (adj u)).filter fun v => x ∈ St s v) ⊆ (Fx s (line j)).filter (adj u) := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    obtain ⟨j', hj', hjQ'⟩ := on_line' (sub_St S.act v) hx hv.2
    have : j' = j := by
      obtain ⟨j'', h5, h6⟩ := on_line' (sub_inter (sub_line j) (sub_line j')) hx (mem_inter.2 ⟨hj, hj'⟩)
      rw [mem_inter] at h6
      rw [← line_inj _ _ h6.1, line_inj _ _ h6.2]
    subst this
    exact ⟨mem_Fx.2 ((line_sub (sub_St S.act v) _).2 hjQ'), hv.1⟩
  have := card_le_card h3
  unfold dg at *; omega

/-- `T` fixes no point -/
theorem no_fixed (u : V) : St s u ≠ univ := by
  intro hu
  have hN : ∀ v, adj u v → ∀ x, adj u (s x v) := fun v hv x => nbr_inv S (by rw [hu]; exact mem_univ _) hv
  -- a neighbour which is moved has a plane as stabiliser
  have hpl : ∀ v, adj u v → St s v ≠ univ → ∃ i, St s v = plane i := by
    intro v hv hne
    have ho := card_orb S.act sub_univ v
    rw [univ_inter, card_T] at ho
    have hsub : orb s univ v ⊆ univ.filter (adj u) := by
      intro w hw; obtain ⟨x, -, rfl⟩ := mem_image.1 hw
      simp only [mem_filter, mem_univ, true_and]; exact hN v hv x
    have hle := card_le_card hsub
    rw [S.moore.deg] at hle
    rcases sub_class (sub_St S.act v) with e | ⟨j, e⟩ | ⟨i, e⟩ | e
    · rw [e, card_singleton] at ho; omega
    · exfalso
      rw [e, card_line] at ho
      have := nbr_fixed_le S (pt_ne j) (by rw [hu]; exact mem_univ _ : pt j ∈ St s u)
      have h2 : orb s univ v ⊆ (univ.filter (adj u)).filter fun v => pt j ∈ St s v := by
        intro w hw
        rw [mem_filter]; refine ⟨hsub hw, ?_⟩
        obtain ⟨x, -, rfl⟩ := mem_image.1 hw
        rw [St_act S.act, e]; exact pt_mem_line j
      have := card_le_card h2; omega
    · exact ⟨i, e⟩
    · exact absurd e hne
  have h5 : ∀ v, adj u v → St s v ≠ univ → (orb s univ v).card = 5 := by
    intro v hv hne
    obtain ⟨i, e⟩ := hpl v hv hne
    have ho := card_orb S.act sub_univ v
    rw [univ_inter, card_T, e, card_plane] at ho; omega
  have hfix : ((univ.filter (adj u)).filter fun v => St s v = univ).card ≤ 7 := by
    refine le_trans (card_le_card ?_) (nbr_fixed_le S (pt_ne 0) (by rw [hu]; exact mem_univ _ : pt 0 ∈ St s u))
    intro v hv; rw [mem_filter] at *; exact ⟨hv.1, by rw [hv.2]; exact mem_univ _⟩
  have htot := card_filter_add_card_filter_not (s := univ.filter (adj u)) (fun v => St s v = univ)
  rw [S.moore.deg] at htot
  obtain ⟨v, hv⟩ := card_pos.1 (show 0 < ((univ.filter (adj u)).filter fun v => ¬ St s v = univ).card by omega)
  have hv' := hv
  simp only [mem_filter, mem_univ, true_and] at hv'
  obtain ⟨w, hw⟩ := card_pos.1 (show 0 < (((univ.filter (adj u)).filter fun v => ¬ St s v = univ) \ orb s univ v).card by
    have := le_card_sdiff (orb s univ v) ((univ.filter (adj u)).filter fun v => ¬ St s v = univ)
    rw [h5 v hv'.1 hv'.2] at this; omega)
  rw [mem_sdiff] at hw
  obtain ⟨hw', hwo⟩ := hw
  simp only [mem_filter, mem_univ, true_and] at hw'
  obtain ⟨i, hi⟩ := hpl v hv'.1 hv'.2
  obtain ⟨i', hi'⟩ := hpl w hw'.1 hw'.2
  obtain ⟨j, h1, h2⟩ : ∃ j, inc i j ∧ inc i' j := by
    by_cases e : i = i'
    · subst e
      obtain ⟨j, hj⟩ := card_pos.1 (show 0 < (univ.filter fun j => inc i j).card by rw [six]; norm_num)
      have : inc i j := by simpa using hj
      exact ⟨j, this, this⟩
    · exact common_line e
  have hle := nbr_fixed_le S (pt_ne j) (by rw [hu]; exact mem_univ _ : pt j ∈ St s u)
  have hsub : orb s univ v ∪ orb s univ w ⊆ (univ.filter (adj u)).filter fun v => pt j ∈ St s v := by
    intro a ha
    simp only [mem_filter, mem_univ, true_and]
    rcases mem_union.1 ha with ha | ha <;> obtain ⟨x, -, rfl⟩ := mem_image.1 ha
    · exact ⟨hN v hv'.1 x, by rw [St_act S.act, hi]; exact (pt_mem_plane _ _).2 h1⟩
    · exact ⟨hN w hw'.1 x, by rw [St_act S.act, hi']; exact (pt_mem_plane _ _).2 h2⟩
  have hdis : Disjoint (orb s univ v) (orb s univ w) := by
    rw [disjoint_left]; intro a ha hb
    apply hwo
    rw [← orb_eq S.act sub_univ ha, orb_eq S.act sub_univ hb]
    exact self_mem_orb S.act sub_univ w
  have := card_le_card hsub
  rw [card_union_of_disjoint hdis, h5 v hv'.1 hv'.2, h5 w hw'.1 hw'.2] at this
  omega
end
end Moore57
