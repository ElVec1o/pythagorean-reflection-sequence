import HKGadget

/-!
# The words in `EE`, modulo 2 (Lemma 6)
-/

namespace HK

open Matrix Finset

/-! ### Reading off the four words -/

lemma split_inl (u : List Lt) : ∃ V : List (Fin 3), u = V.map Sum.inl ∨ ∃ y v, u = V.map Sum.inl ++ .inr y :: v := by
  induction u with
  | nil => exact ⟨[], Or.inl rfl⟩
  | cons x u ih =>
    rcases x with i | y
    · obtain ⟨V, rfl | ⟨y, v, rfl⟩⟩ := ih
      · exact ⟨i :: V, Or.inl rfl⟩
      · exact ⟨i :: V, Or.inr ⟨y, v, rfl⟩⟩
    · exact ⟨[], Or.inr ⟨y, u, rfl⟩⟩

lemma split_inl_pos {u : List Lt} {k : ℕ} (h : mm u = k + 1) :
    ∃ (V : List (Fin 3)) (y : Fin 3 × Bool) (v : List Lt), u = V.map Sum.inl ++ .inr y :: v ∧ mm v = k := by
  obtain ⟨V, rfl | ⟨y, v, rfl⟩⟩ := split_inl u
  · have := mm_inl_append V []
    rw [List.append_nil] at this
    rw [this] at h; simp [mm] at h
  · rw [mm_inl_append, mm_inr] at h
    exact ⟨V, y, v, rfl, by omega⟩

lemma split_inl_zero {u : List Lt} (h : mm u = 0) : ∃ V : List (Fin 3), u = V.map Sum.inl := by
  obtain ⟨V, rfl | ⟨y, v, rfl⟩⟩ := split_inl u
  · exact ⟨V, rfl⟩
  · rw [mm_inl_append, mm_inr] at h; omega

lemma order_unique : ∀ y₁ y₂ y₃ : Fin 3 × Bool,
    hz [.inr (2, true), .inr (0, true), .inr y₁, .inr y₂, .inr y₃] = (0, 0, 0) →
      y₁ = (1, true) ∧ y₂ = (0, false) ∧ y₃ = (1, false) := by decide

lemma hz_cons_congr (y : Fin 3 × Bool) {u v : List Lt} (h : hz u = hz v) : hz (.inr y :: u) = hz (.inr y :: v) := by
  obtain ⟨k, e⟩ := y
  simp only [hz, h]

lemma exists_gw {u : List Lt} (hf : full (.inr (2, true) :: u)) (hm : mm u = 4) (hh : u.head? = some (.inr (0, true))) :
    ∃ V₁ V₂ V₃ V₄, u = gw V₁ V₂ V₃ V₄ := by
  cases u with
  | nil => simp at hh
  | cons x u =>
    obtain rfl : x = .inr (0, true) := by simpa using hh
    rw [mm_inr] at hm
    obtain ⟨V₁, y₁, u₁, rfl, h1⟩ := split_inl_pos (k := 2) (by omega : mm u = 3)
    obtain ⟨V₂, y₂, u₂, rfl, h2⟩ := split_inl_pos h1
    obtain ⟨V₃, y₃, u₃, rfl, h3⟩ := split_inl_pos h2
    obtain ⟨V₄, rfl⟩ := split_inl_zero h3
    have h4 := adm_full.heis _ hf
    have h5 : hz (V₄.map Sum.inl) = hz [] := by
      have := hz_inl V₄ []; rwa [List.append_nil] at this
    have h6 : hz [.inr (2, true), .inr (0, true), .inr y₁, .inr y₂, .inr y₃] = (0, 0, 0) := by
      rw [← h4]
      refine hz_cons_congr _ (hz_cons_congr _ ?_)
      rw [hz_inl]; refine hz_cons_congr _ ?_
      rw [hz_inl]; refine hz_cons_congr _ ?_
      rw [hz_inl]; exact hz_cons_congr _ h5.symm
    obtain ⟨rfl, rfl, rfl⟩ := order_unique _ _ _ h6
    exact ⟨V₁, V₂, V₃, V₄, rfl⟩

lemma split_unique {V V' : List (Fin 3)} {y y' : Fin 3 × Bool} {v v' : List Lt}
    (h : V.map Sum.inl ++ .inr y :: v = V'.map Sum.inl ++ .inr y' :: v') : V = V' ∧ v = v' := by
  induction V generalizing V' with
  | nil =>
    cases V' with
    | nil => simp at h; exact ⟨rfl, h.2⟩
    | cons x V' => simp at h
  | cons x V ih =>
    cases V' with
    | nil => simp at h
    | cons x' V' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Sum.inl.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, h2⟩ := ih h
      exact ⟨rfl, h2⟩

abbrev Quad := List (Fin 3) × List (Fin 3) × List (Fin 3) × List (Fin 3)

lemma gw_injective : Function.Injective fun p : Quad => gw p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  rintro ⟨V₁, V₂, V₃, V₄⟩ ⟨V₁', V₂', V₃', V₄'⟩ h
  simp only [gw, List.cons.injEq, true_and] at h
  obtain ⟨e1, h1⟩ := split_unique h
  obtain ⟨e2, h2⟩ := split_unique h1
  obtain ⟨e3, h3⟩ := split_unique h2
  have e4 := List.map_injective_iff.2 Sum.inl_injective h3
  rw [e1, e2, e3, e4]

lemma mm_gw (V₁ V₂ V₃ V₄ : List (Fin 3)) : mm (gw V₁ V₂ V₃ V₄) = 4 := by
  have h4 : mm (V₄.map Sum.inl) = 0 := by
    have := mm_inl_append V₄ []; rwa [List.append_nil] at this
  simp only [gw, mm_inr, mm_inl_append, h4]

lemma length_gw (V₁ V₂ V₃ V₄ : List (Fin 3)) :
    (gw V₁ V₂ V₃ V₄).length = V₁.length + V₂.length + V₃.length + V₄.length + 4 := by simp [gw]; omega

/-! ### Involutions -/

lemma card_fixed {α : Type*} [DecidableEq α] (s : Finset α) (g : α → α) (hg : ∀ a ∈ s, g a ∈ s)
    (hgg : ∀ a ∈ s, g (g a) = a) : (s.card : ZMod 2) = ((s.filter fun a => g a = a).card : ZMod 2) := by
  rw [← card_filter_add_card_filter_not (s := s) (fun a => g a = a), Nat.cast_add, add_eq_left,
    card_eq_sum_ones, Nat.cast_sum]
  refine sum_involution (fun a _ => g a) (fun a _ => by decide) (fun a ha _ => (mem_filter.1 ha).2) (fun a ha => ?_)
    fun a ha => hgg a (mem_filter.1 ha).1
  rw [mem_filter] at ha ⊢
  exact ⟨hg a ha.1, fun h => ha.2 (by rw [hgg a ha.1] at h; exact h.symm)⟩

/-- Words of length at most `M`. -/
def wle (M : ℕ) : Finset (List (Fin 3)) := (range (M + 1)).biUnion (words (Fin 3))

lemma mem_wle {M : ℕ} {l : List (Fin 3)} : l ∈ wle M ↔ l.length ≤ M := by
  simp [wle, mem_words]

open Classical in
noncomputable def quads (M : ℕ) : Finset Quad := (wle M ×ˢ wle M ×ˢ wle M ×ˢ wle M).filter fun p =>
  p.1.length + p.2.1.length + p.2.2.1.length + p.2.2.2.length = M ∧ Cond p.1 p.2.1 p.2.2.1 p.2.2.2

lemma mem_quads {M : ℕ} {p : Quad} : p ∈ quads M ↔
    p.1.length + p.2.1.length + p.2.2.1.length + p.2.2.2.length = M ∧ Cond p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp only [quads, mem_filter, mem_product, mem_wle, and_iff_right_iff_imp]
  rintro ⟨h, _⟩; omega

open Classical in
lemma card_EE (M : ℕ) (hM : Even M) : (EE full (M + 4)).card = (quads M).card := by
  symm
  refine card_bij (fun p _ => gw p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ (fun _ _ _ _ h => gw_injective h) ?_
  · intro p hp
    rw [mem_quads] at hp
    rw [EE, mem_filter, mem_words, length_gw, hp.1]
    exact ⟨rfl, (gadget (by rw [hp.1]; exact hM)).2 hp.2, mm_gw _ _ _ _, rfl⟩
  · intro u hu
    rw [EE, mem_filter, mem_words] at hu
    obtain ⟨h1, h2, h3, h4⟩ := hu
    obtain ⟨V₁, V₂, V₃, V₄, rfl⟩ := exists_gw h2 h3 h4
    rw [length_gw] at h1
    have h5 : V₁.length + V₂.length + V₃.length + V₄.length = M := by omega
    exact ⟨(V₁, V₂, V₃, V₄), mem_quads.2 ⟨h5, (gadget (by rw [h5]; exact hM)).1 h2⟩, rfl⟩

lemma Cond.swap {V₁ V₂ V₃ V₄ : List (Fin 3)} (h : Cond V₁ V₂ V₃ V₄) : Cond V₃ V₄ V₁ V₂ := by
  obtain ⟨h12, h23, h34, hS⟩ := h
  have h13 : ev rmu V₁ = ev rmu V₃ := by
    calc ev rmu V₁ = ev rmu V₁ * (ev rmu V₂ * ev rmu V₃) := by rw [h23, mul_one]
      _ = _ := by rw [← mul_assoc, h12, one_mul]
  exact ⟨h34, by rw [h13]; exact mul_eq_one_comm.1 h34, h12, (Sol_congr h13).1 hS⟩

lemma ev_rev_of_mul {V W : List (Fin 3)} (h : ev rmu V * ev rmu W = 1) :
    ev rmu W.reverse = ev rmu V ∧ ev rmu V.reverse = ev rmu W := by
  constructor
  · calc ev rmu W.reverse = (ev rmu V * ev rmu W) * ev rmu W.reverse := by rw [h, one_mul]
      _ = _ := by rw [mul_assoc, ev_mul_reverse rmu_sq, mul_one]
  · calc ev rmu V.reverse = ev rmu V.reverse * (ev rmu V * ev rmu W) := by rw [h, mul_one]
      _ = _ := by rw [← mul_assoc, ev_reverse_mul rmu_sq, one_mul]

open Classical in
/-- The fourth power is a substitution modulo 2. -/
theorem card_quads (j : ℕ) : ((quads (8 * j)).card : ZMod 2) = (((words (Fin 3) (2 * j)).filter Sol).card : ZMod 2) := by
  rw [card_fixed (quads (8 * j)) (fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1))]
  rotate_left
  · intro p hp
    rw [mem_quads] at hp ⊢
    exact ⟨by simp only; omega, hp.2.swap⟩
  · intro p _; rfl
  rw [card_fixed _ (fun p => (p.2.1.reverse, p.1.reverse, p.2.1.reverse, p.1.reverse))]
  rotate_left
  · rintro ⟨V₁, V₂, V₃, V₄⟩ hp
    rw [mem_filter, mem_quads] at hp ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl, -, -⟩ := h3
    obtain ⟨e1, e2⟩ := ev_rev_of_mul h2.1
    refine ⟨⟨by simp only [List.length_reverse] at h1 ⊢; omega, ?_⟩, rfl⟩
    refine ⟨by rw [e1, e2]; exact h2.1, by rw [e1, e2]; exact h2.2.1, by rw [e1, e2]; exact h2.1, ?_⟩
    exact (Sol_congr e1).2 h2.2.2.2
  · rintro ⟨V₁, V₂, V₃, V₄⟩ hp
    rw [mem_filter] at hp
    have h3 := hp.2
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl, -, -⟩ := h3
    simp
  congr 1
  symm
  refine card_bij (fun V _ => (V, V.reverse, V, V.reverse)) ?_ ?_ ?_
  · intro V hV
    rw [mem_filter, mem_words] at hV
    have e1 := ev_mul_reverse rmu_sq V
    have e2 := ev_reverse_mul rmu_sq V
    simp only [mem_filter, mem_quads, List.length_reverse, List.reverse_reverse, and_true]
    exact ⟨by omega, e1, e2, e1, hV.2⟩
  · intro V _ W _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨V₁, V₂, V₃, V₄⟩ hp
    simp only [mem_filter, mem_quads, Prod.mk.injEq] at hp
    obtain ⟨⟨⟨h1, h2⟩, rfl, rfl, -, -⟩, h3, h4, -, -⟩ := hp
    subst h4
    refine ⟨_, mem_filter.2 ⟨mem_words.2 ?_, h2.2.2.2⟩, rfl⟩
    simp only [List.length_reverse] at h1 ⊢; omega

open Classical in
/-- **Lemma 6.** -/
theorem card_Sol (j : ℕ) : (((words (Fin 3) (2 * j)).filter Sol).card : ZMod 2) =
    (((range (j + 1)).filter fun t => ell t ≤ j).card : ZMod 2) := by
  choose l hl hlen hred using red_gs
  have hinj : ∀ t t', l t = l t' → t = t' := by
    intro t t' h
    have := congrArg List.length h
    rw [hlen, hlen] at this
    exact ell_strictMono.injective (by omega)
  have hS : ∀ w t, ev rmu w = ev rmu (gs t) ↔ red w = l t := by
    intro w t
    constructor
    · intro h; rw [red_eq_of_mu h, hred]
    · intro h; rw [← ev_red rmu_sq w, h, ← hred, ev_red rmu_sq]
  have h2 : ∀ w ∈ words (Fin 3) (2 * j), (if Sol w then (1 : ZMod 2) else 0) =
      ∑ t ∈ range (j + 1), if red w = l t then 1 else 0 := by
    intro w hw
    split_ifs with h
    · obtain ⟨t, ht⟩ := (Sol_iff w).1 h
      rw [hS] at ht
      rw [Finset.sum_eq_single t]
      · rw [if_pos ht]
      · intro t' _ hne
        rw [if_neg]; intro h'
        exact hne (hinj _ _ (by rw [← h', ht]))
      · intro hnot
        exfalso; apply hnot
        have hlw : (red w).length ≤ w.length := by
          clear * -
          induction w with
          | nil => exact le_rfl
          | cons x w ih =>
            rw [red_cons, List.length_cons]
            cases h : red w with
            | nil => simp [push]
            | cons y v =>
              rw [h, List.length_cons] at ih
              rw [push]; split_ifs
              · omega
              · simp only [List.length_cons]; omega
        rw [ht, hlen, mem_words.1 hw] at hlw
        have := ell_strictMono.le_apply (x := t)
        exact mem_range.2 (by omega)
    · symm
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [if_neg]; intro h'
      exact h ((Sol_iff w).2 ⟨t, (hS w t).2 h'⟩)
  rw [card_filter, Nat.cast_sum, card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_congr rfl h2, sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have := Nw_eq (2 * j) (hl t)
  rw [Nw] at this
  rw [this, hlen]
  refine if_congr ?_ rfl rfl
  omega

/-- The parity of the number of words in `EE`. -/
theorem EE_mod (j : ℕ) : (EE full (8 * j + 4)).card % 2 = ((range (j + 1)).filter fun t => ell t ≤ j).card % 2 := by
  have h := (card_quads j).trans (card_Sol j)
  rw [← card_EE (8 * j) ⟨4 * j, by ring⟩] at h
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).1 h

end HK
