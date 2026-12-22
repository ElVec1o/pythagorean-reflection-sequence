import HKSLGadget
import HKSLEll

/-!
# The solutions of `f(x) = τ` and the words with five letters, modulo 2

`Sol7_iff`: the solutions are `g_k`, `k ∈ ℤ`. `EE7_mod`: the number of words `P V₁ Q V₂ P⁻¹ V₃ Q⁻¹ V₄` of length
`8 j + 4` has the parity of the number of solutions of half length at most `j`.
-/

namespace HS

open Matrix Finset HK

def ay (t : ℕ) : ℤ := if t % 2 = 0 then -(2 * p (t / 2) - (t / 2 : ℕ)) else 2 * p (t / 2) - (t / 2 : ℕ) + 1
def az (t : ℕ) : ℤ := if t % 2 = 0 then (t / 2 : ℕ) else -(t / 2 : ℕ) - 1

/-- The solution with index `t`. -/
def gs7 (t : ℕ) : List (Fin 3) := Aw (ay t) ++ Bz (az t)

lemma mu_AB (y z : ℤ) : ev rmu (Aw y ++ Bz z) = !![1 + 4 * y * z, -2 * y; -2 * z, 1] := by
  rw [ev_append, mu_Aw, mu_Bz, Matrix.mul_fin_two]
  congr 1; ring_nf

lemma sg_AB (y z : ℤ) : ev rsg (Aw y ++ Bz z) = ev rsg (Bz z) := by rw [ev_append, sg_Aw, one_mul]

lemma gs_even (k : ℕ) : gs7 (2 * k) = Aw (-(2 * p k - k)) ++ Bz k := by
  rw [gs7, ay, az, if_pos (by omega), if_pos (by omega), show 2 * k / 2 = k by omega]
lemma gs_odd (k : ℕ) : gs7 (2 * k + 1) = Aw (2 * p k - k + 1) ++ Bz (-k - 1) := by
  rw [gs7, ay, az, if_neg (by omega), if_neg (by omega), show (2 * k + 1) / 2 = k by omega]

theorem Sol7_iff (V : List (Fin 3)) : Sol7 V ↔ ∃ t, ev rmu V = ev rmu (gs7 t) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, _, a4, a5⟩ := mu_mod V
    have a6 := neg_one_pow_cases V.length
    rw [h1] at a4
    have a7 : (-1 : ℤ) ^ V.length = 1 := by omega
    rw [h1, a7, hm, hn] at a5
    have e : ev rmu V = ev rmu (Aw (-m) ++ Bz (-n)) := by
      rw [mu_AB]
      ext i j; fin_cases i <;> fin_cases j <;> simp [h1, hm, hn]
      linear_combination a5
    rw [ev_eq_of_mu rsg_sq e, sg_AB, hm] at h2
    rw [e]
    rcases int_cases (-n) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, sg_Bz_nonneg] at h2
      have := p_eq k
      refine ⟨2 * k, ?_⟩
      rw [gs_even, hk, show -m = -(2 * (p k : ℤ) - k) by omega]
    · rw [hk, sg_Bz_neg] at h2
      have := p_eq k
      refine ⟨2 * k + 1, ?_⟩
      rw [gs_odd, hk, show -m = 2 * (p k : ℤ) - k + 1 by omega]
  · rintro ⟨t, ht⟩
    rw [Sol7_congr ht]
    rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
    · have := p_eq k
      rw [gs_even, Sol7, sg_AB, mu_AB, sg_Bz_nonneg]
      refine ⟨by simp, ?_⟩
      simp; omega
    · have := p_eq k
      rw [gs_odd, Sol7, sg_AB, mu_AB, sg_Bz_neg]
      refine ⟨by simp, ?_⟩
      simp; omega

theorem red_gs7 (t : ℕ) : ∃ l, Rd l ∧ l.length = 2 * ell t ∧ red (gs7 t) = l := by
  have nil : ∀ i, Rs i [] := fun i => ⟨trivial, fun y h => by simp at h⟩
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · refine ⟨[], trivial, by rw [show 2 * 0 = 0 from rfl, ell_zero]; rfl, ?_⟩
      rw [gs_even, p_zero]; rfl
    · have h1 := le_p (k + 1)
      obtain ⟨m, hm⟩ : ∃ m, 2 * p (k + 1) - (k + 1) = m + 1 := ⟨2 * p (k + 1) - (k + 1) - 1, by omega⟩
      have hA : Aw (-(2 * p (k + 1) - (k + 1 : ℕ))) = pw [1, 0] (m + 1) := by
        rw [Aw, if_neg (by omega)]; congr 1; omega
      have hB : Bz ((k + 1 : ℕ) : ℤ) = pw [0, 2] (k + 1) := by rw [Bz, if_pos (by omega)]; rfl
      set l := pw [1, 0] m ++ ([1, 2] ++ pw [0, 2] k) with hl
      have h0 : Rs 0 (pw [0, 2] k) := by
        have := (nil 0).pw (x := 0) (y := 2) (by decide) k
        rwa [List.append_nil] at this
      have h2 : Rs 1 ([1, 2] ++ pw [0, 2] k) :=
        ⟨Rd_cons_cons (by decide) h0.1 fun e => absurd (h0.2 _ e) (by decide), fun z hz => by simpa using hz.symm⟩
      have h3 : Rs 1 l := h2.pw (by decide) m
      have h4 : ev rmu (gs7 (2 * (k + 1))) = ev rmu l := by
        have hcomm : pw [1, 0] (m + 1) = pw [1, 0] m ++ [1, 0] := by
          rw [pw, pw, List.replicate_succ', List.flatten_append]; simp
        have haa : rmu 0 * rmu 0 = 1 := rmu_sq 0
        rw [gs_even, hA, hB, hcomm, pw_succ, hl]
        simp only [ev_append, pair_ev]
        simp only [mul_assoc]
        rw [← mul_assoc (rmu 0) (rmu 0), haa, one_mul]
      refine ⟨l, h3.1, ?_, by rw [red_eq_of_mu h4, red_eq_self h3.1]⟩
      rw [hl, List.length_append, List.length_append, length_pw, length_pw, ell_even]
      simp; omega
  · have h1 := le_p k
    obtain ⟨m, hm⟩ : ∃ m, 2 * p k - k = m := ⟨_, rfl⟩
    have hA : Aw (2 * p k - k + 1) = pw [0, 1] (m + 1) := by
      rw [Aw, if_pos (by omega)]; congr 1; omega
    have hB : Bz (-k - 1) = pw [2, 0] (k + 1) := by
      rw [Bz, if_neg (by omega)]; congr 1; omega
    have h0 : Rs 2 (pw [2, 0] (k + 1)) := by
      have := (nil 2).pw (x := 2) (y := 0) (by decide) (k + 1)
      rwa [List.append_nil] at this
    have h2 : Rs 0 ([0, 1] ++ pw [2, 0] (k + 1)) :=
      ⟨Rd_cons_cons (by decide) h0.1 fun e => absurd (h0.2 _ e) (by decide), fun z hz => by simpa using hz.symm⟩
    have h3 := h2.pw (y := 1) (by decide) m
    have hcomm : pw [0, 1] (m + 1) = pw [0, 1] m ++ [0, 1] := by
      rw [pw, pw, List.replicate_succ', List.flatten_append]; simp
    have h4 : gs7 (2 * k + 1) = pw [0, 1] m ++ ([0, 1] ++ pw [2, 0] (k + 1)) := by
      rw [gs_odd, hA, hB, hcomm, List.append_assoc]
    refine ⟨gs7 (2 * k + 1), by rw [h4]; exact h3.1, ?_, red_eq_self (by rw [h4]; exact h3.1)⟩
    rw [h4, List.length_append, List.length_append, length_pw, length_pw, ell_odd]
    simp; omega

/-! ### Words -/

lemma exists_gw7 {u : List Lt} (hf : full7 (.inr (2, true) :: u)) (hl : u.length % 2 = 0) (hm : mm u = 4)
    (hh : u.head? = some (.inr (0, true))) : ∃ V₁ V₂ V₃ V₄, u = gw V₁ V₂ V₃ V₄ ∧ Cond7 V₁ V₂ V₃ V₄ := by
  cases u with
  | nil => simp at hh
  | cons x u =>
    obtain rfl : x = .inr (0, true) := by simpa using hh
    rw [mm_inr] at hm
    obtain ⟨V₁, y₁, u₁, rfl, h1⟩ := split_inl_pos (k := 2) (by omega : mm u = 3)
    obtain ⟨V₂, y₂, u₂, rfl, h2⟩ := split_inl_pos h1
    obtain ⟨V₃, y₃, u₃, rfl, h3⟩ := split_inl_pos h2
    obtain ⟨V₄, rfl⟩ := split_inl_zero h3
    obtain ⟨rfl, rfl, rfl, h4⟩ := gadget_mp (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) (V₄ := V₄) hf hl
    exact ⟨V₁, V₂, V₃, V₄, rfl, h4⟩

open Classical in
noncomputable def quads7 (M : ℕ) : Finset Quad := (wle M ×ˢ wle M ×ˢ wle M ×ˢ wle M).filter fun p =>
  p.1.length + p.2.1.length + p.2.2.1.length + p.2.2.2.length = M ∧ Cond7 p.1 p.2.1 p.2.2.1 p.2.2.2

lemma mem_quads7 {M : ℕ} {p : Quad} : p ∈ quads7 M ↔
    p.1.length + p.2.1.length + p.2.2.1.length + p.2.2.2.length = M ∧ Cond7 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp only [quads7, mem_filter, mem_product, mem_wle, and_iff_right_iff_imp]
  rintro ⟨h, _⟩; omega

open Classical in
lemma card_EE7 (M : ℕ) (hM : Even M) : (EE full7 (M + 4)).card = (quads7 M).card := by
  symm
  refine card_bij (fun p _ => gw p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ (fun _ _ _ _ h => gw_injective h) ?_
  · intro p hp
    rw [mem_quads7] at hp
    rw [EE, mem_filter, mem_words, length_gw, hp.1]
    exact ⟨rfl, gadget_mpr hp.2, mm_gw _ _ _ _, rfl⟩
  · intro u hu
    rw [EE, mem_filter, mem_words] at hu
    obtain ⟨h1, h2, h3, h4⟩ := hu
    obtain ⟨V₁, V₂, V₃, V₄, rfl, h6⟩ := exists_gw7 h2 (by rw [h1]; have := Nat.even_iff.1 hM; omega) h3 h4
    rw [length_gw] at h1
    have h5 : V₁.length + V₂.length + V₃.length + V₄.length = M := by omega
    exact ⟨(V₁, V₂, V₃, V₄), mem_quads7.2 ⟨h5, h6⟩, rfl⟩

lemma Cond7.swap {V₁ V₂ V₃ V₄ : List (Fin 3)} (h : Cond7 V₁ V₂ V₃ V₄) : Cond7 V₃ V₄ V₁ V₂ := by
  obtain ⟨h12, h23, h34, hS⟩ := h
  have h13 : ev rmu V₁ = ev rmu V₃ := by
    calc ev rmu V₁ = ev rmu V₁ * (ev rmu V₂ * ev rmu V₃) := by rw [h23, mul_one]
      _ = _ := by rw [← mul_assoc, h12, one_mul]
  exact ⟨h34, by rw [h13]; exact mul_eq_one_comm.1 h34, h12, (Sol7_congr h13).1 hS⟩

open Classical in
/-- The fourth power is a substitution modulo 2. -/
theorem card_quads7 (j : ℕ) : ((quads7 (8 * j)).card : ZMod 2) = (((words (Fin 3) (2 * j)).filter Sol7).card : ZMod 2) := by
  rw [card_fixed (quads7 (8 * j)) (fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1))]
  rotate_left
  · intro p hp
    rw [mem_quads7] at hp ⊢
    exact ⟨by simp only; omega, hp.2.swap⟩
  · intro p _; rfl
  rw [card_fixed _ (fun p => (p.2.1.reverse, p.1.reverse, p.2.1.reverse, p.1.reverse))]
  rotate_left
  · rintro ⟨V₁, V₂, V₃, V₄⟩ hp
    rw [mem_filter, mem_quads7] at hp ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl, -, -⟩ := h3
    obtain ⟨e1, e2⟩ := ev_rev_of_mul h2.1
    refine ⟨⟨by simp only [List.length_reverse] at h1 ⊢; omega, ?_⟩, rfl⟩
    refine ⟨by rw [e1, e2]; exact h2.1, by rw [e1, e2]; exact h2.2.1, by rw [e1, e2]; exact h2.1, ?_⟩
    exact (Sol7_congr e1).2 h2.2.2.2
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
    simp only [mem_filter, mem_quads7, List.length_reverse, List.reverse_reverse, and_true]
    exact ⟨by omega, e1, e2, e1, hV.2⟩
  · intro V _ W _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨V₁, V₂, V₃, V₄⟩ hp
    simp only [mem_filter, mem_quads7, Prod.mk.injEq] at hp
    obtain ⟨⟨⟨h1, h2⟩, rfl, rfl, -, -⟩, h3, h4, -, -⟩ := hp
    subst h4
    refine ⟨_, mem_filter.2 ⟨mem_words.2 ?_, h2.2.2.2⟩, rfl⟩
    simp only [List.length_reverse] at h1 ⊢; omega

open Classical in
/-- **Lemma 6.** -/
theorem card_Sol7 (j : ℕ) : (((words (Fin 3) (2 * j)).filter Sol7).card : ZMod 2) =
    (((range (j + 1)).filter fun t => ell t ≤ j).card : ZMod 2) := by
  choose l hl hlen hred using red_gs7
  have hinj : ∀ t t', l t = l t' → t = t' := by
    intro t t' h
    have := congrArg List.length h
    rw [hlen, hlen] at this
    exact ell_strictMono.injective (by omega)
  have hS : ∀ w t, ev rmu w = ev rmu (gs7 t) ↔ red w = l t := by
    intro w t
    constructor
    · intro h; rw [red_eq_of_mu h, hred]
    · intro h; rw [← ev_red rmu_sq w, h, ← hred, ev_red rmu_sq]
  have h2 : ∀ w ∈ words (Fin 3) (2 * j), (if Sol7 w then (1 : ZMod 2) else 0) =
      ∑ t ∈ range (j + 1), if red w = l t then 1 else 0 := by
    intro w hw
    split_ifs with h
    · obtain ⟨t, ht⟩ := (Sol7_iff w).1 h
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
      exact h ((Sol7_iff w).2 ⟨t, (hS w t).2 h'⟩)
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
theorem EE7_mod (j : ℕ) : (EE full7 (8 * j + 4)).card % 2 = cnt j % 2 := by
  have h := (card_quads7 j).trans (card_Sol7 j)
  rw [← card_EE7 (8 * j) ⟨4 * j, by ring⟩] at h
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).1 h

end HS

#print axioms HS.EE7_mod
