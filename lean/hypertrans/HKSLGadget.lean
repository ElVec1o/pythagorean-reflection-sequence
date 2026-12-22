import HKSLCore

/-!
# The gadget: words with five letters `P, Q, R`
-/

namespace HS

open Matrix HK

/-- `f(x) = τ`. -/
def Sol7 (V : List (Fin 3)) : Prop := ev rmu V 1 1 = 1 ∧ ev rmu V 0 1 - ev rsg V 0 0 = -1

lemma Sol7_congr {v w : List (Fin 3)} (h : ev rmu v = ev rmu w) : Sol7 v ↔ Sol7 w := by
  rw [Sol7, Sol7, h, ev_eq_of_mu rsg_sq h]

def Cond7 (V₁ V₂ V₃ V₄ : List (Fin 3)) : Prop :=
  ev rmu V₁ * ev rmu V₂ = 1 ∧ ev rmu V₂ * ev rmu V₃ = 1 ∧ ev rmu V₃ * ev rmu V₄ = 1 ∧ Sol7 V₁

/-! ### Powers of `B` -/

/-- `B ^ z` as a word. -/
def Bz (z : ℤ) : List (Fin 3) := if 0 ≤ z then pw [0, 2] z.toNat else pw [2, 0] (-z).toNat

lemma mu_ca : ev rmu [2, 0] = !![1, 0; 2, 1] := by rw [pair_ev]; simp [rmu]
lemma sg_ab : ev rsg [0, 1] = 1 := by decide
lemma sg_ba : ev rsg [1, 0] = 1 := by decide
lemma sg_ac : ev rsg [0, 2] = WW := by decide
lemma sg_ca : ev rsg [2, 0] = !![-1, -4; 4, 15] := by decide

lemma mu_Bz (z : ℤ) : ev rmu (Bz z) = !![1, 0; -2 * z, 1] := by
  rw [Bz]; split_ifs with h
  · rw [ev_pw, mu_ac, lower_pow, Int.toNat_of_nonneg h, mul_comm]
  · rw [ev_pw, mu_ca, lower_pow, Int.toNat_of_nonneg (by omega)]; congr 3; ring_nf

lemma sg_Aw (z : ℤ) : ev rsg (Aw z) = 1 := by
  rw [Aw]; split_ifs
  · rw [ev_pw, sg_ab, one_pow]
  · rw [ev_pw, sg_ba, one_pow]

lemma inv_pow (k : ℕ) : (!![-1, -4; 4, 15] : Matrix (Fin 2) (Fin 2) ℤ) ^ k = !![w k - 4 * x k, -x k; x k, w k] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [w_zero, x_zero]
  | succ k ih =>
    rw [pow_succ', ih, w_succ, x_succ, Matrix.mul_fin_two]
    congr 1; ring_nf

lemma sg_Bz_nonneg (k : ℕ) : ev rsg (Bz k) 0 0 = w k := by
  rw [Bz, if_pos (by omega), ev_pw, sg_ac, WW_pow]; rfl

lemma sg_Bz_neg (k : ℕ) : ev rsg (Bz (-k - 1)) 0 0 = -w k := by
  rw [Bz, if_neg (by omega), ev_pw, sg_ca, inv_pow, show (-(-(k : ℤ) - 1)).toNat = k + 1 by omega, w_succ, x_succ]
  simp; ring

lemma int_cases (z : ℤ) : (∃ k : ℕ, z = k) ∨ ∃ k : ℕ, z = -k - 1 := by
  rcases le_or_gt 0 z with h | h
  · exact Or.inl ⟨z.toNat, by omega⟩
  · exact Or.inr ⟨(-z - 1).toNat, by omega⟩

/-- The stabiliser of `c0` is trivial. -/
lemma stab_c0 {V : List (Fin 3)} (h1 : ev rmu V 0 1 = 0) (h2 : ev rmu V 1 1 = 1) (h3 : ev rsg V 0 0 = 1) :
    ev rmu V = 1 := by
  obtain ⟨_, ⟨m, hm⟩, _, a4, a5⟩ := mu_mod V
  have a6 := neg_one_pow_cases V.length
  rw [h2] at a4
  have a7 : (-1 : ℤ) ^ V.length = 1 := by omega
  rw [h1, h2, a7] at a5
  have e : ev rmu V = ev rmu (Bz (-m)) := by
    rw [mu_Bz]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, hm] <;> omega
  rw [ev_eq_of_mu rsg_sq e] at h3
  rw [e, mu_Bz]
  rcases int_cases (-m) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, sg_Bz_nonneg] at h3
    rcases k with _ | k
    · rw [hk]; simp [Matrix.one_fin_two]
    · have := w_step k; have := (wx_bd k).1; omega
  · rw [hk, sg_Bz_neg] at h3
    have := (wx_bd k).1; omega

/-! ### The word -/

section app
variable (V : List (Fin 3)) (u : List Lt)
lemma ls_app : ev rho (ls (V.map Sum.inl ++ u)) = ev rho V * ev rho (ls u) := by
  induction V with
  | nil => simp
  | cons i V ih => rw [List.map_cons, List.cons_append, ls, ev_cons, ih, ev_cons, Matrix.mul_assoc]
lemma cc_app : cc (V.map Sum.inl ++ u) = ev rho V * cc u := by
  induction V with
  | nil => simp
  | cons i V ih => rw [List.map_cons, List.cons_append, cc, ih, ev_cons, Matrix.mul_assoc]
lemma rr_app : rr (V.map Sum.inl ++ u) = rr u := by
  induction V with
  | nil => rfl
  | cons i V ih => rw [List.map_cons, List.cons_append, rr, ih]
lemma tt_app : tt (V.map Sum.inl ++ u) = tt u := by
  induction V with
  | nil => rfl
  | cons i V ih => rw [List.map_cons, List.cons_append, tt, ih]
lemma ls_end : ev rho (ls (V.map Sum.inl)) = ev rho V := by
  have := ls_app V []; rw [List.append_nil] at this; rw [this]; simp [ls]
lemma cc_end : cc (V.map Sum.inl) = 0 := by
  have := cc_app V []; rw [List.append_nil] at this; rw [this]; simp [cc]
lemma rr_end : rr (V.map Sum.inl) = 0 := by have := rr_app V []; rwa [List.append_nil] at this
lemma tt_end : tt (V.map Sum.inl) = 0 := by have := tt_app V []; rwa [List.append_nil] at this
end app

lemma cancel_ev (V : List (Fin 3)) {A : Matrix (Fin 4) (Fin 1) ℤ} (h : ev rho V * A = 0) : A = 0 := by
  have := congrArg (fun B => ev rho V.reverse * B) h
  simpa only [← Matrix.mul_assoc, ev_reverse_mul rho_sq, Matrix.one_mul, Matrix.mul_zero] using this

lemma ta_ne : ta ≠ 0 := by decide

lemma orders : ∀ y₁ y₂ y₃ : Fin 3 × Bool,
    ([.inr (2, true), .inr (0, true), .inr y₁, .inr y₂, .inr y₃] : List Lt).countP (isK 2) = 1 →
    ([.inr (2, true), .inr (0, true), .inr y₁, .inr y₂, .inr y₃] : List Lt).countP (isL (0, true)) = 1 →
    ([.inr (2, true), .inr (0, true), .inr y₁, .inr y₂, .inr y₃] : List Lt).countP (isK 0) = 2 →
    (y₁ = (0, false) ∧ y₂.1 = 1 ∧ y₃.1 = 1) ∨ (y₁.1 = 1 ∧ y₂ = (0, false) ∧ y₃.1 = 1) ∨
      (y₁.1 = 1 ∧ y₂.1 = 1 ∧ y₃ = (0, false)) := by decide

lemma countP_app (q : Lt → Bool) (hq : ∀ i, q (.inl i) = false) (V : List (Fin 3)) (u : List Lt) :
    (V.map Sum.inl ++ u).countP q = u.countP q := by
  rw [List.countP_append, List.countP_map, List.countP_eq_zero.2, zero_add]
  intro i _; simp [hq]

/-- The word with the letters `y₁, y₂, y₃`. -/
def gen (V₁ V₂ V₃ V₄ : List (Fin 3)) (y₁ y₂ y₃ : Fin 3 × Bool) : List Lt :=
  .inr (0, true) :: (V₁.map Sum.inl ++ .inr y₁ :: (V₂.map Sum.inl ++ .inr y₂ :: (V₃.map Sum.inl ++ .inr y₃ :: V₄.map Sum.inl)))

lemma count_gen (q : Lt → Bool) (hq : ∀ i, q (.inl i) = false) (V₁ V₂ V₃ V₄ : List (Fin 3)) (y₁ y₂ y₃ : Fin 3 × Bool) :
    (.inr (2, true) :: gen V₁ V₂ V₃ V₄ y₁ y₂ y₃ : List Lt).countP q =
      ([.inr (2, true), .inr (0, true), .inr y₁, .inr y₂, .inr y₃] : List Lt).countP q := by
  have h4 : (V₄.map Sum.inl : List Lt).countP q = 0 := by
    have := countP_app q hq V₄ []; rw [List.append_nil] at this; rw [this]; rfl
  simp only [gen, List.countP_cons, countP_app q hq, h4, List.countP_nil]

lemma ev_mu_of_rho {V W : List (Fin 3)} (h : ev rho V * ev rho W = 1) : ev rmu V * ev rmu W = 1 ∧ ev rsg V * ev rsg W = 1 := by
  rw [ev_rho, ev_rho, dsum_mul, dsum_eq_one] at h; exact h

/-- **The gadget**, first direction. -/
theorem gadget_mp {V₁ V₂ V₃ V₄ : List (Fin 3)} {y₁ y₂ y₃ : Fin 3 × Bool}
    (hf : full7 (.inr (2, true) :: gen V₁ V₂ V₃ V₄ y₁ y₂ y₃))
    (hl : (gen V₁ V₂ V₃ V₄ y₁ y₂ y₃).length % 2 = 0) :
    y₁ = (1, true) ∧ y₂ = (0, false) ∧ y₃ = (1, false) ∧ Cond7 V₁ V₂ V₃ V₄ := by
  have hm : mm (.inr (2, true) :: gen V₁ V₂ V₃ V₄ y₁ y₂ y₃) = 5 := by
    rw [mm, count_gen _ (fun _ => rfl)]; rfl
  obtain ⟨-, -, hs⟩ := stat7 hf (by rw [List.length_cons]; omega)
  obtain ⟨s1, s2, s3⟩ := hs hm
  rw [count_gen _ (fun _ => rfl)] at s1 s2 s3
  obtain ⟨h1, h2, h3, h4⟩ := (full7_iff _).1 hf
  rcases orders _ _ _ s1 s2 s3 with ⟨rfl, h5, h6⟩ | ⟨h5, rfl, h6⟩ | ⟨h5, h6, rfl⟩
  · exfalso
    obtain ⟨_, e⟩ := y₂; obtain ⟨_, e'⟩ := y₃
    simp only at h5 h6; subst h5 h6
    simp only [gen, tt, cc, tt_app, cc_app, tt_end, cc_end] at h3 h4
    simp [eps] at h3 h4
    have h7 := cancel_ev _ h4
    rw [h7] at h3
    exact ta_ne (by simpa using h3)
  · obtain ⟨_, e⟩ := y₁; obtain ⟨_, e'⟩ := y₃
    simp only at h5 h6; subst h5 h6
    simp only [gen, tt, cc, rr, ls, tt_app, cc_app, rr_app, ls_app, tt_end, cc_end, rr_end, ls_end] at h1 h2 h3 h4
    simp [eps] at h3 h4
    simp only [zero_add, Fin.isValue, if_true, Fin.reduceEq, if_false, h1, eps, Bool.false_eq_true, one_smul, neg_smul,
      Matrix.mul_one] at h2
    rw [h4] at h3
    -- the corner
    have k3 := h3
    have hc3 : ∀ z : ℤ, ev rho V₃ * (z • c0) = z • (ev rho V₃ * c0) := fun z => Matrix.mul_smul _ _ _
    have hsol : e' = false ∧ Sol7 V₃ := by
      have a := mu_mod V₃
      have b := sg_mod V₃
      have c := neg_one_pow_cases V₃.length
      cases e'
      · refine ⟨rfl, ?_⟩
        simp [ev_rho, R0_mul_c0] at k3
        have k0 := congrFun (congrFun k3 0) 0
        have k1 := congrFun (congrFun k3 1) 0
        simp [ta] at k0 k1
        exact ⟨by omega, by omega⟩
      · exfalso
        simp [ev_rho, R0_mul_c0] at k3
        have k0 := congrFun (congrFun k3 0) 0
        have k1 := congrFun (congrFun k3 1) 0
        simp [ta] at k0 k1
        omega
    obtain ⟨rfl, hsol⟩ := hsol
    -- the column block
    have h7 := cancel_ev _ h4
    have k4 : ev rho V₂ * (ev rho V₃ * c0) = eps e • c0 := by
      simp only [Bool.false_eq_true, if_false, Matrix.mul_neg] at h7
      rw [neg_add_eq_zero.1 h7]; cases e <;> simp [eps]
    rw [← Matrix.mul_assoc, ← ev_append, ev_rho, mul_c0] at k4
    have q0 := congrFun (congrFun k4 0) 0
    have q1 := congrFun (congrFun k4 1) 0
    have q2 := congrFun (congrFun k4 2) 0
    simp [c0] at q0 q1 q2
    have he : e = true := by
      by_contra h0
      have h0 : e = false := by simpa using h0
      subst h0
      have a := mu_mod (V₂ ++ V₃)
      have b := sg_mod (V₂ ++ V₃)
      have c := neg_one_pow_cases (V₂ ++ V₃).length
      simp only [eps, Bool.false_eq_true, if_false] at q1 q2
      omega
    subst he
    have h23 := stab_c0 q0 q1 q2
    rw [ev_append] at h23
    -- the row block
    have h34 : ev rmu V₃ * ev rmu V₄ = 1 := by
      have r1 : R0 * (ev rho V₃ * ev rho V₄) = R0 := by
        have := neg_add_eq_zero.1 h2; exact this
      rw [← ev_append, ev_rho, R0_mul] at r1
      rw [← ev_append]
      have t0 := congrFun (congrFun r1 0) 0
      have t1 := congrFun (congrFun r1 0) 1
      have t2 := congrFun (congrFun r1 1) 0
      have t3 := congrFun (congrFun r1 1) 1
      simp [R0] at t0 t1 t2 t3
      ext i j; fin_cases i <;> fin_cases j <;> simp [t0, t1, t2, t3]
    have h1234 : ev rmu V₁ * (ev rmu V₂ * (ev rmu V₃ * ev rmu V₄)) = 1 := by
      have k1 : ev rho (V₁ ++ (V₂ ++ (V₃ ++ V₄))) = 1 := by simp only [ev_append]; exact h1
      rw [ev_rho, dsum_eq_one] at k1
      simpa only [ev_append] using k1.1
    rw [h34, mul_one] at h1234
    refine ⟨rfl, rfl, rfl, h1234, h23, h34, (Sol7_congr ?_).2 hsol⟩
    calc ev rmu V₁ = ev rmu V₁ * (ev rmu V₂ * ev rmu V₃) := by rw [h23, mul_one]
      _ = _ := by rw [← mul_assoc, h1234, one_mul]
  · exfalso
    obtain ⟨_, e⟩ := y₁; obtain ⟨_, e'⟩ := y₂
    simp only at h5 h6; subst h5 h6
    simp only [gen, tt, cc, tt_app, cc_app, tt_end, cc_end] at h3 h4
    simp [eps] at h3 h4
    rw [h4] at h3
    exact ta_ne (by simpa using h3)

lemma gw_eq (V₁ V₂ V₃ V₄ : List (Fin 3)) : gw V₁ V₂ V₃ V₄ = gen V₁ V₂ V₃ V₄ (1, true) (0, false) (1, false) := rfl

/-- **The gadget**, second direction. -/
theorem gadget_mpr {V₁ V₂ V₃ V₄ : List (Fin 3)} (h : Cond7 V₁ V₂ V₃ V₄) : full7 (.inr (2, true) :: gw V₁ V₂ V₃ V₄) := by
  obtain ⟨h12, h23, h34, hS⟩ := h
  have lift : ∀ {v v' : List (Fin 3)}, ev rmu v * ev rmu v' = 1 → ev rho v * ev rho v' = 1 := by
    intro v v' h
    rw [← ev_append] at h ⊢
    exact ev_eq_of_mu (w := []) rho_sq h
  have r12 := lift h12
  have r23 := lift h23
  have r34 := lift h34
  have hS3 : Sol7 V₃ := by
    refine (Sol7_congr ?_).1 hS
    calc ev rmu V₁ = ev rmu V₁ * (ev rmu V₂ * ev rmu V₃) := by rw [h23, mul_one]
      _ = _ := by rw [← mul_assoc, h12, one_mul]
  have k3 : R0 * (ev rho V₃ * c0) = ta := by
    rw [ev_rho, R0_mul_c0, hS3.1, hS3.2]; rfl
  have hcc : ev rho V₂ * (ev rho V₃ * c0) = c0 := by rw [← Matrix.mul_assoc, r23, Matrix.one_mul]
  rw [full7_iff, gw_eq]
  simp only [gen, tt, cc, rr, ls, tt_app, cc_app, rr_app, ls_app, tt_end, cc_end, rr_end, ls_end]
  simp [eps, r34, r12, k3, hcc]

end HS

#print axioms HS.gadget_mp
#print axioms HS.gadget_mpr
