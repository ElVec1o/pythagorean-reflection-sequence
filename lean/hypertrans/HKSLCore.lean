import HKQuad
import HKSLSeq

/-!
# The core in dimension 7

`blk7 x`, `x : Lt`, are the 9 matrices of `SL(7, ℤ)` in the block form `2 + 4 + 1`: `a, b, c` act by `μ ⊕ σ` on the middle
block, `P` has the block `R0`, `Q` the block `c0`, and `R` the corner `-τ` (so `R` here is the inverse of `R` in the
paper version). `full7 u`: the word `u` is equal to 1. `stat7`: the letter counts of a word of odd length equal to 1.
-/

namespace HS

open Matrix HK

/-- `σ`, with `σ(a) = σ(b) = S` and `σ(c) = S W`. -/
def rsg : Fin 3 → Mt 2 := ![!![0, 1; 1, 0], !![0, 1; 1, 0], !![-4, -1; 15, 4]]

lemma rsg_sq (x : Fin 3) : rsg x * rsg x = 1 := by revert x; decide

def rho (x : Fin 3) : Mt 4 := dsum (rmu x) (rsg x)

lemma rho_sq (x : Fin 3) : rho x * rho x = 1 := by
  rw [rho, dsum_mul, rmu_sq, rsg_sq, dsum_one]

lemma ev_rho (V : List (Fin 3)) : ev rho V = dsum (ev rmu V) (ev rsg V) := ev_dsum _ _ _

def R0 : Matrix (Fin 2) (Fin 4) ℤ := !![0, 1, 0, 0; 1, 0, -1, 0]
def c0 : Matrix (Fin 4) (Fin 1) ℤ := !![0; 1; 1; 0]
def ta : Matrix (Fin 2) (Fin 1) ℤ := !![1; -1]

lemma dsum22 (M S : Mt 2) : dsum M S = !![M 0 0, M 0 1, 0, 0; M 1 0, M 1 1, 0, 0; 0, 0, S 0 0, S 0 1; 0, 0, S 1 0, S 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma R0_mul (M S : Mt 2) : R0 * dsum M S = !![M 1 0, M 1 1, 0, 0; M 0 0, M 0 1, -S 0 0, -S 0 1] := by
  rw [dsum22]
  ext i j; fin_cases i <;> fin_cases j <;> simp [R0, Matrix.mul_apply, Fin.sum_univ_four]

lemma mul_c0 (M S : Mt 2) : dsum M S * c0 = !![M 0 1; M 1 1; S 0 0; S 1 0] := by
  rw [dsum22]
  ext i j; fin_cases i <;> fin_cases j <;> simp [c0, Matrix.mul_apply, Fin.sum_univ_four]

lemma R0_mul_c0 (M S : Mt 2) : R0 * (dsum M S * c0) = !![M 1 1; M 0 1 - S 0 0] := by
  rw [mul_c0]
  ext i j; fin_cases i <;> fin_cases j <;> simp [R0, Matrix.mul_apply, Fin.sum_univ_four, sub_eq_add_neg]

/-- The matrices of the letters. -/
def blk7 : Lt → Matrix ((Fin 2 ⊕ Fin 4) ⊕ Fin 1) ((Fin 2 ⊕ Fin 4) ⊕ Fin 1) ℤ
  | .inl i => tri (rho i) 1 0 0 0
  | .inr (k, e) => if k = 0 then tri 1 1 (eps e • R0) 0 0 else if k = 1 then tri 1 1 0 0 (eps e • c0) else
      tri 1 1 0 (-eps e • ta) 0

/-- The word is 1. -/
def full7 (u : List Lt) : Prop := (u.map blk7).prod = 1

/-! ### The blocks of a product -/

def ls : List Lt → List (Fin 3)
  | [] => []
  | .inl i :: u => i :: ls u
  | .inr _ :: u => ls u
def cc : List Lt → Matrix (Fin 4) (Fin 1) ℤ
  | [] => 0
  | .inl i :: u => rho i * cc u
  | .inr (k, e) :: u => if k = 1 then cc u + eps e • c0 else cc u
def rr : List Lt → Matrix (Fin 2) (Fin 4) ℤ
  | [] => 0
  | .inl _ :: u => rr u
  | .inr (k, e) :: u => if k = 0 then rr u + eps e • (R0 * ev rho (ls u)) else rr u
def tt : List Lt → Matrix (Fin 2) (Fin 1) ℤ
  | [] => 0
  | .inl _ :: u => tt u
  | .inr (k, e) :: u => if k = 0 then tt u + eps e • (R0 * cc u) else if k = 1 then tt u else tt u - eps e • ta

lemma fin3 (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide

lemma prod7 (u : List Lt) : (u.map blk7).prod = tri (ev rho (ls u)) 1 (rr u) (tt u) (cc u) := by
  induction u with
  | nil => exact tri_one.symm
  | cons y u ih =>
    rw [List.map_cons, List.prod_cons, ih]
    rcases y with i | ⟨k, e⟩
    · change tri (rho i) 1 0 0 0 * _ = _
      rw [tri_mul, tri_inj]
      simp [ls, rr, tt, cc, ev_cons]
    · rcases fin3 k with rfl | rfl | rfl
      · change tri 1 1 (eps e • R0) 0 0 * _ = _
        rw [tri_mul, tri_inj]
        simp [ls, rr, tt, cc]
      · change tri 1 1 0 0 (eps e • c0) * _ = _
        rw [tri_mul, tri_inj]
        simp [ls, rr, tt, cc]
      · change tri 1 1 0 (-eps e • ta) 0 * _ = _
        rw [tri_mul, tri_inj]
        simp [ls, rr, tt, cc, sub_eq_add_neg]

lemma full7_iff (u : List Lt) : full7 u ↔ ev rho (ls u) = 1 ∧ rr u = 0 ∧ tt u = 0 ∧ cc u = 0 := by
  rw [full7, prod7, tri_eq_one]; simp

/-! ### Congruences -/

lemma mu_mod (V : List (Fin 3)) : (2 : ℤ) ∣ ev rmu V 0 1 ∧ (2 : ℤ) ∣ ev rmu V 1 0 ∧ (4 : ℤ) ∣ ev rmu V 0 0 - 1 ∧
    (4 : ℤ) ∣ ev rmu V 1 1 - (-1) ^ V.length ∧
    ev rmu V 0 0 * ev rmu V 1 1 - ev rmu V 0 1 * ev rmu V 1 0 = (-1) ^ V.length := by
  induction V with
  | nil => simp
  | cons i V ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    rw [ev_cons, List.length_cons, pow_succ, ← h5]
    rw [← h5] at h4
    generalize ev rmu V = M at *
    rcases fin3 i with rfl | rfl | rfl <;>
      simp only [rmu, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val] <;>
      refine ⟨?_, ?_, ?_, ?_, by ring⟩ <;> omega

lemma sg_mod (V : List (Fin 3)) : (2 : ℤ) ∣ ev rsg V 0 0 - (V.length + 1) ∧ (2 : ℤ) ∣ ev rsg V 1 0 - V.length := by
  induction V with
  | nil => simp
  | cons i V ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [ev_cons, List.length_cons]
    generalize ev rsg V = M at *
    push_cast
    rcases fin3 i with rfl | rfl | rfl <;>
      simp only [rsg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val] <;>
      constructor <;> omega

lemma length_ls (u : List Lt) : (ls u).length + mm u = u.length := by
  induction u with
  | nil => rfl
  | cons y u ih =>
    rcases y with i | y
    · rw [mm_inl, List.length_cons, ls, List.length_cons]; omega
    · rw [mm_inr, List.length_cons, ls]; omega

lemma neg_one_pow_cases (n : ℕ) : (n % 2 = 0 ∧ (-1 : ℤ) ^ n = 1) ∨ (n % 2 = 1 ∧ (-1 : ℤ) ^ n = -1) := by
  rcases Nat.even_or_odd n with h | h
  · exact Or.inl ⟨Nat.even_iff.1 h, h.neg_one_pow⟩
  · exact Or.inr ⟨Nat.odd_iff.1 h, h.neg_one_pow⟩

lemma cc_mod (u : List Lt) : (2 : ℤ) ∣ cc u 1 0 - u.countP (isK 1) := by
  induction u with
  | nil => simp [cc]
  | cons y u ih =>
    rcases y with i | ⟨k, e⟩
    · have h1 : cc (.inl i :: u) 1 0 = rmu i 1 0 * cc u 0 0 + rmu i 1 1 * cc u 1 0 := by
        rw [cc, rho, dsum22, Matrix.mul_apply, Fin.sum_univ_four]; simp
      rw [h1, show (Sum.inl i :: u : List Lt).countP (isK 1) = u.countP (isK 1) by simp [isK]]
      rcases fin3 i with rfl | rfl | rfl <;> simp [rmu] <;> omega
    · rcases fin3 k with rfl | rfl | rfl
      · simpa [cc, isK] using ih
      · have h1 : cc (.inr (1, e) :: u) 1 0 = cc u 1 0 + eps e := by simp [cc, c0]
        rw [h1, show (Sum.inr (1, e) :: u : List Lt).countP (isK 1) = u.countP (isK 1) + 1 by simp [isK]]
        cases e <;> simp [eps] <;> omega
      · simpa [cc, isK] using ih

lemma rr_mod (u : List Lt) : (2 : ℤ) ∣ rr u 0 1 - u.countP (isK 0) ∧
    (4 : ℤ) ∣ rr u 1 0 - (2 * u.countP (isL (0, true)) - u.countP (isK 0)) := by
  induction u with
  | nil => simp [rr]
  | cons y u ih =>
    rcases y with i | ⟨k, e⟩
    · simpa [rr, isK, isL] using ih
    · rcases fin3 k with rfl | rfl | rfl
      · have h0 : rr (.inr (0, e) :: u) = rr u + eps e • (R0 * ev rho (ls u)) := rfl
        obtain ⟨_, _, h3, h4, _⟩ := mu_mod (ls u)
        have h5 := neg_one_pow_cases (ls u).length
        rw [h0, ev_rho, R0_mul]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [show (Sum.inr (0, e) :: u : List Lt).countP (isK 0) = u.countP (isK 0) + 1 by simp [isK]]
        cases e
        · rw [show (Sum.inr (0, false) :: u : List Lt).countP (isL (0, true)) = u.countP (isL (0, true)) by simp [isL]]
          simp only [eps]; push_cast
          constructor <;> simp <;> omega
        · rw [show (Sum.inr (0, true) :: u : List Lt).countP (isL (0, true)) = u.countP (isL (0, true)) + 1 by simp [isL]]
          simp only [eps]; push_cast
          constructor <;> simp <;> omega
      · simpa [rr, isK, isL] using ih
      · simpa [rr, isK, isL] using ih

lemma tt_noP (u : List Lt) (h : u.countP (isK 0) = 0) : (2 : ℤ) ∣ tt u 0 0 - u.countP (isK 2) := by
  induction u with
  | nil => simp [tt]
  | cons y u ih =>
    rcases y with i | ⟨k, e⟩
    · have := ih (by simpa [isK] using h)
      simpa [tt, isK] using this
    · rcases fin3 k with rfl | rfl | rfl
      · simp [isK] at h
      · have := ih (by simpa [isK] using h)
        simpa [tt, isK] using this
      · have := ih (by simpa [isK] using h)
        have h1 : tt (.inr (2, e) :: u) 0 0 = tt u 0 0 - eps e := by simp [tt, ta]
        rw [h1, show (Sum.inr (2, e) :: u : List Lt).countP (isK 2) = u.countP (isK 2) + 1 by simp [isK]]
        cases e <;> simp [eps] <;> omega

lemma tt_noQ (u : List Lt) (h : u.countP (isK 1) = 0) : cc u = 0 ∧ (2 : ℤ) ∣ tt u 0 0 - u.countP (isK 2) := by
  induction u with
  | nil => simp [tt, cc]
  | cons y u ih =>
    rcases y with i | ⟨k, e⟩
    · have := ih (by simpa [isK] using h)
      refine ⟨by rw [cc, this.1, Matrix.mul_zero], ?_⟩
      simpa [tt, isK] using this.2
    · rcases fin3 k with rfl | rfl | rfl
      · have := ih (by simpa [isK] using h)
        refine ⟨by simpa [cc] using this.1, ?_⟩
        have h2 := this.2
        simpa [tt, isK, this.1] using h2
      · simp [isK] at h
      · have := ih (by simpa [isK] using h)
        refine ⟨by simpa [cc] using this.1, ?_⟩
        have h2 := this.2
        have h1 : tt (.inr (2, e) :: u) 0 0 = tt u 0 0 - eps e := by simp [tt, ta]
        rw [h1, show (Sum.inr (2, e) :: u : List Lt).countP (isK 2) = u.countP (isK 2) + 1 by simp [isK]]
        cases e <;> simp [eps] <;> omega

/-- The letter counts of a word of odd length equal to 1. -/
theorem stat7 {u : List Lt} (hu : full7 u) (hodd : u.length % 2 = 1) : 5 ≤ mm u ∧ mm u % 2 = 1 ∧
    (mm u = 5 → u.countP (isK 2) = 1 ∧ u.countP (isL (0, true)) = 1 ∧ u.countP (isK 0) = 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := (full7_iff u).1 hu
  have a1 := cc_mod u
  have a2 := rr_mod u
  have a3 := tt_noP u
  have a4 := tt_noQ u
  rw [h2, h3, h4] at *
  simp only [Matrix.zero_apply] at a1 a2 a3 a4
  have a5 := (mu_mod (ls u)).2.2.2.1
  have a6 : ev rmu (ls u) = 1 := by
    rw [ev_rho, dsum_eq_one] at h1; exact h1.1
  rw [a6, Matrix.one_apply_eq] at a5
  have a7 := neg_one_pow_cases (ls u).length
  have a8 := length_ls u
  have a9 := mm_eq u
  have b0 : u.countP (isL (0, true)) ≤ u.countP (isK 0) := List.countP_mono_left fun y _ hy => by
    rcases y with i | ⟨k, e⟩ <;> simp_all [isL, isK]
  have b1 : u.countP (isK 0) ≠ 0 := fun h => by have := a3 h; omega
  have b2 : u.countP (isK 1) ≠ 0 := fun h => by have := (a4 h).2; omega
  refine ⟨by omega, by omega, fun h5 => ⟨by omega, by omega, by omega⟩⟩

/-! ### Inverses, rotations, the central letter -/

lemma blk7_linv (y : Lt) : blk7 (linv y) * blk7 y = 1 := by
  rcases y with i | ⟨k, e⟩
  · change tri (rho i) 1 0 0 0 * tri (rho i) 1 0 0 0 = 1
    rw [tri_mul, rho_sq, tri_eq_one]; simp
  · have he : eps e + eps (!e) = 0 := by cases e <;> rfl
    have he' : -eps e + -eps (!e) = 0 := by cases e <;> rfl
    rcases fin3 k with rfl | rfl | rfl
    · change tri 1 1 (eps (!e) • R0) 0 0 * tri 1 1 (eps e • R0) 0 0 = 1
      rw [tri_mul, tri_eq_one]; simp [← add_smul, he]
    · change tri 1 1 0 0 (eps (!e) • c0) * tri 1 1 0 0 (eps e • c0) = 1
      rw [tri_mul, tri_eq_one]; simp [← add_smul, he]
    · change tri 1 1 0 (-eps (!e) • ta) 0 * tri 1 1 0 (-eps e • ta) 0 = 1
      rw [tri_mul, tri_eq_one]
      refine ⟨by simp, by simp, by simp, ?_, by simp⟩
      rw [Matrix.zero_mul, add_zero, Matrix.mul_one, ← add_smul, he', zero_smul]

lemma blk7_R (e : Bool) (y : Lt) : Commute (blk7 (.inr (2, e))) (blk7 y) := by
  change tri 1 1 0 (-eps e • ta) 0 * blk7 y = blk7 y * tri 1 1 0 (-eps e • ta) 0
  rcases y with i | ⟨k, e'⟩
  · change _ * tri (rho i) 1 0 0 0 = tri (rho i) 1 0 0 0 * _
    rw [tri_mul, tri_mul]; simp
  · rcases fin3 k with rfl | rfl | rfl
    · change _ * tri 1 1 (eps e' • R0) 0 0 = tri 1 1 (eps e' • R0) 0 0 * _
      rw [tri_mul, tri_mul]; simp
    · change _ * tri 1 1 0 0 (eps e' • c0) = tri 1 1 0 0 (eps e' • c0) * _
      rw [tri_mul, tri_mul]; simp
    · change _ * tri 1 1 0 (-eps e' • ta) 0 = tri 1 1 0 (-eps e' • ta) 0 * _
      rw [tri_mul, tri_mul]; simp [add_comm]

/-- What the count uses about the words equal to 1. -/
structure Adm7 (full : List Lt → Prop) : Prop where
  rot : ∀ u v, full (u ++ v) → full (v ++ u)
  inv : ∀ u, full u → full (winv u)
  cen : ∀ e u v, full (u ++ .inr (2, e) :: v) → full (.inr (2, e) :: (u ++ v))
  stat : ∀ u, full u → u.length % 2 = 1 → 5 ≤ mm u ∧ mm u % 2 = 1 ∧
    (mm u = 5 → u.countP (isK 2) = 1 ∧ u.countP (isL (0, true)) = 1)

theorem adm7 : Adm7 full7 where
  rot u v h := by
    rw [full7, List.map_append, List.prod_append] at h ⊢
    exact mul_eq_one_comm.1 h
  inv u h := by
    have := prod_winv blk7_linv u
    rw [full7] at h ⊢
    rwa [h, mul_one] at this
  cen e u v h := by
    rw [full7, List.map_append, List.prod_append, List.map_cons, List.prod_cons] at h
    rw [full7, List.map_cons, List.prod_cons, List.map_append, List.prod_append, ← mul_assoc]
    have hc : Commute (blk7 (.inr (2, e))) (u.map blk7).prod := by
      refine Commute.list_prod_right _ _ fun x hx => ?_
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      exact blk7_R e y
    rw [hc.eq, mul_assoc]; exact h
  stat u h ho := by
    have := stat7 h ho
    exact ⟨this.1, this.2.1, fun h5 => ⟨(this.2.2 h5).1, (this.2.2 h5).2.1⟩⟩

end HS

#print axioms HS.adm7
