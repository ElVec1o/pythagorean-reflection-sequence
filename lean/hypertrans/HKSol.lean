import HKTree
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# The equations (E) and their solutions (Lemmas 2 and 3)

The solutions are indexed by `t : ℕ`: `t = 2 z` for `z ≥ 0` and `t = 2 m + 1` for `z = -(m+1)`. Then `x = t (t + 1)` and half
the length of the solution is `ℓ t = t / 2 + t (t + 1) + F (t (t + 1))`, where `F k` is the Fibonacci number `F_{12 k}`.
-/

namespace HK

open Finset Filter

def rE : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, -1], !![1, 1; 0, -1], !![1, 0; 0, -1]]
def rX : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, -1], !![1, 0; 0, -1], !![1, 1; 0, -1]]
def rY : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, -1; 0, -1], !![1, -1; 0, -1], !![89, 55; -144, -89]]

lemma rE_sq (x : Fin 3) : rE x * rE x = 1 := by
  fin_cases x <;> · ext i j; fin_cases i <;> fin_cases j <;> simp [rE, Matrix.mul_apply, Fin.sum_univ_two]
lemma rX_sq (x : Fin 3) : rX x * rX x = 1 := by
  fin_cases x <;> · ext i j; fin_cases i <;> fin_cases j <;> simp [rX, Matrix.mul_apply, Fin.sum_univ_two]
lemma rY_sq (x : Fin 3) : rY x * rY x = 1 := by
  fin_cases x <;> · ext i j; fin_cases i <;> fin_cases j <;> simp [rY, Matrix.mul_apply, Fin.sum_univ_two]

def vE (w : List (Fin 3)) : ℤ := ev rE w 0 1
def vX (w : List (Fin 3)) : ℤ := ev rX w 0 1
def vY (w : List (Fin 3)) : ℤ := ev rY w 0 1

/-- The five equations (E), with `Z = E - Y`, written as in the blocks of `T`. -/
def Sol (w : List (Fin 3)) : Prop :=
  vX w - 4 * (vE w - vY w) * (vE w - vY w) - 2 * (vE w - vY w) = 0 ∧
  ev rmu w 1 0 + 2 * vX w = 0 ∧
  ev rmu w 1 1 - 1 - 4 * (vX w * vY w) = 0 ∧
  ev rmu w 0 0 - 1 - 4 * ((vE w - vY w) * vX w) = 0 ∧
  ev rmu w 0 1 + 2 * vE w + 8 * (vX w * vY w * (vE w - vY w)) = 0

lemma Sol_congr {v w : List (Fin 3)} (h : ev rmu v = ev rmu w) : Sol v ↔ Sol w := by
  rw [Sol, Sol, vX, vY, vE, vX, vY, vE, h, ev_eq_of_mu rE_sq h, ev_eq_of_mu rX_sq h, ev_eq_of_mu rY_sq h]

/-! ### Powers -/

def pw (l : List (Fin 3)) (k : ℕ) : List (Fin 3) := (List.replicate k l).flatten

lemma pw_zero (l : List (Fin 3)) : pw l 0 = [] := rfl
lemma pw_succ (l : List (Fin 3)) (k : ℕ) : pw l (k + 1) = l ++ pw l k := by simp [pw, List.replicate_succ]
lemma length_pw (l : List (Fin 3)) (k : ℕ) : (pw l k).length = k * l.length := by simp [pw]

lemma ev_pw (ρ : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ) (l : List (Fin 3)) (k : ℕ) : ev ρ (pw l k) = ev ρ l ^ k := by
  induction k with
  | zero => simp [pw]
  | succ k ih => rw [pw_succ, ev_append, ih, pow_succ']

lemma upper_pow (u : ℤ) (k : ℕ) : (!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ k = !![1, k * u; 0, 1] := by
  induction k with
  | zero => simp [Matrix.one_fin_two]
  | succ k ih => rw [pow_succ, ih, Matrix.mul_fin_two]; congr 1; push_cast; ring_nf

lemma lower_pow (u : ℤ) (k : ℕ) : (!![1, 0; u, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ k = !![1, 0; k * u, 1] := by
  induction k with
  | zero => simp [Matrix.one_fin_two]
  | succ k ih => rw [pow_succ, ih, Matrix.mul_fin_two]; congr 1; push_cast; ring_nf

/-- `U⁶`. -/
def U6 : Matrix (Fin 2) (Fin 2) ℤ := !![233, 144; 144, 89]

/-- `F k`, the Fibonacci number of index `12 k`. -/
def F (k : ℕ) : ℕ := ((U6 ^ k) 0 1).toNat

lemma pair_ev (ρ : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ) (x y : Fin 3) : ev ρ [x, y] = ρ x * ρ y := by simp [ev]

/-- `A ^ z` as a word. -/
def Aw (z : ℤ) : List (Fin 3) := if 0 ≤ z then pw [0, 1] z.toNat else pw [1, 0] (-z).toNat

lemma mu_ab : ev rmu [0, 1] = !![1, -2; 0, 1] := by rw [pair_ev]; simp [rmu]
lemma mu_ba : ev rmu [1, 0] = !![1, 2; 0, 1] := by rw [pair_ev]; simp [rmu]
lemma mu_ac : ev rmu [0, 2] = !![1, 0; -2, 1] := by rw [pair_ev]; simp [rmu]
lemma E_ab : ev rE [0, 1] = !![1, 1; 0, 1] := by rw [pair_ev]; simp [rE]
lemma E_ba : ev rE [1, 0] = !![1, -1; 0, 1] := by rw [pair_ev]; simp [rE]
lemma E_ac : ev rE [0, 2] = 1 := by rw [pair_ev]; simp [rE, Matrix.one_fin_two]
lemma X_ab : ev rX [0, 1] = 1 := by rw [pair_ev]; simp [rX, Matrix.one_fin_two]
lemma X_ba : ev rX [1, 0] = 1 := by rw [pair_ev]; simp [rX, Matrix.one_fin_two]
lemma X_ac : ev rX [0, 2] = !![1, 1; 0, 1] := by rw [pair_ev]; simp [rX]
lemma Y_ab : ev rY [0, 1] = 1 := by rw [pair_ev]; simp [rY, Matrix.one_fin_two]
lemma Y_ba : ev rY [1, 0] = 1 := by rw [pair_ev]; simp [rY, Matrix.one_fin_two]
lemma Y_ac : ev rY [0, 2] = U6 := by rw [pair_ev]; simp [rY, U6]

lemma mu_Aw (z : ℤ) : ev rmu (Aw z) = !![1, -2 * z; 0, 1] := by
  rw [Aw]; split_ifs with h
  · rw [ev_pw, mu_ab, upper_pow, Int.toNat_of_nonneg h, mul_comm]
  · rw [ev_pw, mu_ba, upper_pow, Int.toNat_of_nonneg (by omega)]; congr 3; ring_nf

lemma E_Aw (z : ℤ) : ev rE (Aw z) = !![1, z; 0, 1] := by
  rw [Aw]; split_ifs with h
  · rw [ev_pw, E_ab, upper_pow, Int.toNat_of_nonneg h, mul_one]
  · rw [ev_pw, E_ba, upper_pow, Int.toNat_of_nonneg (by omega)]; congr 3; ring_nf

lemma X_Aw (z : ℤ) : ev rX (Aw z) = 1 := by
  rw [Aw]; split_ifs
  · rw [ev_pw, X_ab, one_pow]
  · rw [ev_pw, X_ba, one_pow]

lemma Y_Aw (z : ℤ) : ev rY (Aw z) = 1 := by
  rw [Aw]; split_ifs
  · rw [ev_pw, Y_ab, one_pow]
  · rw [ev_pw, Y_ba, one_pow]

/-- `A^z B^k A^y`. -/
def W (z : ℤ) (k : ℕ) (y : ℤ) : List (Fin 3) := Aw z ++ (pw [0, 2] k ++ Aw y)

lemma mu_W (z : ℤ) (k : ℕ) (y : ℤ) :
    ev rmu (W z k y) = !![1 + 4 * z * k, -2 * z - 2 * y * (1 + 4 * z * k); -2 * k, 1 + 4 * k * y] := by
  rw [W, ev_append, ev_append, mu_Aw, mu_Aw, ev_pw, mu_ac, lower_pow, Matrix.mul_fin_two, Matrix.mul_fin_two]
  congr 1; ring_nf

lemma vE_W (z : ℤ) (k : ℕ) (y : ℤ) : vE (W z k y) = z + y := by
  rw [vE, W, ev_append, ev_append, E_Aw, E_Aw, ev_pw, E_ac, one_pow, one_mul, Matrix.mul_fin_two]
  simp [add_comm]

lemma vX_W (z : ℤ) (k : ℕ) (y : ℤ) : vX (W z k y) = k := by
  rw [vX, W, ev_append, ev_append, X_Aw, X_Aw, ev_pw, X_ac, upper_pow]; simp

/-! ### The numbers `F k` -/

lemma U6_pow_succ (k : ℕ) : U6 ^ (k + 1) = !![233 * (U6 ^ k) 0 0 + 144 * (U6 ^ k) 1 0, 233 * (U6 ^ k) 0 1 + 144 * (U6 ^ k) 1 1;
    144 * (U6 ^ k) 0 0 + 89 * (U6 ^ k) 1 0, 144 * (U6 ^ k) 0 1 + 89 * (U6 ^ k) 1 1] := by
  rw [pow_succ', U6]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma U6_pos (k : ℕ) : 0 ≤ (U6 ^ k) 0 1 ∧ 1 ≤ (U6 ^ k) 1 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [U6_pow_succ]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> omega

lemma F_cast (k : ℕ) : (F k : ℤ) = (U6 ^ k) 0 1 := Int.toNat_of_nonneg (U6_pos k).1

lemma F_succ (k : ℕ) : 233 * F k + 144 ≤ F (k + 1) := by
  have h1 := F_cast (k + 1)
  have h0 := F_cast k
  rw [U6_pow_succ] at h1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
  have := (U6_pos k).2
  omega

lemma F_zero : F 0 = 0 := by simp [F]

lemma F_add (k d : ℕ) : 233 ^ d * F k ≤ F (k + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := F_succ (k + d)
    rw [pow_succ, ← add_assoc]
    nlinarith

lemma le_F (k : ℕ) : k ≤ F k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => have := F_succ k; omega

lemma F_mono : Monotone F := monotone_nat_of_le_succ fun k => by have := F_succ k; omega

lemma vY_W (z : ℤ) (k : ℕ) (y : ℤ) : vY (W z k y) = F k := by
  rw [vY, W, ev_append, ev_append, Y_Aw, Y_Aw, ev_pw, Y_ac, one_mul, mul_one, F_cast]

/-! ### Solutions (Lemma 2) -/

/-- The parameter `z` of the index `t`. -/
def zt (t : ℕ) : ℤ := if t % 2 = 0 then ((t / 2 : ℕ) : ℤ) else -((t / 2 : ℕ) : ℤ) - 1

lemma zt_eq (t : ℕ) : 4 * zt t * zt t + 2 * zt t = ((t * (t + 1) : ℕ) : ℤ) := by
  rw [zt]
  rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
  · rw [if_pos (by omega), show 2 * m / 2 = m by omega]; push_cast; ring
  · rw [if_neg (by omega), show (2 * m + 1) / 2 = m by omega]; push_cast; ring

lemma exists_zt (z : ℤ) : ∃ t, zt t = z := by
  rcases le_or_gt 0 z with h | h
  · refine ⟨2 * z.toNat, ?_⟩
    rw [zt, if_pos (by omega)]; omega
  · refine ⟨2 * (-z - 1).toNat + 1, ?_⟩
    rw [zt, if_neg (by omega)]; omega

/-- The solution with index `t`. -/
def gs (t : ℕ) : List (Fin 3) := W (zt t) (t * (t + 1)) (F (t * (t + 1)))

theorem Sol_iff (w : List (Fin 3)) : Sol w ↔ ∃ t, ev rmu w = ev rmu (gs t) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    set Z := vE w - vY w with hZ
    have hX : 0 ≤ vX w := by
      have : vX w = 2 * Z * (2 * Z + 1) := by linear_combination h1
      rw [this]
      rcases le_or_gt 0 Z with h | h
      · positivity
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hk := Int.toNat_of_nonneg hX
    have hw : ev rmu w = ev rmu (W Z (vX w).toNat (vY w)) := by
      rw [mu_W, hk]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · linear_combination h4
      · linear_combination h5 - 2 * hZ
      · linear_combination h2
      · linear_combination h3
    have hY : vY w = F (vX w).toNat := by
      conv_lhs => rw [vY, ev_eq_of_mu rY_sq hw]
      exact vY_W _ _ _
    obtain ⟨t, ht⟩ := exists_zt Z
    have hkt : (vX w).toNat = t * (t + 1) := by
      have := zt_eq t
      rw [ht] at this
      have : vX w = ((t * (t + 1) : ℕ) : ℤ) := by rw [← this]; linear_combination h1
      omega
    exact ⟨t, by rw [hw, hY, hkt, gs, ht]⟩
  · rintro ⟨t, ht⟩
    rw [Sol_congr ht, Sol, gs, vE_W, vX_W, vY_W, mu_W, ← zt_eq t]
    refine ⟨by ring, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-! ### Reduced forms and lengths (Lemma 3) -/

/-- Half the length of the solution `t`. -/
def ell (t : ℕ) : ℕ := t / 2 + t * (t + 1) + F (t * (t + 1))

lemma Rd_cons_cons {x y : Fin 3} (h : x ≠ y) {l : List (Fin 3)} (hl : Rd l) (hy : l.head? ≠ some y) :
    Rd (x :: y :: l) := by
  refine ⟨h, ?_⟩
  cases l with
  | nil => trivial
  | cons z l => exact ⟨fun e => hy (by rw [e]; rfl), hl⟩

/-- Reduced and empty or starting with `x`. -/
def Rs (x : Fin 3) (l : List (Fin 3)) : Prop := Rd l ∧ ∀ y, l.head? = some y → y = x

lemma Rs.pair {x y : Fin 3} (h : x ≠ y) {l : List (Fin 3)} (hl : Rs x l) : Rs x ([x, y] ++ l) :=
  ⟨Rd_cons_cons h hl.1 fun e => h (hl.2 _ e).symm, fun z hz => by simpa using hz.symm⟩

lemma Rs.pw {x y : Fin 3} (h : x ≠ y) {l : List (Fin 3)} (hl : Rs x l) (k : ℕ) : Rs x (pw [x, y] k ++ l) := by
  induction k with
  | zero => exact hl
  | succ k ih => rw [pw_succ, List.append_assoc]; exact ih.pair h

theorem red_gs (t : ℕ) : ∃ l, Rd l ∧ l.length = 2 * ell t ∧ red (gs t) = l := by
  set k := t * (t + 1) with hk
  have hy : Rs 0 (pw [0, 1] (F k)) := by
    have := Rs.pw (x := 0) (y := 1) (by decide) (l := []) ⟨trivial, fun y h => by simp at h⟩ (F k)
    rwa [List.append_nil] at this
  have hAy : Aw (F k : ℤ) = pw [0, 1] (F k) := by rw [Aw, if_pos (by omega)]; simp
  rcases Nat.even_or_odd' t with ⟨m, hm | hm⟩
  · have hz : Aw (zt t) = pw [0, 1] m := by
      rw [zt, if_pos (by omega), show t / 2 = m by omega, Aw, if_pos (by omega)]; simp
    have h1 : Rs 0 (gs t) := by
      rw [gs, W, hz, ← hk, hAy]
      exact (hy.pw (by decide) k).pw (by decide) m
    refine ⟨gs t, h1.1, ?_, red_eq_self h1.1⟩
    rw [gs, W, hz, ← hk, hAy, List.length_append, List.length_append, length_pw, length_pw, length_pw, ell, ← hk,
      show t / 2 = m by omega]
    simp; ring
  · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
      have : 0 < k := by rw [hk]; exact Nat.mul_pos (by omega) (by omega)
      omega⟩
    have hz : Aw (zt t) = pw [1, 0] (m + 1) := by
      rw [zt, if_neg (by omega), show t / 2 = m by omega, Aw, if_neg (by omega)]
      congr 1; omega
    set l := pw [1, 0] m ++ ([1, 2] ++ (pw [0, 2] k' ++ pw [0, 1] (F k))) with hl
    have h0 : Rs 0 (pw [0, 2] k' ++ pw [0, 1] (F k)) := hy.pw (by decide) k'
    have h1 : Rs 1 ([1, 2] ++ (pw [0, 2] k' ++ pw [0, 1] (F k))) :=
      ⟨Rd_cons_cons (by decide) h0.1 fun e => absurd (h0.2 _ e) (by decide), fun z hz => by simpa using hz.symm⟩
    have h2 : Rs 1 l := h1.pw (by decide) m
    have h3 : ev rmu (gs t) = ev rmu l := by
      have hcomm : pw [1, 0] (m + 1) = pw [1, 0] m ++ [1, 0] := by
        rw [pw, pw, List.replicate_succ', List.flatten_append]; simp
      have haa : rmu 0 * rmu 0 = 1 := rmu_sq 0
      rw [gs, W, hz, ← hk, hAy, hcomm, hk', pw_succ, ← hk', hl]
      simp only [ev_append, pair_ev]
      simp only [mul_assoc]
      rw [← mul_assoc (rmu 0) (rmu 0), haa, one_mul]
    refine ⟨l, h2.1, ?_, by rw [red_eq_of_mu h3, red_eq_self h2.1]⟩
    rw [hl, List.length_append, List.length_append, List.length_append, length_pw, length_pw, length_pw, ell, ← hk,
      show t / 2 = m by omega]
    simp; omega

lemma ell_strictMono : StrictMono ell := by
  refine strictMono_nat_of_lt_succ fun t => ?_
  have h : t * (t + 1) < (t + 1) * (t + 1 + 1) := by nlinarith
  have := F_mono h.le
  rw [ell, ell]
  omega

/-- The gaps. -/
lemma ell_gap (K t : ℕ) (hK : K + 1 ≤ t) : K * (ell t + 2) < ell (t + 1) := by
  have h1 : F ((t + 1) * (t + 1 + 1)) ≥ 233 ^ (2 * (t + 1)) * F (t * (t + 1)) := by
    have := F_add (t * (t + 1)) (2 * (t + 1))
    rwa [show t * (t + 1) + 2 * (t + 1) = (t + 1) * (t + 1 + 1) by ring] at this
  set f := F (t * (t + 1)) with hf
  have h2 : t * (t + 1) ≤ f := le_F _
  have h3 : 1 ≤ f := le_trans (Nat.mul_pos (by omega) (by omega)) h2
  have h4 : ell t + 2 ≤ 5 * f := by
    have : t ≤ t * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [ell, ← hf]; omega
  have h5 : 5 * K < 233 ^ (2 * (t + 1)) := by
    have h6 : t + 1 < 233 ^ (t + 1) := Nat.lt_pow_self (by norm_num)
    have h7 : 233 ≤ 233 ^ (t + 1) := Nat.le_self_pow (by omega) _
    rw [two_mul, pow_add]
    nlinarith
  calc K * (ell t + 2) ≤ K * (5 * f) := Nat.mul_le_mul_left _ h4
    _ = 5 * K * f := by ring
    _ < 233 ^ (2 * (t + 1)) * f := Nat.mul_lt_mul_of_pos_right h5 h3
    _ ≤ F ((t + 1) * (t + 1 + 1)) := h1
    _ ≤ ell (t + 1) := by rw [ell]; omega

/-! ### Residues -/

lemma U6_two_pow (i : ℕ) : ∃ M : Matrix (Fin 2) (Fin 2) ℤ, U6 ^ (2 ^ i) = 1 + (2 : ℤ) ^ (i + 1) • M := by
  induction i with
  | zero =>
    refine ⟨!![116, 72; 72, 44], ?_⟩
    rw [pow_zero, pow_one, U6]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ i ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨M + (2 : ℤ) ^ i • (M * M), ?_⟩
    rw [pow_succ, pow_mul, hM, sq, mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, smul_mul_smul_comm, smul_add,
      smul_smul]
    have e1 : (2 : ℤ) ^ (i + 1) * 2 ^ (i + 1) = 2 ^ (i + 1 + 1) * 2 ^ i := by ring
    have e2 : (2 : ℤ) ^ (i + 1 + 1) = 2 ^ (i + 1) + 2 ^ (i + 1) := by ring
    rw [e1]
    conv_rhs => rw [e2, add_smul, ← e2]
    abel

lemma F_period (i k w : ℕ) : (2 : ℤ) ^ (i + 1) ∣ (F (k + 2 ^ i * w) : ℤ) - F k := by
  induction w with
  | zero => simp
  | succ w ih =>
    obtain ⟨M, hM⟩ := U6_two_pow i
    have h1 : (F (k + 2 ^ i * (w + 1)) : ℤ) - F (k + 2 ^ i * w) = 2 ^ (i + 1) * (U6 ^ (k + 2 ^ i * w) * M) 0 1 := by
      rw [F_cast, F_cast, show k + 2 ^ i * (w + 1) = (k + 2 ^ i * w) + 2 ^ i by ring, pow_add _ (k + 2 ^ i * w), hM, mul_add,
        mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_left]
    have := dvd_add (Dvd.intro _ h1.symm) ih
    rwa [sub_add_sub_cancel] at this

lemma ell_shift (j z : ℕ) : (2 : ℤ) ^ (j + 1) ∣ (ell (2 * (z + 2 ^ j)) : ℤ) - ell (2 * z) - 2 ^ j := by
  have e : ∀ z : ℕ, ell (2 * z) = z + (4 * z * z + 2 * z) + F (4 * z * z + 2 * z) := by
    intro z
    rw [ell, show 2 * z / 2 = z by omega, show 2 * z * (2 * z + 1) = 4 * z * z + 2 * z by ring]
  rw [e, e]
  have hF := F_period j (4 * z * z + 2 * z) (8 * z + 4 * 2 ^ j + 2)
  rw [show 4 * z * z + 2 * z + 2 ^ j * (8 * z + 4 * 2 ^ j + 2) =
    4 * (z + 2 ^ j) * (z + 2 ^ j) + 2 * (z + 2 ^ j) by ring] at hF
  have h2 : (2 : ℤ) ^ (j + 1) ∣ 2 ^ (j + 1) * (4 * z + 2 * 2 ^ j + 1) := dvd_mul_right _ _
  have := dvd_add h2 hF
  convert this using 1
  push_cast
  ring

/-- Every residue class modulo a power of 2 contains arbitrarily late values. -/
theorem ell_residue (b : ℕ) (r : ℤ) (N : ℕ) : ∃ z, N ≤ z ∧ (2 : ℤ) ^ b ∣ (ell (2 * z) : ℤ) - r := by
  induction b with
  | zero => exact ⟨N, le_rfl, by simp⟩
  | succ b ih =>
    obtain ⟨z, hz, c, hc⟩ := ih
    rcases Int.even_or_odd' c with ⟨d, rfl | rfl⟩
    · exact ⟨z, hz, d, by rw [hc]; ring⟩
    · refine ⟨z + 2 ^ b, le_trans hz (Nat.le_add_right _ _), ?_⟩
      have h1 := ell_shift b z
      have h2 : (2 : ℤ) ^ (b + 1) ∣ 2 ^ (b + 1) * (d + 1) := dvd_mul_right _ _
      have := dvd_add h1 h2
      convert this using 1
      linear_combination hc

end HK
