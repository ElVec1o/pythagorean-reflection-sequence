import HKTree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# The numbers `w k = (W ^ k)₁₁` and `p k = (w k + 2 k - 1) / 4`

`W = [15, 4; -4, -1]`. The ratios `p (k+1) / p k` are bounded; every residue class modulo `2 ^ b` contains the values of
`p` on a residue class of indices.
-/

namespace HS

open HK

/-- `W`. -/
def WW : Matrix (Fin 2) (Fin 2) ℤ := !![15, 4; -4, -1]

/-- The first row of `W ^ k`. -/
def wx : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => (15 * (wx k).1 - 4 * (wx k).2, 4 * (wx k).1 - (wx k).2)

def w (k : ℕ) : ℤ := (wx k).1
def x (k : ℕ) : ℤ := (wx k).2

lemma w_zero : w 0 = 1 := rfl
lemma x_zero : x 0 = 0 := rfl
lemma w_succ (k : ℕ) : w (k + 1) = 15 * w k - 4 * x k := rfl
lemma x_succ (k : ℕ) : x (k + 1) = 4 * w k - x k := rfl

lemma WW_pow (k : ℕ) : WW ^ k = !![w k, x k; -x k, w k - 4 * x k] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [w_zero, x_zero]
  | succ k ih =>
    rw [pow_succ', ih, w_succ, x_succ, WW, Matrix.mul_fin_two]
    congr 1; ring_nf

lemma wx_bd (k : ℕ) : 1 ≤ w k ∧ 0 ≤ x k ∧ x k ≤ w k := by
  induction k with
  | zero => rw [w_zero, x_zero]; omega
  | succ k ih => rw [w_succ, x_succ]; omega

lemma w_step (k : ℕ) : 11 * w k ≤ w (k + 1) := by
  have := wx_bd k; rw [w_succ]; omega

lemma w_lower (k : ℕ) : 4 * 2 ^ k - 3 ≤ w k := by
  induction k with
  | zero => rw [w_zero]; norm_num
  | succ k ih =>
    have h1 := w_step k
    have h2 : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]; omega

lemma WW_two_pow (i : ℕ) : ∃ M : Matrix (Fin 2) (Fin 2) ℤ, WW ^ (2 ^ (i + 1)) = 1 + (2 : ℤ) ^ (i + 3) • M := by
  induction i with
  | zero =>
    refine ⟨!![26, 7; -7, -2], ?_⟩
    rw [zero_add, pow_one, WW, sq, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ i ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨M + (2 : ℤ) ^ (i + 2) • (M * M), ?_⟩
    rw [pow_succ, pow_mul, hM, sq, mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, smul_mul_smul_comm, smul_add,
      smul_smul]
    have e1 : (2 : ℤ) ^ (i + 3) * 2 ^ (i + 3) = 2 ^ (i + 1 + 3) * 2 ^ (i + 2) := by ring
    have e2 : (2 : ℤ) ^ (i + 1 + 3) = 2 ^ (i + 3) + 2 ^ (i + 3) := by ring
    rw [e1]
    conv_rhs => rw [e2, add_smul, ← e2]
    abel

lemma w_eq (k : ℕ) : w k = (WW ^ k) 0 0 := by rw [WW_pow]; rfl

lemma w_period (i k : ℕ) : (2 : ℤ) ^ (i + 3) ∣ w (k + 2 ^ (i + 1)) - w k := by
  obtain ⟨M, hM⟩ := WW_two_pow i
  refine ⟨(WW ^ k * M) 0 0, ?_⟩
  rw [w_eq, w_eq, pow_add, hM, mul_add, mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma four_dvd (k : ℕ) : (4 : ℤ) ∣ w k + 2 * k - 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · simp [w_zero]
    · simp [w_succ, w_zero, x_zero]
    · have h1 := ih k (by omega)
      rw [show k + 1 + 1 = k + 2 from rfl]
      have h2 := w_period 0 k
      norm_num at h2
      push_cast
      omega

/-- `p k = (w k + 2 k - 1) / 4`. -/
def p (k : ℕ) : ℕ := ((w k + 2 * k - 1) / 4).toNat

lemma p_eq (k : ℕ) : 4 * (p k : ℤ) = w k + 2 * k - 1 := by
  have h1 := four_dvd k
  have h2 := (wx_bd k).1
  rw [p, Int.toNat_of_nonneg (by omega)]
  omega

lemma p_zero : p 0 = 0 := by have := p_eq 0; rw [w_zero] at this; omega

lemma p_lt_succ (k : ℕ) : p k < p (k + 1) := by
  have h1 := p_eq k
  have h2 := p_eq (k + 1)
  have h3 := w_step k
  have h4 := (wx_bd k).1
  push_cast at h2; omega

lemma p_strictMono : StrictMono p := strictMono_nat_of_lt_succ p_lt_succ

lemma p_lower (k : ℕ) : 2 ^ k ≤ p k + 1 := by
  have h1 := p_eq k
  have h2 := w_lower k
  have h3 : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; rfl
  omega

lemma le_p (k : ℕ) : k ≤ p k := p_strictMono.le_apply

lemma p_shift (i k : ℕ) : (2 : ℤ) ^ (i + 1) ∣ (p (k + 2 ^ (i + 1)) : ℤ) - p k - 2 ^ i := by
  obtain ⟨m, hm⟩ := w_period i k
  refine ⟨m, ?_⟩
  have h1 := p_eq k
  have h2 := p_eq (k + 2 ^ (i + 1))
  push_cast at h2
  have h3 : 4 * ((p (k + 2 ^ (i + 1)) : ℤ) - p k - 2 ^ i) = 4 * (2 ^ (i + 1) * m) := by
    rw [mul_sub, mul_sub, h1, h2]
    linear_combination hm
  omega

lemma exists_p (b : ℕ) (r : ℤ) : ∃ k, (2 : ℤ) ^ b ∣ (p k : ℤ) - r := by
  induction b with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨k, c, hc⟩ := ih
    rcases Int.even_or_odd' c with ⟨d, rfl | rfl⟩
    · exact ⟨k, d, by rw [hc]; ring⟩
    · refine ⟨k + 2 ^ (b + 1), ?_⟩
      obtain ⟨m, hm⟩ := p_shift b k
      exact ⟨m + d + 1, by linear_combination hm + hc⟩

/-- The residues of `p`. -/
theorem p_residue (b : ℕ) (r : ℤ) : ∃ a, ∀ i, (2 : ℤ) ^ b ∣ (p (a + 2 ^ (b + 1) * i) : ℤ) - r := by
  obtain ⟨a, ha⟩ := exists_p b r
  refine ⟨a, fun i => ?_⟩
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    obtain ⟨m, hm⟩ := p_shift b (a + 2 ^ (b + 1) * i)
    obtain ⟨c, hc⟩ := ih
    refine ⟨2 * m + 1 + c, ?_⟩
    rw [show a + 2 ^ (b + 1) * (i + 1) = a + 2 ^ (b + 1) * i + 2 ^ (b + 1) by ring]
    linear_combination hm + hc

end HS

#print axioms HS.p_residue
