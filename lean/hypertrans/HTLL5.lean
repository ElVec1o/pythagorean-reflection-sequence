import HTLL4
import Mathlib.NumberTheory.Divisors

/-!
# HTLL5: the series side of the cogrowth formula (no walks here)

`q = X²`.  `psi = q/(1-q)`, `kap = (1+q)/(1-q)`, `phi N = ∑_{k≥1} N q^{Nk}` (= `N q^N/(1-q^N)`).
* `Sd' j = ∑_{p<j} gg p (j-1-p) = kap (j - 2 psi + 2 phi (j+1))`  (sum of strip values along an anti-diagonal);
* `Chat e` (e ≥ 1) `= 2 kap (phi(e+2) - 2 phi(e+1) + phi e)`, `Chat 0 = 1`;
* `∑_{e ≤ K} ρ^e Chat e = 1 + 2 kap R_K` with `R_K` as below (summation by parts, finite);
* `X^{K+1} ∣ Psi - ∑_{e ≤ K} ρ^e Chat e`, with `Psi = kap (1 - 2(m-1) psi + 2(m-1)² dbl L)`, `L = ∑ (∑_{d|n} d ρ^d) q^n`.
-/

namespace LL

open PowerSeries

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

local notation "Q" => (X : ℚ⟦X⟧) ^ 2

lemma one_sub_Q_pow_ne (N : ℕ) (hN : 1 ≤ N) : (1 - Q ^ N : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp at this

lemma one_sub_Q_ne : (1 - Q : ℚ⟦X⟧) ≠ 0 := by
  simpa using one_sub_Q_pow_ne 1 le_rfl

/-- `q/(1-q)` and `(1+q)/(1-q)` -/
def psi : ℚ⟦X⟧ := Q * (1 - Q)⁻¹
def kap : ℚ⟦X⟧ := (1 + Q) * (1 - Q)⁻¹

lemma inv_Q : (1 - Q : ℚ⟦X⟧) * (1 - Q)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

lemma psi_mul : (1 - Q) * psi = Q := by unfold psi; linear_combination Q * inv_Q
lemma kap_mul : (1 - Q) * kap = 1 + Q := by unfold kap; linear_combination (1 + Q) * inv_Q

/-- `phi N = ∑_{k ≥ 1} N q^{Nk}` -/
def phi (N : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => if 2 * N ∣ n ∧ 0 < n then (N : ℚ) else 0

lemma phi_mul (N : ℕ) : phi N * (1 - Q ^ N) = C (N : ℚ) * Q ^ N := by
  ext n
  have e : (Q : ℚ⟦X⟧) ^ N = X ^ (2 * N) := by rw [← pow_mul]
  rw [e, mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_C_mul, coeff_X_pow]
  by_cases hn : 2 * N ≤ n
  · rw [if_pos hn]
    simp only [phi, coeff_mk]
    have hdiv : 2 * N ∣ n ↔ 2 * N ∣ n - 2 * N := by
      have : n = (n - 2 * N) + 2 * N := by omega
      conv_lhs => rw [this]
      exact Nat.dvd_add_self_right
    by_cases h0 : n = 2 * N
    · subst h0
      by_cases hN : N = 0
      · simp [hN]
      · simp [hN]
    · have h1 : (n - 2 * N) ≠ 0 := by omega
      have hp : 0 < n := by omega
      have hq : 0 < n - 2 * N := by omega
      simp only [hp, hq, and_true, hdiv, if_neg (Ne.symm h0 ∘ Eq.symm), mul_zero, sub_self]
  · rw [if_neg hn]
    simp only [phi, coeff_mk]
    have : ¬ (2 * N ∣ n ∧ 0 < n) := fun ⟨h1, h2⟩ => hn (Nat.le_of_dvd h2 h1)
    simp [this, show n ≠ 2 * N by omega]

lemma phi_one : phi 1 = psi := by
  have h1 := phi_mul 1
  simp only [pow_one, map_one, one_mul, Nat.cast_one] at h1
  refine mul_left_cancel₀ one_sub_Q_ne ?_
  rw [psi_mul, mul_comm, h1]

/-- the order of `phi N` -/
lemma X_pow_dvd_phi (N : ℕ) : X ^ (2 * N) ∣ phi N := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  simp only [phi, coeff_mk]
  have : ¬ (2 * N ∣ n ∧ 0 < n) := fun ⟨h1, h2⟩ => absurd (Nat.le_of_dvd h2 h1) (by omega)
  simp [this]

/-! ### anti-diagonal sums of the strip values -/

/-- `∑_{p < j} gg p (j-1-p)` -/
def Sd (j : ℕ) : ℚ⟦X⟧ := ∑ p ∈ Finset.range j, gg p (j - 1 - p)

def Tsum (j : ℕ) : ℚ⟦X⟧ := ∑ p ∈ Finset.range j, (1 - Q ^ (p + 1)) * (1 - Q ^ (j - p))

lemma Sd_mul (j : ℕ) : Sd j * ((1 - Q) * (1 - Q ^ (j + 1))) = (1 + Q) * Tsum j := by
  unfold Sd Tsum
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpj : p < j := Finset.mem_range.1 hp
  have e1 : p + (j - 1 - p) + 2 = j + 1 := by omega
  have e2 : j - 1 - p + 1 = j - p := by omega
  have hD := Dn_mul p (j - 1 - p)
  rw [e1] at hD
  unfold gg
  rw [e2]
  linear_combination ((1 + Q) * (1 - Q ^ (p + 1)) * (1 - Q ^ (j - p))) * hD

lemma geomQ (j : ℕ) : (1 - Q) * ∑ p ∈ Finset.range j, Q ^ (p + 1) = Q - Q ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma Tsum_eq (j : ℕ) : Tsum j = j * (1 + Q ^ (j + 1)) - 2 * ∑ p ∈ Finset.range j, Q ^ (p + 1) := by
  have h1 : ∑ p ∈ Finset.range j, Q ^ (j - p) = ∑ p ∈ Finset.range j, Q ^ (p + 1) := by
    rw [← Finset.sum_range_reflect (fun p => Q ^ (p + 1)) j]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.mem_range.1 hp
    congr 1
    omega
  have h2 : Tsum j = ∑ p ∈ Finset.range j, (1 - Q ^ (p + 1) - Q ^ (j - p) + Q ^ (j + 1)) := by
    unfold Tsum
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.mem_range.1 hp
    have e : (Q : ℚ⟦X⟧) ^ (j + 1) = Q ^ (p + 1) * Q ^ (j - p) := by
      rw [← pow_add]; congr 1; omega
    rw [e]; ring
  rw [h2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, h1]
  simp only [nsmul_eq_mul, mul_one]
  ring

/-- the anti-diagonal sums in closed form -/
theorem Sd_formula (j : ℕ) : Sd j = kap * ((j : ℚ⟦X⟧) - 2 * psi + 2 * phi (j + 1)) := by
  have hN : (1 - Q) * (1 - Q ^ (j + 1)) ≠ 0 :=
    mul_ne_zero one_sub_Q_ne (one_sub_Q_pow_ne _ (by omega))
  refine mul_right_cancel₀ hN ?_
  rw [Sd_mul, Tsum_eq]
  set G := ∑ p ∈ Finset.range j, Q ^ (p + 1) with hG
  have hG1 := geomQ j
  have hG2 : G = psi * (1 - Q ^ (j + 1)) - Q ^ (j + 1) := by
    refine mul_left_cancel₀ one_sub_Q_ne ?_
    linear_combination hG1 - (1 - Q ^ (j + 1)) * psi_mul
  have hφ := phi_mul (j + 1)
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one] at hφ
  have hκ := kap_mul
  rw [hG2]
  linear_combination (-2 * (1 + Q)) * hφ -
    ((1 - Q ^ (j + 1)) * ((j : ℚ⟦X⟧) - 2 * psi + 2 * phi (j + 1))) * hκ

end

end LL
