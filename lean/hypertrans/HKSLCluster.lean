import HKSLSeq
import Mathlib.NumberTheory.Real.Irrational

/-!
# Clusters

`lam = 7 + 4 √3`, `mu = 7 - 4 √3`. An integral combination `∑ c k lam ^ (k - j)` is 0 or at least `1 / ∑ |c k|` in absolute
value (its norm is an integer); if it is 0 and only `c K` is negative, then `∑ c k < 0`.
-/

namespace HS

open Finset

noncomputable section

def rt : ℝ := √3
def lam : ℝ := 7 + 4 * rt
def mu : ℝ := 7 - 4 * rt

lemma rt_sq : rt * rt = 3 := Real.mul_self_sqrt (by norm_num)
lemma rt_pos : 0 < rt := Real.sqrt_pos.2 (by norm_num)
lemma rt_lo : 1.7 < rt := by have := rt_sq; have := rt_pos; nlinarith
lemma rt_hi : rt < 1.75 := by have := rt_sq; have := rt_pos; nlinarith
lemma lam_mu : lam * mu = 1 := by rw [lam, mu]; linear_combination (-16) * rt_sq
lemma lam_lo : 13 < lam := by have := rt_lo; rw [lam]; linarith
lemma mu_lo : 0 < mu := by have := rt_hi; rw [mu]; linarith
lemma mu_hi : mu < 1 := by have := rt_lo; rw [mu]; linarith

lemma wx_real (k : ℕ) : (w k : ℝ) = (1 / 2 + rt / 3) * lam ^ k + (1 / 2 - rt / 3) * mu ^ k ∧
    (x k : ℝ) = rt / 6 * (lam ^ k - mu ^ k) := by
  induction k with
  | zero => rw [w_zero, x_zero]; constructor <;> simp; ring
  | succ k ih =>
    rw [w_succ, x_succ]
    push_cast
    rw [ih.1, ih.2, pow_succ, pow_succ, lam, mu]
    constructor
    · linear_combination (-(4 : ℝ) / 3) * ((7 + 4 * rt) ^ k + (7 - 4 * rt) ^ k) * rt_sq
    · linear_combination (-(2 : ℝ) / 3) * ((7 + 4 * rt) ^ k + (7 - 4 * rt) ^ k) * rt_sq

lemma w_le (k : ℕ) : (w k : ℝ) ≤ 2 * lam ^ k := by
  rw [(wx_real k).1]
  have h1 := rt_lo
  have h2 := rt_hi
  have h3 : mu ^ k ≤ 1 := pow_le_one₀ mu_lo.le mu_hi.le
  have h4 : 0 < mu ^ k := pow_pos mu_lo k
  have h5 : 1 ≤ lam ^ k := one_le_pow₀ (by have := lam_lo; linarith)
  nlinarith

lemma int_pow (n : ℕ) : ∃ a b : ℤ, lam ^ n = a + b * rt ∧ mu ^ n = a - b * rt := by
  induction n with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, h1, h2⟩ := ih
    refine ⟨7 * a + 12 * b, 4 * a + 7 * b, ?_, ?_⟩
    · rw [pow_succ, h1, lam]; push_cast; linear_combination 4 * (b : ℝ) * rt_sq
    · rw [pow_succ, h2, mu]; push_cast; linear_combination 4 * (b : ℝ) * rt_sq

lemma int_form (J : Finset ℕ) (c : ℕ → ℤ) (j : ℕ) : ∃ a b : ℤ, ∑ k ∈ J, (c k : ℝ) * lam ^ (k - j) = a + b * rt ∧
    ∑ k ∈ J, (c k : ℝ) * mu ^ (k - j) = a - b * rt := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | insert k J hk ih =>
    obtain ⟨a, b, h1, h2⟩ := ih
    obtain ⟨a', b', h3, h4⟩ := int_pow (k - j)
    refine ⟨c k * a' + a, c k * b' + b, ?_, ?_⟩
    · rw [sum_insert hk, h1, h3]; push_cast; ring
    · rw [sum_insert hk, h2, h4]; push_cast; ring

lemma rt_irr {a b : ℤ} (h : (a : ℝ) + b * rt = 0) : a = 0 ∧ b = 0 := by
  have hirr : Irrational rt := by
    have := Nat.Prime.irrational_sqrt Nat.prime_three
    simpa [rt] using this
  by_cases hb : b = 0
  · subst hb; simp at h; exact ⟨h, rfl⟩
  · exfalso
    refine hirr ⟨-a / b, ?_⟩
    have : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    field_simp
    linarith

lemma cluster_conj {J : Finset ℕ} {c : ℕ → ℤ} {j : ℕ} (h : ∑ k ∈ J, (c k : ℝ) * lam ^ (k - j) = 0) :
    ∑ k ∈ J, (c k : ℝ) * mu ^ (k - j) = 0 := by
  obtain ⟨a, b, h1, h2⟩ := int_form J c j
  obtain ⟨rfl, rfl⟩ := rt_irr (h1.symm.trans h)
  rw [h2]; simp

lemma cluster_ne {J : Finset ℕ} {c : ℕ → ℤ} {j D : ℕ} (hD : ∑ k ∈ J, |c k| ≤ D)
    (h : ∑ k ∈ J, (c k : ℝ) * lam ^ (k - j) ≠ 0) : 1 ≤ D * |∑ k ∈ J, (c k : ℝ) * lam ^ (k - j)| := by
  obtain ⟨a, b, h1, h2⟩ := int_form J c j
  have h3 : |∑ k ∈ J, (c k : ℝ) * mu ^ (k - j)| ≤ D := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h0 : ((∑ k ∈ J, |c k| : ℤ) : ℝ) ≤ D := by exact_mod_cast hD
    refine le_trans ?_ h0
    push_cast
    refine sum_le_sum fun k _ => ?_
    rw [abs_mul, abs_of_pos (pow_pos mu_lo _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ mu_lo.le mu_hi.le)
  have h4 : (a : ℝ) - b * rt ≠ 0 := by
    intro h0
    have := rt_irr (a := a) (b := -b) (by push_cast; linarith)
    obtain ⟨rfl, hb⟩ := this
    obtain rfl : b = 0 := by omega
    exact h (by rw [h1]; simp)
  have h5 : ((a : ℝ) + b * rt) * (a - b * rt) = ((a * a - 3 * (b * b) : ℤ) : ℝ) := by
    push_cast; linear_combination (-(b : ℝ) * b) * rt_sq
  have h6 : (a * a - 3 * (b * b) : ℤ) ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at h5
    exact (mul_ne_zero (h1 ▸ h) h4) h5
  have h7 : (1 : ℝ) ≤ |((a * a - 3 * (b * b) : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h6
  rw [← h5, abs_mul, ← h1, ← h2, mul_comm] at h7
  exact h7.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))

/-- A vanishing cluster. -/
lemma cluster_zero {J : Finset ℕ} {c : ℕ → ℤ} {j K : ℕ} (hj : ∀ k ∈ J, j ≤ k)
    (h : ∑ k ∈ J, (c k : ℝ) * lam ^ (k - j) = 0) (hK : K ∈ J) (hc : c K < 0) (hpos : ∀ k ∈ J, k ≠ K → 0 ≤ c k) :
    ∑ k ∈ J, c k < 0 ∧ ∑ k ∈ J, c k * w k = 0 := by
  classical
  have e : ∀ z : ℝ, ∑ k ∈ J, (c k : ℝ) * z ^ (k - j) = 0 → ∑ k ∈ J, (c k : ℝ) * z ^ k = 0 := by
    intro z hz
    have : ∑ k ∈ J, (c k : ℝ) * z ^ k = z ^ j * ∑ k ∈ J, (c k : ℝ) * z ^ (k - j) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (hj k hk)]
    rw [this, hz, mul_zero]
  have h1 := e _ h
  have h2 := e _ (cluster_conj h)
  constructor
  · have h3 : ∑ k ∈ J, (c k : ℝ) * (lam ^ k * mu ^ K + mu ^ k * lam ^ K) = 0 := by
      have : ∑ k ∈ J, (c k : ℝ) * (lam ^ k * mu ^ K + mu ^ k * lam ^ K) =
          mu ^ K * (∑ k ∈ J, (c k : ℝ) * lam ^ k) + lam ^ K * ∑ k ∈ J, (c k : ℝ) * mu ^ k := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by ring
      rw [this, h1, h2]; ring
    have hone : ∀ n, lam ^ n * mu ^ n = 1 := fun n => by rw [← mul_pow, lam_mu, one_pow]
    have hbig : ∀ n, n ≠ 0 → 3 ≤ lam ^ n := fun n hn => by
      have h5 := lam_lo
      have := le_self_pow₀ (by linarith : (1 : ℝ) ≤ lam) hn
      linarith
    have h4 : ∀ k ∈ J.erase K, 3 * (c k : ℝ) ≤ (c k : ℝ) * (lam ^ k * mu ^ K + mu ^ k * lam ^ K) := by
      intro k hk
      rw [mem_erase] at hk
      have h0 : (0 : ℝ) ≤ c k := by exact_mod_cast hpos k hk.2 hk.1
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ h0
      rcases lt_or_gt_of_ne hk.1 with hlt | hlt
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        have h5 := hbig (n + 1) (by omega)
        have h6 : mu ^ k * lam ^ (k + n + 1) = lam ^ (n + 1) := by
          rw [add_assoc, pow_add, ← mul_assoc, mul_comm (mu ^ k), hone, one_mul]
        have h7 : 0 < lam ^ k * mu ^ (k + n + 1) :=
          mul_pos (pow_pos (by have := lam_lo; linarith) _) (pow_pos mu_lo _)
        rw [h6]; linarith
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        have h5 := hbig (n + 1) (by omega)
        have h6 : lam ^ (K + n + 1) * mu ^ K = lam ^ (n + 1) := by
          rw [add_assoc, pow_add, mul_right_comm, hone, one_mul]
        have h7 : 0 < mu ^ (K + n + 1) * lam ^ K :=
          mul_pos (pow_pos mu_lo _) (pow_pos (by have := lam_lo; linarith) _)
        rw [h6]; linarith
    have h5 := sum_le_sum h4
    rw [← mul_sum] at h5
    rw [← add_sum_erase _ _ hK, mul_comm (mu ^ K), hone] at h3
    have h6 : (3 * ∑ k ∈ J, c k : ℤ) ≤ c K := by
      rw [← add_sum_erase _ _ hK]
      have : ((3 * (c K + ∑ k ∈ J.erase K, c k) : ℤ) : ℝ) ≤ ((c K : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · have : ((∑ k ∈ J, c k * w k : ℤ) : ℝ) = 0 := by
      push_cast
      have h3 : ∀ k ∈ J, (c k : ℝ) * w k = (1 / 2 + rt / 3) * (c k * lam ^ k) + (1 / 2 - rt / 3) * (c k * mu ^ k) :=
        fun k _ => by rw [(wx_real k).1]; ring
      rw [sum_congr rfl h3, sum_add_distrib, ← mul_sum, ← mul_sum, h1, h2]; ring
    exact_mod_cast this

/-- A gap below the top. -/
lemma exists_gap (G : ℕ) (n : ℕ) : ∀ T : Finset ℕ, T.Nonempty → T.card ≤ n →
    ∃ j ∈ T, (∀ t ∈ T, t ≤ j + n * G) ∧ ∀ k ∈ T, k < j → k + G ≤ j := by
  classical
  induction n with
  | zero => intro T hT hc; exact absurd (card_pos.2 hT) (by omega)
  | succ n ih =>
    intro T hT hc
    set t := T.max' hT with ht
    have htT : t ∈ T := max'_mem _ _
    have hle : ∀ k ∈ T, k ≤ t := fun k hk => le_max' _ _ hk
    rcases (T.erase t).eq_empty_or_nonempty with h0 | h0
    · refine ⟨t, htT, fun k hk => (hle k hk).trans (Nat.le_add_right _ _), fun k hk hkt => ?_⟩
      have : k ∈ T.erase t := mem_erase.2 ⟨hkt.ne, hk⟩
      rw [h0] at this; exact absurd this (notMem_empty _)
    · obtain ⟨j, hj, h1, h2⟩ := ih _ h0 (by rw [card_erase_of_mem htT]; omega)
      have e : (n + 1) * G = n * G + G := by ring
      by_cases h3 : t ≤ j + (n + 1) * G
      · refine ⟨j, (mem_erase.1 hj).2, fun k hk => (hle k hk).trans h3, fun k hk hkj => h2 k (mem_erase.2 ⟨?_, hk⟩) hkj⟩
        have := hle j (mem_erase.1 hj).2
        omega
      · refine ⟨t, htT, fun k hk => (hle k hk).trans (Nat.le_add_right _ _), fun k hk hkt => ?_⟩
        have := h1 k (mem_erase.2 ⟨hkt.ne, hk⟩)
        omega

end

end HS
