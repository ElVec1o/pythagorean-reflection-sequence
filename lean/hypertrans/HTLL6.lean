import HTLL5

/-!
# HTLL6: summation by parts and the Lambert series

`Chat e`, `Acc m K = ∑_{e ≤ K} ρ^e Chat e` with `ρ = m⁻¹`, and
`X^{K+1} ∣ Psi m - Acc m K`, `Psi m = kap (1 - 2(m-1) psi + 2(m-1)² dbl L_ρ)`, `L_ρ = ∑ (∑_{d|n} d ρ^d) q^n`.
-/

namespace LL

open PowerSeries

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

local notation "Q" => (X : ℚ⟦X⟧) ^ 2

def Chat (e : ℕ) : ℚ⟦X⟧ := if e = 0 then 1 else 2 * kap * (phi (e + 2) - 2 * phi (e + 1) + phi e)

/-- `∑_{e ≤ K} ρ^e Chat e`, `ρ = m⁻¹` -/
def Acc (m : ℚ) (K : ℕ) : ℚ⟦X⟧ := ∑ e ∈ Finset.range (K + 1), (C m⁻¹) ^ e * Chat e

lemma C_two : (C (2 : ℚ) : ℚ⟦X⟧) = 2 := map_ofNat (C : ℚ →+* ℚ⟦X⟧) 2

lemma C_two_nat : (C ((2 : ℕ) : ℚ) : ℚ⟦X⟧) = 2 := by rw [Nat.cast_ofNat, C_two]

/-- the closed form after summation by parts -/
theorem Acc_formula (m : ℚ) (hm : m ≠ 0) (K : ℕ) :
    Acc m K = 1 + 2 * kap * (C ((m - 1) ^ 2) * ∑ N ∈ Finset.range K, (C m⁻¹) ^ (N + 1) * phi (N + 1) +
      C (2 - m) * phi 1 - phi 2 + (C m⁻¹) ^ K * (C (m - 2) * phi (K + 1) + phi (K + 2))) := by
  have hρ : C m * C m⁻¹ = (1 : ℚ⟦X⟧) := by rw [← map_mul, mul_inv_cancel₀ hm, map_one]
  have h4 : (C ((m - 1) ^ 2) : ℚ⟦X⟧) = (C m - 1) ^ 2 := by rw [map_pow, map_sub, map_one]
  have h5 : (C (m - 2) : ℚ⟦X⟧) = C m - 2 := by rw [map_sub, C_two]
  have h6 : (C (2 - m) : ℚ⟦X⟧) = 2 - C m := by rw [map_sub, C_two]
  rw [h4, h5, h6]
  induction K with
  | zero =>
    simp only [Acc, Finset.range_one, Finset.sum_singleton, pow_zero, Chat, if_true, mul_one, Finset.range_zero,
      Finset.sum_empty, mul_zero, zero_add, one_mul]
    ring
  | succ K ih =>
    have e1 : Acc m (K + 1) = Acc m K + (C m⁻¹) ^ (K + 1) * Chat (K + 1) := by
      unfold Acc; rw [Finset.sum_range_succ _ (K + 1)]
    rw [e1, ih]
    simp only [Chat, if_neg (Nat.succ_ne_zero K), Finset.sum_range_succ]
    linear_combination (2 * kap * (C m⁻¹) ^ K * ((2 - C m) * phi (K + 1) - phi (K + 2))) * hρ

/-! ### the Lambert series -/

/-- `∑_n (∑_{d | n} d ρ^d) q^n` (= `HT.UN.lambertJ 1 ρ`) -/
def lamS (ρ : ℚ) : ℚ⟦X⟧ := PowerSeries.mk fun n => ∑ d ∈ n.divisors, (d : ℚ) * ρ ^ d

/-- `f(x²)` (= `HT.dbl`) -/
def dbl2 (f : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.mk fun n => if n % 2 = 0 then coeff (n / 2) f else 0

lemma sum_div_shift (ρ : ℚ) (K k : ℕ) (hk : 1 ≤ k) (hkK : k ≤ K) :
    ∑ N ∈ Finset.range K, ρ ^ (N + 1) * (if (N + 1) ∣ k then ((N + 1 : ℕ) : ℚ) else 0) =
      ∑ d ∈ k.divisors, (d : ℚ) * ρ ^ d := by
  have h1 : ∀ N ∈ Finset.range K, ρ ^ (N + 1) * (if (N + 1) ∣ k then ((N + 1 : ℕ) : ℚ) else 0) =
      if (N + 1) ∣ k then ((N + 1 : ℕ) : ℚ) * ρ ^ (N + 1) else 0 := by
    intro N _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun N => N + 1) (fun d => d - 1) ?_ ?_ ?_ ?_ ?_
  · intro N hN
    simp only [Finset.mem_filter, Finset.mem_range] at hN
    simp only [Nat.mem_divisors]
    exact ⟨hN.2, by omega⟩
  · intro d hd
    simp only [Nat.mem_divisors] at hd
    have := Nat.le_of_dvd (by omega) hd.1
    have := Nat.pos_of_dvd_of_pos hd.1 (by omega)
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have : d - 1 + 1 = d := by omega
    rw [this]; exact hd.1
  · intro N _; rfl
  · intro d hd
    simp only [Nat.mem_divisors] at hd
    have := Nat.pos_of_dvd_of_pos hd.1 (by omega)
    show d - 1 + 1 = d
    omega
  · intro N _; rfl

lemma lam_dvd (ρ : ℚ) (K : ℕ) :
    (X : ℚ⟦X⟧) ^ (K + 1) ∣ dbl2 (lamS ρ) - ∑ N ∈ Finset.range K, (C ρ) ^ (N + 1) * phi (N + 1) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub, map_sum]
  simp only [dbl2, lamS, coeff_mk, map_pow]
  have hterm : ∀ N : ℕ, coeff n (C (ρ ^ (N + 1)) * phi (N + 1)) =
      ρ ^ (N + 1) * (if 2 * (N + 1) ∣ n ∧ 0 < n then ((N + 1 : ℕ) : ℚ) else 0) := by
    intro N
    rw [coeff_C_mul, phi, coeff_mk]
  simp only [← map_pow, hterm]
  by_cases hev : n % 2 = 0
  · rw [if_pos hev]
    obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    subst hk
    have hk2 : 2 * k / 2 = k := by omega
    rw [hk2]
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hk1 : 1 ≤ k := by omega
      have e : ∀ N : ℕ, ((2 * (N + 1) ∣ 2 * k ∧ 0 < 2 * k) ↔ (N + 1) ∣ k) := fun N => by
        rw [Nat.mul_dvd_mul_iff_left (by norm_num)]
        exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
      simp only [e]
      rw [sum_div_shift ρ K k hk1 (by omega), sub_self]
  · rw [if_neg hev]
    have : ∀ N ∈ Finset.range K, ρ ^ (N + 1) * (if 2 * (N + 1) ∣ n ∧ 0 < n then ((N + 1 : ℕ) : ℚ) else 0) = 0 := by
      intro N _
      rw [if_neg, mul_zero]
      rintro ⟨h, -⟩
      have h2 : 2 ∣ n := dvd_trans (dvd_mul_right 2 (N + 1)) h
      omega
    rw [Finset.sum_eq_zero this, sub_zero]

/-- `Psi m = kap (1 - 2 (m-1) psi + 2 (m-1)² dbl L_{1/m})` -/
def Psi (m : ℚ) : ℚ⟦X⟧ :=
  kap * (1 - 2 * (C m - 1) * psi + 2 * (C m - 1) ^ 2 * dbl2 (lamS m⁻¹))

lemma kap_unit : kap * (1 - 2 * psi + 2 * phi 2) = 1 := by
  have h2 := phi_mul 2
  rw [C_two_nat] at h2
  have hψ := psi_mul
  have hκ := kap_mul
  have step1 : (1 + Q) * (1 - 2 * psi + 2 * phi 2) = 1 - Q := by
    refine mul_left_cancel₀ one_sub_Q_ne ?_
    linear_combination (-2 * (1 + Q)) * hψ + 2 * h2
  refine mul_left_cancel₀ one_sub_Q_ne ?_
  linear_combination (1 - 2 * psi + 2 * phi 2) * hκ + step1

theorem Psi_dvd (m : ℚ) (hm : m ≠ 0) (K : ℕ) : (X : ℚ⟦X⟧) ^ (K + 1) ∣ Psi m - Acc m K := by
  have h4 : (C ((m - 1) ^ 2) : ℚ⟦X⟧) = (C m - 1) ^ 2 := by rw [map_pow, map_sub, map_one]
  have h5 : (C (m - 2) : ℚ⟦X⟧) = C m - 2 := by rw [map_sub, C_two]
  have h6 : (C (2 - m) : ℚ⟦X⟧) = 2 - C m := by rw [map_sub, C_two]
  have hA := Acc_formula m hm K
  rw [h4, h5, h6, phi_one] at hA
  have hR := kap_unit
  rw [← phi_one] at hR
  set A := ∑ N ∈ Finset.range K, (C m⁻¹) ^ (N + 1) * phi (N + 1) with hAdef
  have key : Psi m - Acc m K = 2 * kap * (C m - 1) ^ 2 * (dbl2 (lamS m⁻¹) - A) -
      2 * kap * (C m⁻¹) ^ K * ((C m - 2) * phi (K + 1) + phi (K + 2)) := by
    rw [hA]
    unfold Psi
    rw [← phi_one] at *
    linear_combination (1 : ℚ⟦X⟧) * hR
  rw [key]
  refine dvd_sub ?_ ?_
  · exact Dvd.dvd.mul_left (lam_dvd m⁻¹ K) _
  · refine Dvd.dvd.mul_left ?_ _
    refine dvd_add (Dvd.dvd.mul_left ?_ _) ?_
    · exact (pow_dvd_pow _ (by omega)).trans (X_pow_dvd_phi (K + 1))
    · exact (pow_dvd_pow _ (by omega)).trans (X_pow_dvd_phi (K + 2))

end

end LL
