import HKSLGeneric
import HKSLEll
import HKSection

/-!
# The criterion

If `a (8 j + 5) ≡ 2 ^ e * cnt j` modulo `2 ^ (e + 1)`, then `∑ a n z ^ n` is hypertranscendental.
-/

namespace HS

open Finset HT HK

noncomputable section

variable (K : Type) [Field K] [CharZero K]

theorem criterion {a : ℕ → ℕ} (e : ℕ) (h : ∀ j, a (8 * j + 5) ≡ 2 ^ e * cnt j [MOD 2 ^ (e + 1)]) :
    Hypertranscendental (PowerSeries.mk fun n => (a n : K)) := by
  classical
  have hb : ∀ j, ∃ b, a (8 * j + 5) = 2 ^ e * b ∧ b % 2 = cnt j % 2 := by
    intro j
    have h1 : 2 ^ e ∣ a (8 * j + 5) :=
      ((h j).dvd_iff (pow_dvd_pow 2 (Nat.le_succ e))).2 (dvd_mul_right _ _)
    obtain ⟨b, hb⟩ := h1
    refine ⟨b, hb, ?_⟩
    have h2 := h j
    rw [hb, pow_succ] at h2
    exact Nat.ModEq.mul_left_cancel' (by positivity) h2
  choose b hb hbm using hb
  let v : ℕ → ℤ := fun n => if n = 0 then (b 0 : ℤ) else b n + b (n - 1)
  have hv : ∀ n, ¬ (2 : ℤ) ∣ v n ↔ ∃ t, ell t = n := by
    intro n
    rcases n with _ | n
    · have h1 := hbm 0
      rw [cnt_zero] at h1
      refine iff_of_true ?_ ⟨0, ell_zero⟩
      simp only [v, if_true]; omega
    · have h1 := hbm (n + 1)
      have h2 := hbm n
      have h3 := cnt_succ n
      have h4 : v (n + 1) = b (n + 1) + b n := by simp [v]
      rw [h4]
      split_ifs at h3 with h
      · exact iff_of_true (by omega) h
      · exact iff_of_false (by omega) h
  let H : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then 0 else v (2 * n - 1)
  have hH : Hypertranscendental H := by
    refine ht_of_p fun n => ?_
    rw [PowerSeries.coeff_mk]
    rcases n with _ | n
    · refine iff_of_false (by simp) ?_
      rintro ⟨k, hk, h0⟩
      have := le_p k; omega
    · rw [if_neg (by omega), show 2 * (n + 1) - 1 = 2 * n + 1 by omega, hv, ell_eq_odd]; rfl
  let u : PowerSeries K := PowerSeries.mk fun n => if n = 0 then 0 else ((v (n - 1) : ℤ) : K)
  have hu : Hypertranscendental u := by
    refine .of_evenPart ?_
    convert ht_int_cast (K := K) hH using 1
    ext n
    simp only [evenPart, PowerSeries.coeff_mk, PowerSeries.coeff_map, u, H]
    rcases n with _ | n
    · simp
    · rw [if_neg (by omega), if_neg (by omega)]; simp
  refine of_decimation hu (r := Polynomial.C (2 ^ e)) (s := 1 + Polynomial.X) ?_ ?_
  · rw [Ne, Polynomial.C_eq_zero]; exact pow_ne_zero _ two_ne_zero
  · rw [Polynomial.coe_C, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, add_mul, one_mul]
    ext n
    rw [PowerSeries.coeff_C_mul, map_add]
    rcases n with _ | _ | n
    · simp [u]
    · rw [PowerSeries.coeff_succ_X_mul]
      simp [u, v, hb]
    · rw [PowerSeries.coeff_succ_X_mul]
      simp only [u, v, PowerSeries.coeff_mk, hb]
      simp [hb]; ring

end

end HS

#print axioms HS.criterion
