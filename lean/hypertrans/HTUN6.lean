import HTUN5

/-!
# HTUN6: logarithmic derivatives of the products; `∏(1 - a q^n)`, `∏(1 - q^n)`, `∏(1 + q^n)` and
the difference of two Lambert series are differentially algebraic
-/

namespace HT.UN

open PowerSeries Finset

noncomputable section

section Prod

variable {R : Type*} [CommRing R]

/-- `∑_{k≥1} a^k q^{nk}` -/
def vv (a : R) (n : ℕ) : R⟦X⟧ := PowerSeries.mk fun m => if n ∣ m ∧ m ≠ 0 then a ^ (m / n) else 0

theorem one_sub_vv (a : R) {n : ℕ} (hn : 1 ≤ n) :
    (1 - C a * X ^ n) * vv a n = C a * X ^ n := by
  ext m
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul',
    coeff_X_pow]
  simp only [vv, coeff_mk]
  by_cases h1 : n ≤ m
  · rw [if_pos h1]
    by_cases h2 : m = n
    · subst h2
      simp [show m ≠ 0 by omega, Nat.div_self (by omega : 0 < m)]
    · rw [if_neg h2, mul_zero]
      by_cases h3 : n ∣ m
      · obtain ⟨c, rfl⟩ := h3
        have hc : 2 ≤ c := by
          rcases c with _ | _ | c
          · omega
          · omega
          · omega
        obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
        have e1 : n * (d + 1) - n = n * d := by rw [Nat.mul_succ]; omega
        have e2 : n * d / n = d := Nat.mul_div_cancel_left d (by omega)
        have e3 : n * (d + 1) / n = d + 1 := Nat.mul_div_cancel_left (d + 1) (by omega)
        rw [e1, e2, e3]
        have : n * d ≠ 0 := by
          have : d ≠ 0 := by omega
          exact Nat.mul_ne_zero (by omega) this
        rw [if_pos ⟨dvd_mul_right n (d + 1), by
          exact Nat.mul_ne_zero (by omega) (by omega)⟩, if_pos ⟨dvd_mul_right n d, this⟩]
        ring
      · have h4 : ¬ n ∣ m - n := fun h => h3 (by
          have := (Nat.dvd_add_right h).2 (dvd_refl n)
          rwa [Nat.sub_add_cancel h1] at this)
        rw [if_neg (fun h => h3 h.1), if_neg (fun h => h4 h.1)]; ring
  · have hn1 : ¬ (n ∣ m ∧ m ≠ 0) := by
      rintro ⟨h2, h3⟩
      exact h1 (Nat.le_of_dvd (by omega) h2)
    rw [if_neg h1, if_neg hn1, if_neg (show ¬ m = n by omega)]; ring

theorem Dq_one_sub (a : R) {n : ℕ} (hn : 1 ≤ n) :
    Dq (1 - C a * X ^ n) = -((n : R⟦X⟧) * ((1 - C a * X ^ n) * vv a n)) := by
  rw [one_sub_vv a hn, Dq_sub, Dq_one, Dq_mul, Dq_C, Dq_X_pow]
  ring

/-- the partial product -/
def Pp (a : R) (N : ℕ) : R⟦X⟧ := ∏ i ∈ range N, (1 - C a * X ^ (i + 1))

def Vp (a : R) (N : ℕ) : R⟦X⟧ := ∑ i ∈ range N, ((i + 1 : ℕ) : R⟦X⟧) * vv a (i + 1)

theorem Dq_Pp (a : R) (N : ℕ) : Dq (Pp a N) = -(Pp a N * Vp a N) := by
  induction N with
  | zero => simp [Pp, Vp, Dq_one]
  | succ N ih =>
    have h := Dq_one_sub a (show 1 ≤ N + 1 by omega)
    simp only [Pp, Vp, Finset.prod_range_succ, Finset.sum_range_succ] at ih ⊢
    rw [Dq_mul, ih, h]
    ring

theorem Dq_dvd {f : R⟦X⟧} {N : ℕ} (h : (X ^ N : R⟦X⟧) ∣ f) : (X ^ N : R⟦X⟧) ∣ Dq f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro n hn
  rw [coeff_Dq, h n hn, mul_zero]

theorem prodS_dvd (a : R) (N : ℕ) : (X ^ (N + 1) : R⟦X⟧) ∣ HT.prodS a - Pp a N :=
  HT.prodS_sub_dvd a N

theorem Vp_dvd (a : R) (N : ℕ) :
    (X ^ (N + 1) : R⟦X⟧) ∣ (dsum fun k n => (n : R) * a ^ k) - Vp a N := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, dsum, coeff_mk, Vp, map_sum]
  have : ∀ i ∈ range N, coeff m (((i + 1 : ℕ) : R⟦X⟧) * vv a (i + 1))
      = if (i + 1) ∈ m.divisors then ((i + 1 : ℕ) : R) * a ^ (m / (i + 1)) else 0 := by
    intro i _
    have hc : (((i + 1 : ℕ) : R⟦X⟧)) = C ((i + 1 : ℕ) : R) := by simp
    rw [hc, coeff_C_mul]
    simp only [vv, coeff_mk, Nat.mem_divisors]
    by_cases h : (i + 1) ∣ m ∧ m ≠ 0 <;> simp [h]
  rw [Finset.sum_congr rfl this]
  have h2 : ∑ i ∈ range N, (if (i + 1) ∈ m.divisors then ((i + 1 : ℕ) : R) * a ^ (m / (i + 1)) else 0)
      = ∑ k ∈ m.divisors, (k : R) * a ^ (m / k) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact hi.2
    · intro i _ j _ h; simpa using h
    · intro k hk
      have hk1 := Nat.pos_of_mem_divisors hk
      have hk2 : k ≤ m := Nat.divisor_le hk
      exact ⟨k - 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by
        rwa [Nat.sub_add_cancel hk1]⟩, by show k - 1 + 1 = k; omega⟩
    · intro i _; rfl
  rw [h2, sub_eq_zero]
  have h3 := Nat.sum_div_divisors m (fun d => (d : R) * a ^ (m / d))
  rw [← h3]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : m / (m / k) = k := Nat.div_div_self (Nat.dvd_of_mem_divisors hk)
    (Nat.pos_of_mem_divisors hk |>.ne' |> fun _ => (Nat.mem_divisors.1 hk).2)
  rw [hk']

theorem Dq_prodS (a : R) :
    Dq (HT.prodS a) = -(HT.prodS a * dsum fun k n => (n : R) * a ^ k) := by
  refine eq_of_X_pow_dvd' fun N => ?_
  obtain ⟨g1, hg1⟩ := prodS_dvd a N
  obtain ⟨g2, hg2⟩ := Vp_dvd a N
  obtain ⟨q, hq⟩ := Dq_dvd (prodS_dvd a N)
  rw [Dq_sub] at hq
  refine ⟨q + g1 * (dsum fun k n => (n : R) * a ^ k) + Pp a N * g2, ?_⟩
  have hD := Dq_Pp a N
  linear_combination hq + (dsum fun k n => (n : R) * a ^ k) * hg1 + Pp a N * hg2 + hD

end Prod

end

end HT.UN
